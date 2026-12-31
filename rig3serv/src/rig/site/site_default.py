#!/usr/bin/python
# -*- coding: utf-8 -*-
#-----------------------------------------------------------------------------|
"""
Rig3 module: Site generator for "default" theme

Site generators are instantiated by rig.site.__init__.py.CreateSite()

Part of Rig3.
Copyright (C) 2007-2009 ralfoide gmail com

This program is free software: you can redistribute it and/or modify
it under the terms of the GNU General Public License as published by
the Free Software Foundation, either version 3 of the License, or
(at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program.  If not, see <http://www.gnu.org/licenses/>.

"""
__author__ = "ralfoide at gmail com"

import cgi
import codecs
import os
import re
import time
import urllib
import sys
import zlib
from datetime import date, datetime

from rig.parser.izu_parser import IzuParser
from rig.site_base import SiteBase, SiteItem
from rig.template.template import Template
from rig.source_item import SourceDir, SourceFile, SourceContent
from rig.parser.dir_parser import RelPath, PathTimestamp
from rig.version import Version
from rig.sites_settings import DEFAULT_ITEMS_PER_PAGE
from rig.cache import Cache
from rig.hash_store import HashStore

_RE_NON_ASCII_ENTITY = re.compile(r"&#(\d+);")


def _UnescapeNonAsciiEntities(u):
    def _repl(m):
        code = int(m.group(1))
        if 128 <= code <= 0x10ffff and not (0xd800 <= code <= 0xdfff):
            return unichr(code)
        return m.group(0)
    return _RE_NON_ASCII_ENTITY.sub(_repl, u)


#------------------------
class ContentEntry(object):
    def __init__(self, content, title, date, permalink, permalink_direct=False):
        self.content = content
        self.title = title
        self.date = date
        self.permalink = permalink
        self.permalink_direct = permalink_direct

    def __repr__(self):
        #print "----- %s => %s" % (str(self.title), str(self.permalink))
        content = self.content
        return "<%s: title %s, date %s, link %s, content %s>" % (
             self.__class__.__name__, self.title, self.date, self.permalink, content)

#------------------------
class MonthPageItem(object):
    def __init__(self, url, date):
        self.url = url
        self.date = date

    def __repr__(self):
        return "<%s: url %s, date %s>" % (self.__class__.__name__, self.url, self.date)

#------------------------
class SiteDefault(SiteBase):
    """
    Describes how to generate the content of a site using the "default" theme.
    """
    EXT_IZU = ".izu"
    EXT_HTML = ".html"
    INDEX_IZU = "index" + EXT_IZU
    INDEX_HTML = "index" + EXT_HTML

    # This can be overridden by SiteSetting.date_ymd_pattern
    _DATE_YMD = re.compile(r"^(?P<year>\d{4})[/-]?(?P<month>\d{2})[/-]?(?P<day>\d{2})?"
                          r"(?:[ ,:/-]?(?P<hour>\d{2})[:/.-]?(?P<min>\d{2})(?:[:/.-]?(?P<sec>\d{2}))?)?"
                          r"(?P<rest>.*$)")

    # This can be overridden by SiteSetting.img_pattern
    _IMG_PATTERN = re.compile(r"^(?P<index>[A-Z]{0,2}\d{2,})(?P<rating>[ \._+=-])(?P<name>.+?)"
                              r"(?P<ext>\.(?:jpe?g|(?:original\.|web\.)mov|(?:web\.)wmv|mpe?g|avi))$")

    _RATING_BASE = -2
    _RATING_BAD = -1
    _RATING_DEFAULT = 0
    _RATING_GOOD = 1
    _RATING_EXCELLENT = 2
    _RATING = { ".": _RATING_BAD,
                "_": _RATING_DEFAULT,
                "-": _RATING_GOOD,
                "+": _RATING_EXCELLENT }

    _TEMPLATE_HTML_INDEX   = "html_index.html"    # template for main HTML page
    _TEMPLATE_HTML_SINGLE  = "html_single.html"   # template for standalone single HTML page
    _TEMPLATE_HTML_MONTH   = "html_month.html"    # template for month HTML page
    _TEMPLATE_HTML_ENTRY   = "html_entry.html"    # template for individual entries in HTML page
    _TEMPLATE_HTML_TOC     = "html_toc.html"      # template for HTML TOC
    _TEMPLATE_ATOM_FEED    = "atom_feed.xml"      # template for atom feed
    _TEMPLATE_ATOM_ENTRY   = "atom_entry.xml"     # template for individual entries in atom feed
    _TEMPLATE_ATOM_CONTENT = "atom_content.xml"   # template for content of atom entry
    _TEMPLATE_IMG_TABLE    = "image_table.html"   # template for image table in HTML


    def __init__(self, log, dry_run, force, site_settings):
        super(SiteDefault, self).__init__(log, dry_run, force, site_settings)
        self._last_gen_ts = datetime.today()

        # Customize the cache directory by hashing the site's public name in it.
        # This makes the cache site-specific for people who still want to have
        # just one global cache_dir in their config file.
        self._cache = Cache(log, site_settings.cache_dir)
        self._cache.SetCacheDir(
                os.path.join(site_settings.cache_dir,
                             self._cache.GetKey(site_settings.public_name)))

        self._hash_store = HashStore(log, self._cache)

        self._enable_cache = os.getenv("DISABLE_RIG3_CACHE") is None
        self._debug_cache  = os.getenv("DEBUG_RIG3_CACHE")   is not None

        # This is a gross hack that keeps track of the oldest date of a izu
        # that was rendered and only generates pages that are newer than that
        # date. If the code does the wrong thing (like not detecting changes to
        # html pages), blow the cache to force a full regeneration.
        self._min_generate_date = datetime(1900,1,1, 0,0,0) if self._force else datetime(2999,1,1, 0,0,0)
        self._template_ts = PathTimestamp(self._TemplateThemeDirs(theme=site_settings.theme))

        if self._enable_cache:
            self._hash_store.Load()
            self._ClearCache(site_settings)
        else:
            self._log.Info("[%s] Cache is disabled.",
                           self._site_settings.public_name)

    def Dispose(self):
        if self._enable_cache:
            self._hash_store.Save()
            self._cache.DisplayCounters(self._log)
        super(SiteDefault, self).Dispose()

    def MakeDestDirs(self):
        """
        Creates the necessary directories in the destination.

        Subclassing: Derived classes can override this if needed.
        The base implementation is expected to be good enough.

        Returns self for chaining
        """
        return self

    def GeneratePages(self, categories, items):
        """
        Generates several pages:
        - Index page (max N last entries)
        - Month pages (all entries per month)
        - Category pages (all entries per category)

        Input:
        - categories: list of categories accumulated from each entry
        - items: list of SiteItem
        """
        # TODO DATE: only output files bigger than a certain date
        # Sort by decreasing date (i.e. compares y to x, not x to y)
        items.sort(lambda x, y: cmp(y.date, x.date))

        # we skip categories if there's only one of them
        if len(categories) == 1:
            categories = []

        # Do we have to generate anything at all?
        hash_key = self._cache.GetKey([ categories, items ])

        if self._enable_cache and self._hash_store.Contains(hash_key):
            if self._force:
                self._log.Info("[%s] No new content found, forcing generation",
                               self._site_settings.public_name)
            else:
                self._log.Info("[%s] No new content found, skipping generation",
                               self._site_settings.public_name)
                return

        # Generate monthly pages and get a cached version of each item
        month_pages = self._GenerateMonthPages(path="",
                                               rel_base="",
                                               curr_category=None,
                                               all_categories=categories,
                                               items=items,
                                               max_num_pages=None)
        # Generate an index page with all posts (whether they have a category or not)
        self._GenerateIndexPage(path="",
                                rel_base="",
                                curr_category=None,
                                all_categories=categories,
                                items=items,
                                month_pages=month_pages)
        self._GenerateIndexPage(path="",
                                rel_base="",
                                curr_category=None,
                                all_categories=categories,
                                items=items,
                                month_pages=month_pages,
                                base_filename="allposts", 
                                item_page_override=999)
        self._GenerateAtomFeed (path="",
                                rel_base="",
                                curr_category=None,
                                all_categories=categories,
                                items=items,
                                month_pages=month_pages)
        self._GenerateSinglePosts(path="",
                                rel_base="",
                                curr_category=None,
                                all_categories=categories,
                                items=items,
                                month_pages=month_pages)


        # Only generate per-category months pages if we have more than one category
        # Do not generate categories for myblog since they all get redirected to blog
        if categories and self._site_settings.dest_dir == 'blog':
            for c in categories:
                # Get a list of items for this category and skip page generation
                # if no new posts.
                # Unfortunately the main blog is still always generated,
                # but we can skip categories.
                relevant_items = []
                for i in items:
                    if i.categories:
                        for cat in i.categories:
                            if cat == c:
                                relevant_items.append(i)
                                break

                cat_hash_key = self._cache.GetKey([ c, relevant_items ])
                if self._hash_store.Contains(cat_hash_key):
                    if self._force:
                        self._log.Info("[%s] No new content found for %s, forcing generation" %
                                       (self._site_settings.public_name, c))
                    else:
                        self._log.Info("[%s] No new content found for %s, skipping generation" %
                                       (self._site_settings.public_name, c))
                        continue

                month_pages = self._GenerateMonthPages(path=[ "cat", c ],
                                                       rel_base="../../",
                                                       curr_category=c,
                                                       all_categories=categories,
                                                       items=items)
                self._GenerateIndexPage(path=[ "cat", c ],
                                        rel_base="../../",
                                        curr_category=c,
                                        all_categories=categories,
                                        items=items,
                                        month_pages=month_pages)
                self._GenerateIndexPage(path=[ "cat", c ],
                                        rel_base="../../",
                                        curr_category=c,
                                        all_categories=categories,
                                        items=items,
                                        month_pages=month_pages,
					base_filename="allposts", 
					item_page_override=9999)
                self._GenerateIndexPage(path=[ "cat", c ],
                                        rel_base="../../",
                                        curr_category=c,
                                        all_categories=categories,
                                        items=items,
                                        month_pages=month_pages,
					base_filename="links")
		self._GenerateAtomFeed (path=[ "cat", c ],
                                        rel_base="../../",
                                        curr_category=c,
                                        all_categories=categories,
                                        items=items,
                                        month_pages=month_pages)
                self._GenerateSinglePosts(path=[ "cat", c ],
                                        rel_base="../../",
                                        curr_category=c,
                                        all_categories=categories,
                                        items=items,
                                        month_pages=month_pages)
                self._hash_store.Add(cat_hash_key)

        self._hash_store.Add(hash_key)

    def _GenerateIndexPage(self, path, rel_base,
                                curr_category, all_categories,
                                items, month_pages,
				base_filename="index", item_page_override=0):
        """
        Generates most-recent pages with items that match the curr_category.

        SiteItems are not re-ordered, it's up to the caller to order the items
        by decreasing date order.

        - path: A list of sub-directories/sub-path indicating where the files are
            being created. If the list is empty, the files will be created in the root.
            This is used also to generate the proper urls.
        - curr_category: current category to use for this page (acts as a filter)
            or None to accept all categories (even those with no categories)
        - all_categories: list of all categories (used for template to create links)
        - items: list of SiteItem. Items MUST be sorted by decreasing date order.
        - month_pages: list(MonthPageItem(url, date)) for each month page generated for the
            same entries. Can be an empty list but not None. MUST be sorted in
            decreasing date order.
	- base_filename: If you want to generate something else than indexNN.html files (like allposts.html)
	- item_page_override: force X items per page (override self._settings.num_item_page)
        """

        base_url = "/".join(path)
        if base_url:
            base_url += "/"
        base_path = ""
        if path:
            base_path = os.path.join(*path)
            self._MkDestDir(base_path)

        # filter relevant items (or all of them if there's no curr_category)
        if curr_category is None:
            # index_exclude indicates which categories to exclude for the "all index"
            if self._site_settings.dest_dir == 'blog':
                #print ">>>>>>>>>>>>>>>>>>>>>>>>>>> First had categories %s" % (str(all_categories))
                use_categories = self._site_settings.index_exclude.Filter(all_categories)
                print ">>>>>>>>>>>>>>>>>>>>>>>>>>> Got categories %s from %s" % (str(use_categories), str(all_categories))
            else:
                use_categories = self._site_settings.index_exclude.Filter(all_categories)
        else:
            # we want only the specified category
            use_categories = [ curr_category ]
        # this avoids having snow match japansnow2024
        excluded_categories = set((self._site_settings.cat_exclude or "").split(','))
        # this allows showing all posts for a trip category, but be careful, it may only work
        # with the "/links.html" postfix.
        if not item_page_override:
            if curr_category in excluded_categories:
                self._log.Info("Got category %s, changing item_page_override from %d to 50", str(curr_category), item_page_override)
                item_page_override = 50
            if curr_category == 'bm':
                item_page_override = 1
                self._log.Info("Got category %s, CHANGED item_page_override to %d", str(curr_category), item_page_override)
            elif curr_category in ('trips', 'clubbing', 'festivals'):
                item_page_override = 3
                self._log.Info("Got category %s, CHANGED item_page_override to %d", str(curr_category), item_page_override)
            elif curr_category in ('edc', 'dreamstate'):
                item_page_override = 2
                self._log.Info("Got category %s, CHANGED item_page_override to %d", str(curr_category), item_page_override)

        relevant_items = []
        for i in items:
            if i.categories:
                for c in i.categories:
                    if c in use_categories:
                        relevant_items.append(i)
                        break
            elif curr_category is None:
                # item has no category. We accept it by default in the "all items" page
                relevant_items.append(i)

        # This allows matching the main index with a category of None, which becomes "None"
        if str(curr_category) in self._site_settings.reverse_categories:
            # sort by increasing date (thus reverse the name "decreasing date" order)
            relevant_items.sort(lambda x, y: cmp(x.date, y.date))

        self._log.Info("Got category %s, for base_filename %s which set item_page_override to %d", str(curr_category), str(base_filename), item_page_override)
        num_item_page = item_page_override or int(self._site_settings.num_item_page)
        assert isinstance(num_item_page, (int, long))
        if num_item_page < 1:
            num_item_page = DEFAULT_ITEMS_PER_PAGE
        self._log.Info("num_item_page for %s/%s/%s is now %d", str(self._site_settings.public_name), str(curr_category), str(base_filename), num_item_page)

        keywords = self._site_settings.AsDict()

        if curr_category:
            title = curr_category.capitalize()
        else:
            title = "All Items"
        keywords["title"] = title

        keywords["curr_url"] = keywords.get("base_url", "") + base_url
        keywords["rel_base_url"] = rel_base
        keywords["last_gen_ts"] = self._last_gen_ts
        keywords["all_categories"] = all_categories
        keywords["curr_category"] = curr_category
        keywords["toc_categories"] = self._site_settings.toc_categories.Filter(all_categories)
        keywords["month_pages"] = month_pages
        keywords["html_toc"] = SiteDefault._TEMPLATE_HTML_TOC
        version = Version()
        keywords["rig3_version"] = "%s-%s" % (version.VersionString(),
                                              version.SvnRevision())

        use_curr_month_in_index = self._site_settings.use_curr_month_in_index
        all_entries = []
        entries = []
        older_date = None
        n = len(relevant_items)
        if n > 0:
            curr_month = self._GetMonth(relevant_items[0].date)
            is_first_page = True

            for j in relevant_items:
                if base_filename == "links":
                    # links.html only displays TOC links, never post bodies
                    all_entries.append(ContentEntry("", j.title, j.date, j.permalink_direct))
                    continue

                entry_month = self._GetMonth(j.date)

                if is_first_page:
                    is_first_page = (entry_month == curr_month and use_curr_month_in_index) \
                                     or (len(entries) < num_item_page)

                if is_first_page:
                    # SiteItem.content_gen is a lambda that generates the content
                    content = j.content_gen(SiteDefault._TEMPLATE_HTML_ENTRY, keywords)
                    entry = ContentEntry(content, j.title, j.date, j.permalink, j.permalink_direct)
                    all_entries.append(entry)
                    entries.append(entry)
                    older_date = (older_date is None) and j.date or max(older_date, j.date)
                else:
                    # TOC only uses title/date/permalink, never entry.content
                    all_entries.append(ContentEntry("", j.title, j.date, j.permalink, j.permalink_direct))

	# This is a special page that only contains links to posts
	if base_filename == "links":
            entries = []

        filename = "%s.html" % base_filename
        keywords["all_entries"] = all_entries
        keywords["entries"] = entries
        keywords["last_content_ts"] = older_date

        content = self._FillTemplate(SiteDefault._TEMPLATE_HTML_INDEX, **keywords)
        self._WriteFile(content, self._site_settings.dest_dir, os.path.join(base_path, filename))

    def _GenerateAtomFeed(self, path, rel_base,
                                curr_category, all_categories,
                                items, month_pages):
        """
        Generates atom feed with most-recent items which match the curr_category.

        SiteItems are not re-ordered, it's up to the caller to order the items
        by decreasing date order.

        - path: A list of sub-directories/sub-path indicating where the files are
            being created. If the list is empty, the files will be created in the root.
            This is used also to generate the proper urls.
        - curr_category: current category to use for this page (acts as a filter)
            or None to accept all categories (even those with no categories)
        - all_categories: list of all categories (used for template to create links)
        - items: list of SiteItem. Items MUST be sorted by decreasing date order.
        - month_pages: list(MonthPageItem(url, date)) for each month page generated for the
            same entries. Can be an empty list but not None. MUST be sorted in
            decreasing date order.
        """
        base_url = "/".join(path)
        if base_url:
            base_url += "/"
        base_path = ""
        if path:
            base_path = os.path.join(*path)
            self._MkDestDir(base_path)

        # filter relevant items (or all of them if there's no curr_category)
        if curr_category is None:
            relevant_items = items
        else:
            relevant_items = []
            for i in items:
                if i.categories:
                    for c in i.categories:
                        if c == curr_category:
                            relevant_items.append(i)
                            break

        if self._site_settings.num_item_atom > 0:
            relevant_items = relevant_items[:self._site_settings.num_item_atom]

        filename = "atom.xml"

        keywords = self._site_settings.AsDict()

        curr_url = keywords.get("base_url", "") + base_url
        keywords["curr_url"] = curr_url

        if curr_category:
            title = curr_category.capitalize()
        else:
            title = "All Items"
        keywords["title"] = title

        keywords["rel_base_url"] = rel_base
        keywords["last_gen_ts"] = self._last_gen_ts
        keywords["month_pages"] = month_pages
        keywords["all_categories"] = all_categories
        keywords["curr_category"] = curr_category
        version = Version()
        keywords["rig3_version"] = "%s-%s" % (version.VersionString(),
                                              version.SvnRevision())

        entries = []
        older_date = None
        for i in relevant_items:
            # Generate the content of the post first
            content = i.content_gen(SiteDefault._TEMPLATE_ATOM_CONTENT, keywords)
            keywords["atom_id"] = self._AtomId(curr_url, i.date, i.title)
            keywords["content"] = content
            # Then generate the <entry> for the post
            content = i.content_gen(SiteDefault._TEMPLATE_ATOM_ENTRY, keywords)
	    entry = ContentEntry(content, i.title, i.date, i.permalink, i.permalink_direct)
            entries.append(entry)
            older_date = (older_date is None) and i.date or max(older_date, i.date)

        keywords["entries"] = entries
        keywords["last_content_ts"] = older_date
        if older_date:
            keywords["last_content_iso"] = self._DateToIso(older_date)
        else:
            keywords["last_content_iso"] = self._DateToIso(self._last_gen_ts)

        # Finally generate the whole feed
        content = self._FillTemplate(SiteDefault._TEMPLATE_ATOM_FEED, **keywords)
        self._WriteFile(content, self._site_settings.dest_dir, os.path.join(base_path, filename))

    def _AtomId(self, curr_url, date, title):
        name = self._SimpleFileName(title)
        return "%s%04d-%02d/%s" % (curr_url,
                                     date.year, date.month,
                                     name)

    def _GenerateSinglePosts(self, path, rel_base,
                                   curr_category, all_categories,
                                   items, month_pages):
        """
        Generates single posts of items which match the curr_category.

        If an item has categories, generate one post per category, in the
        sub-category directory.

        SiteItems are not re-ordered, it's up to the caller to order the items
        by decreasing date order.

        - path: A list of sub-directories/sub-path indicating where the files are
            being created. If the list is empty, the files will be created in the root.
            This is used also to generate the proper urls.
        - curr_category: current category to use for this page (acts as a filter)
            or None to accept all categories (even those with no categories)
        - all_categories: list of all categories (used for template to create links)
        - items: list of SiteItem. Items MUST be sorted by decreasing date order.
        - month_pages: list(MonthPageItem(url, date)) for each month page generated for the
            same entries. Can be an empty list but not None. MUST be sorted in
            decreasing date order.
        """
        base_url = "/".join(path)
        if base_url:
            base_url += "/"
        base_path = ""
        if path:
            base_path = os.path.join(*path)
            self._MkDestDir(base_path)

        # filter relevant items (or all of them if there's no curr_category)
        if curr_category is None:
            relevant_items = items
        else:
            relevant_items = []
            for i in items:
                if i.categories:
                    for c in i.categories:
                        if c == curr_category:
                            relevant_items.append(i)
                            break

        keywords = self._site_settings.AsDict()

        curr_url = keywords.get("base_url", "") + base_url
        keywords["curr_url"] = curr_url

        if curr_category:
            title = curr_category.capitalize()
        else:
            title = "All Items"
        keywords["title"] = title

        keywords["rel_base_url"] = rel_base
        keywords["last_gen_ts"] = self._last_gen_ts
        keywords["month_pages"] = month_pages
        keywords["toc_categories"] = self._site_settings.toc_categories.Filter(all_categories)
        keywords["html_toc"] = SiteDefault._TEMPLATE_HTML_TOC
        keywords["all_categories"] = all_categories
        keywords["curr_category"] = curr_category
        version = Version()
        keywords["rig3_version"] = "%s-%s" % (version.VersionString(),
                                              version.SvnRevision())

        self._log.Info("[%s] Will write posts newer than %s",
            self._site_settings.public_name, str(self._min_generate_date))

        for i in relevant_items:
            # Generate the content of the post, specific to the current category
            if i.categories:
                # If the post has categories, the current one must be one of them
                # since it acts as a filter.
                if not curr_category in i.categories:
                    continue
            elif curr_category is not None:
                # If the post has no categories, we only generate it at the
                # top level when curr_category is null.
                continue

            filename = self._SinglePermalink(i.date, i.title)
            isnew = cmp(i.date, self._min_generate_date)
            if (isnew == -1):
                self._log.Debug("[%s] Not writing %s, %s older than %s",
                    self._site_settings.public_name,
                    filename, str(i.date), str(self._min_generate_date))
                continue


	    # html_entry contains raw permalink_url which we want
            content = i.content_gen(SiteDefault._TEMPLATE_HTML_ENTRY, keywords)
	    # i is SiteItem
	    entry = ContentEntry(content, i.title, i.date, i.permalink, i.permalink_direct)
            keywords["entry"] = entry
            keywords["last_content_ts"] = None

            keywords["filename"] = filename

            # Finally generate the single page for the current category
            content = self._FillTemplate(SiteDefault._TEMPLATE_HTML_SINGLE, **keywords)
            self._WriteFile(content, self._site_settings.dest_dir, os.path.join(base_path, filename))

    def _SinglePermalink(self, date, title):
        name = self._SimpleFileName(title)
        return "post_%04d-%02d-%02d_%s.html" % (date.year, date.month, date.day, name)

    def _GenerateMonthPages(self, path, rel_base,
                                curr_category, all_categories,
                                items, max_num_pages=None):
        """
        Generates months pages with items that match the curr_category.

        SiteItems are not re-ordered, it's up to the caller to re-order the
        items by decreasing date order.

        - path: A list of sub-directories/sub-path indicating where the files are
            being created. If the list is empty, the files will be created in the root.
            This is used also to generate the proper urls.
        - curr_category: current category to use for this page (acts as a filter)
            or None to accept all categories (even those with no categories)
        - all_categories: list of all categories (used for template to create links)
        - items: list of SiteItem. Items MUST be sorted by decreasing date order.
        - max_num_pages: How many pages to create? 0 or None to create them all.

        Returns a list( MonthPageItem(string: URL, date) ) of URLs to the pages just
        created with the date matching the month.
        """
        month_pages = []

        base_url = "/".join(path)
        if base_url:
            base_url += "/"
        base_path = ""
        if path:
            base_path = os.path.join(*path)
            self._MkDestDir(base_path)

        # filter relevant items (or all of them if there's no curr_category)
        if curr_category is None:
            relevant_items = items
        else:
            relevant_items = []
            for i in items:
                if i.categories:
                    for c in i.categories:
                        if c == curr_category:
                            relevant_items.append(i)
                            break

        if str(curr_category) in self._site_settings.reverse_categories:
            # sort by increasing date (thus reverse the name "decreasing date" order)
            relevant_items.sort(lambda x, y: cmp(x.date, y.date))

        by_months = {}
        for i in relevant_items:
            # key is date(year, month), the year and the month.
            # the index is there just to ease sorting.
            key = self._GetMonth(i.date)
            if not key in by_months:
                by_months[key] = []
            by_months[key].append(i)
        relevant_items = None
        keys = by_months.keys()

        # The "natural" sort is to do a reverse sort.
        # If this category is reversed, use an incrementing sort.
        keys.sort(reverse=not str(curr_category) in self._site_settings.reverse_categories)

        np = len(keys)
        for n in xrange(0, np):
            month_key = keys[n]
            year = month_key.year
            month = month_key.month
            filename = self._MonthPageName(year, month)
            month_pages.append(MonthPageItem(filename, month_key))

        keywords = self._site_settings.AsDict()

        if curr_category:
            title = curr_category.capitalize()
        else:
            title = "All Items"
        keywords["title"] = title

        keywords["curr_url"] = keywords.get("base_url", "") + base_url
        keywords["rel_base_url"] = rel_base
        keywords["last_gen_ts"] = self._last_gen_ts
        keywords["all_categories"] = all_categories
        keywords["curr_category"] = curr_category
        keywords["toc_categories"] = self._site_settings.toc_categories.Filter(all_categories)
        keywords["month_pages"] = month_pages
        keywords["html_toc"] = SiteDefault._TEMPLATE_HTML_TOC
        version = Version()
        keywords["rig3_version"] = "%s-%s" % (version.VersionString(),
                                              version.SvnRevision())

        pages = []
        all_entries = []

        min_month = self._min_generate_date.strftime("%Y-%m")
        self._log.Info("[%s] Will write monthly pages >= %s",
            self._site_settings.public_name, min_month)

        for p in month_pages:
            filename = p.url
            month_key = p.date
            will_write = cmp(p.date.strftime("%Y-%m"), min_month) != -1

            entries = []
            older_date = None
            for j in by_months[month_key]:
                # Only render post bodies for months that will actually be written;
                # skipped months only need title/date/permalink for all_entries TOC.
                content = will_write and j.content_gen(SiteDefault._TEMPLATE_HTML_ENTRY, keywords) or ""
                entry = ContentEntry(content, j.title, j.date, j.permalink, j.permalink_direct)
                if will_write:
                    entries.append(entry)
                all_entries.append(entry)
                older_date = (older_date is None) and j.date or max(older_date, j.date)
            if will_write:
                pages.append((p, filename, entries, older_date))
            else:
                self._log.Debug("[%s] Not writing %s, %s older than %s",
                    self._site_settings.public_name,
                    filename, p.date.strftime("%Y-%m"), min_month)

        keywords["all_entries"] = all_entries

        for page in pages:
            p = page[0]
            filename = page[1]
            keywords["entries"] = page[2]
            keywords["last_content_ts"] = page[3]
            keywords["title"] = title + " - " + p.date.strftime("%B %Y")

            content = self._FillTemplate(SiteDefault._TEMPLATE_HTML_MONTH, **keywords)
            self._WriteFile(content, self._site_settings.dest_dir, os.path.join(base_path, filename))

        return month_pages

    def _MonthPageName(self, year, month):
        return "%04d-%02d.html" % (year, month)

    def _AnchorLink(self, year, month, title):
        name = self._SimpleFileName(title)
        return "%s#%s" % (self._MonthPageName(year, month), name), name

    def GenerateItem(self, source_item):
        """
        Generates a new photoblog entry, which may have an index and/or may have an album.

        Returns a SiteItem that describes an entry for the site's pages.

        If the source item is not suitable (i.e. generates no data),
        the method must return None and the caller must be prepared to ignore it.

        This basically converts a SourceItem into a SiteItem.

        Arguments:
        - source_item: An instance of SourceItem.
        """
        self._log.Info(">>>> Before GenItem which renders files before checking category")
        may_have_images, all_files, izu_file, html_file, title, rel_dir = \
                                            self._GenItem_GetFiles(source_item)

        # Pre-filter by cat_filter using line 1-2 tags before parsing/rendering or running img-gen
        pre_encoding = source_item.source_settings.encoding or self._site_settings.encoding
        first_tags = None
        if izu_file and html_file != "@content":
            first_tags = IzuParser(self._log, None, None).ParseFileFirstLine(izu_file, pre_encoding)
        elif html_file == "@content":
            first_tags = source_item.tags
        elif html_file:
            first_tags = IzuParser(self._log, None, None).ParseFileFirstLine(html_file, pre_encoding)
        if first_tags and first_tags.get("cat"):
            first_cats = first_tags["cat"].keys()
            if not self._site_settings.cat_filter.Matches(first_cats):
                self._log.Debug(">>>> Pre-skip %s (cat no match: %s)", title, str(first_cats))
                return None

        # TODO keep 2 keyword dicts: the main site_settings which does NOT
        # need to be hashed for the cache (cache gets cleared on settings)
        # and a 2nd keyword local for here. Pre-Hash the 2nd then merge
        # then in the 2-gen methods hash the _extra_keywords separately
        keywords = self._site_settings.AsDict()
        keywords.update(source_item.source_settings.AsDict())

        # Only hash settings that actually affect izu/html rendering (not cat_exclude, index_exclude, etc.)
        _RENDER_KEYS = ("rig_base", "img_gen_script", "encoding", "dest_dir",
                        "youtube_html", "youtube_sx", "youtube_sy",
                        "rig_thumb_url", "rig_img_url", "rig_album_url",
                        "rig_img_size", "base_url")
        cache_keywords = dict((k, keywords.get(k)) for k in _RENDER_KEYS)
        if html_file == "@content":
            item_key = source_item
        elif hasattr(source_item, "rel_dir") and source_item.rel_dir:
            item_key = source_item.rel_dir
        else:
            item_key = source_item.rel_file
        section_cache_key = [ item_key,
                              may_have_images,
                              izu_file,
                              html_file,
                              rel_dir,
                              cache_keywords ]

        section_args = [ source_item,
                         may_have_images,
                         izu_file,
                         html_file,
                         rel_dir,
                         keywords ]

        sections, tags = self._cache.Compute(
                 section_cache_key,
                 lambda: self._GenItem_GetSections(*section_args),
                 stat_prefix="1.1 Izu",
                 use_cache=self._enable_cache)

        if sections is None:
            return None

        # Are item categories accepted on this site?
        cats = tags.get("cat", {}).keys()
        if not self._site_settings.cat_filter.Matches(cats):
            self._log.Info(">>>> "+ title +" izu cat no match: "+str(cats))
            return None
        self._log.Info(">>>> "+ title +" izu cat did match: "+str(cats))
        cats.sort()

        return self.__GenItem_CreateSiteItem(source_item,
                                             may_have_images,
                                             all_files,
                                             rel_dir,
                                             keywords,
                                             sections,
                                             tags,
                                             cats,
                                             title)

    def _GenItem_GetFiles(self, source_item):
        may_have_images = False
        all_files = None
        izu_file = None
        html_file = None
        rel_dir = None
        title = None

        if isinstance(source_item, SourceDir):
            rel_dir = source_item.rel_dir
            all_files = source_item.all_files
            may_have_images = True
            title = rel_dir.basename()
            if self.INDEX_IZU in all_files:
                izu_file = rel_dir.join(self.INDEX_IZU)
            elif self.INDEX_HTML in all_files:
                html_file = rel_dir.join(self.INDEX_HTML)

        elif isinstance(source_item, SourceFile):
            rel_file = source_item.rel_file
            title = rel_file.basename()
            if rel_file.rel_curr.endswith(self.EXT_IZU):
                izu_file = rel_file
                title = title[:-1 * len(self.EXT_IZU)]  # remove ext from title
            elif rel_file.rel_curr.endswith(self.EXT_HTML):
                html_file = rel_file
                title = title[:-1 * len(self.EXT_HTML)]  # remove ext from title

        elif isinstance(source_item, SourceContent):
            html_file = "@content"
            title = source_item.title
            may_have_images = True
            all_files = []
            izu_file = source_item.rel_file
            rel_dir = izu_file.dirname()

        else:
            raise NotImplementedError("TODO support %s" % repr(source_item))

        return may_have_images, all_files, izu_file, html_file, title, rel_dir

    # this is called as a lambda inside a cache function, so it's not convenient to
    # process the date updates outside of this method.
    def _GenItem_GetSections(self,
                              source_item,
                              may_have_images,
                              izu_file,
                              html_file,
                              rel_dir,
                              keywords):
        sections = {}
        tags = {}

        if source_item.source_settings.encoding:
            encoding = source_item.source_settings.encoding
        else:
            encoding = self._site_settings.encoding

        if izu_file:
            self._log.Info("[%s] GenItem called from GenerateItem Render '%s' to HTML with IzuParser (before knowing cat or date) ",
                           self._site_settings.public_name,
                           izu_file)


            p = IzuParser(self._log,
                              keywords["rig_base"],
                              keywords["img_gen_script"])
            if html_file == "@content":
                tags = source_item.tags
                _, sections = p.RenderStringToHtml(source_item.content, encoding, source_item.rel_file)
            else:
                tags = p.ParseFileFirstLine(izu_file, encoding)
                if "encoding" in tags:
                    encoding = tags["encoding"]
                tags, sections = p.RenderFileToHtml(izu_file, encoding)

            # source_item is either a SourceFile or SourceDir object.
            # Try explicit [izu:date:...] tag, then directory or file basename, before
            # falling back to 1900-01-01 (which forces full page regeneration).
            date = tags.get("date")
            if not date:
                if hasattr(source_item, "rel_dir") and source_item.rel_dir:
                    date, _ = self._DateAndTitleFromTitle(source_item.rel_dir.basename())
                elif hasattr(source_item, "rel_file") and source_item.rel_file:
                    date, _ = self._DateAndTitleFromTitle(source_item.rel_file.basename())
            if not date:
                # Force outputting of all files since we don't have a date.
                date = datetime(1900,1,1, 0,0,0);
                self._log.Info("%s: couldn't get date, setting to %s" %
                       ( izu_file, str(date)))
            isnew = cmp(date, self._min_generate_date)
            self._log.Info("%s: Current last date: %s, post date: %s, newer? %d" %
                   ( izu_file, str(self._min_generate_date), str(date), isnew))
            # We found a post older than the minimal date
            if isnew == -1:
                self._min_generate_date = date
                self._log.Info(">>> New oldest date: %s" %
                       (str(self._min_generate_date)))

            for k, v in sections.iteritems():
                if isinstance(v, (str, unicode)):
                    if may_have_images:
                        keywords["curr_album"] = urllib.quote(rel_dir.rel_curr)
                    template = Template(self._log, source=v)
                    sections[k] = template.Generate(keywords)
		    # munge HTML for public blog if it contains a private picture link
		    if self._site_settings.dest_dir == 'blog':
			sections[k] = re.sub('="?/myblog/[^>]*', '=', sections[k]);
			sections[k] = re.sub('="?/PrivPix[^ >]*', '=', sections[k]);
                elif k == "images":
                    if may_have_images:
                        keywords["curr_album"] = urllib.quote(rel_dir.rel_curr)
                        keywords["lines"] = [v]  # one line of many columns
                        content = self._FillTemplate(SiteDefault._TEMPLATE_IMG_TABLE, **keywords)
                        template = Template(self._log, source=content)
                        sections[k] = template.Generate(keywords)
                    else:
                        sections[k] = ""

        elif html_file:
            sections["html"] = self._ReadFile(html_file, encoding)
            izu_parser = IzuParser(self._log,
                                   keywords["rig_base"],
                                   keywords["img_gen_script"])
            tags = izu_parser.ParseFirstLine(sections["html"])
        else:
            self._log.Debug("No content for source %s", source_item)
            return None, None

        if sections.has_key("html"):
	    if self._site_settings.dest_dir == 'blog':
		# munge HTML for public blog if it contains a private picture link
		sections["html"] = re.sub('="?/myblog/[^>]*', '=', sections["html"]);
		sections["html"] = re.sub('="?/PrivPix[^ >]*', '=', sections["html"]);

        return sections, tags

    def __GenItem_CreateSiteItem(self,
                                 source_item,
                                 may_have_images,
                                 all_files,
                                 rel_dir,
                                 keywords,
                                 sections,
                                 tags,
                                 cats,
                                 title):
	self._log.Info("Processing file/dir "+title) # DEBUG
        date, title = self._DateAndTitleFromTitle(title)
        date = tags.get("date", date)     # override directory's date
        if not date:
            print "Missing Date for %s" % title;
            sys.exit(1)
            # I don't want to run this:
            date = self._last_gen_ts
        title = tags.get("title", title)  # override directory's title

        img_params = None
        if may_have_images and not "images" in sections:
            img_params = { "rel_dir": rel_dir, "all_files":list(all_files) }

        keywords["title"] = title
        keywords["sections"] = dict(sections)
        keywords["date"] = date
        keywords["date_iso"] = self._DateToIso(date)
        keywords["tags"] = dict(tags)
        keywords["categories"] = list(cats)
        # anchorlink is always relative to the current page
        anchorlink_url, anchorlink_name = self._AnchorLink(date.year, date.month, title)
        keywords["anchorlink_url"] = anchorlink_url
        keywords["anchorlink_name"] = anchorlink_name
        # the last segment of the permalink
        permalink_url = self._SinglePermalink(date, title)
        keywords["permalink_url"] = permalink_url
        keywords["rel_permalink_url"] = permalink_url
        keywords["abs_permalink_url"] = permalink_url
        keywords["_cache_key"] = self._cache.GetKey(keywords)

        return SiteItem(source_item,
                        date,
                        title,
                        anchorlink_url,
			permalink_url,
                        categories=cats,
                        content_gen=lambda template, extra=None: \
                            self.__GenItem_GenContent(template, keywords, img_params, extra))

    def __GenItem_GenContent(self, _template, _keywords, _img_params, _extra_keywords=None):
        # we need to make sure we can't contaminate the caller's dictionaries
        # so we just duplicate them here. Also we make sure not to use any
        # variables which are declared in the outer method.
        if _extra_keywords:
            _temp = dict(_extra_keywords)
            _temp.update(_keywords)
            _keywords = _temp
        else:
            _keywords = dict(_keywords)

        if _img_params:
            _html_img = self._GenerateImages(_img_params["rel_dir"],
                                             _img_params["all_files"],
                                             _keywords)
            if _html_img:
                _keywords["sections"]["images"] = _html_img

        if "curr_category" in _keywords:
            # We need to update some keywords depending on the current category
            # being generated.
            curr_category = _keywords["curr_category"]
            permalink_url = _keywords["permalink_url"]
            categories    = _keywords["categories"]

            # relative permalink, relative to the current page.
            # For an index, this links to the sub-category page if the post has categories.
            #rel_permalink_url = (not curr_category) and (categories and ("cat/" + categories[0] + "/") or "") or ""
            rel_permalink_url = (not curr_category) and (categories and ("/perso/" + categories[0] + "/") or "") or ""
            rel_permalink_url += permalink_url

            # absolute permalink, if current url is defined
            curr_url = _keywords["curr_url"]
            abs_permalink_url = (curr_url or "") + rel_permalink_url

            _keywords["rel_permalink_url"] = rel_permalink_url
            _keywords["abs_permalink_url"] = abs_permalink_url

        # Check the generator cache (include _template_ts so in-place template edits bust 2.2 Content)
        _cache_key = [ _template, _keywords["_cache_key"], self._template_ts ]
        if _extra_keywords:
            _key_temp_dict = _extra_keywords.copy()
            # Strip volatile/page-level keys unused by entry templates so new months
            # or category/config changes don't bust all 2.2 Content cache entries.
            for _k in ("last_gen_ts", "last_content_iso", "month_pages",
                       "all_categories", "toc_categories", "all_entries", "entries",
                       "cat_exclude", "index_exclude", "reverse_categories"):
                _key_temp_dict.pop(_k, None)
            _cache_key.append(_key_temp_dict)

        _content = self._cache.Compute(
               _cache_key,
               lambda: self._FillTemplate(_template, **_keywords),
               stat_prefix="2.2 Content",
               use_cache=self._enable_cache)

        return _content

    def _GenerateImages(self, source_dir, all_files, keywords):
        """
        Generates a table with images.

        Arguments:
        - source_dir: DirParser.RelDir (abs_base + rel_curr + abs_dir)
        - all_files: List of "interesting/acceptable" files in the directory.
        - keywords: SiteItem keywords (e.g. specific to current blog entry)

        Heuristics:
        - if rating+ images are present, show them with a width of 400 or 300
        - if rating- images are present, show them as thumbnails
        - otherwise, simply returns a link on the album (TODO later: sample based on date)
        - if there are no files that look suitable for rig, returns None

        Also, Rig-specific stuff:
        - all links point on the albums (i.e. parent directory)
        - The image pattern means there might be several variations
          (.jpg/.mov) for the same image index. For movies, uses the
          snapshot if present.

        TODO: currently has a lot of hardcoded things that should go into
        site-dependent prefs.
        """
        rig_base = keywords["rig_base"]
        if not rig_base:
            self._log.Info("[%s] No rig_base, no images auto-generated for %s",
                           self._site_settings.public_name,
                           source_dir.rel_curr)
            return None

	if rig_base == "DISABLED":
            self._log.Info("rig_base disabled, no images generated for %s", source_dir.rel_curr)
            return None

        img_pattern = None
        if keywords:
            img_pattern = keywords.get("img_pattern")
        if not img_pattern:
            img_pattern = self._IMG_PATTERN

        images = {}
        # images: index => { "top_rating": number,
        #                    "files": [ pattern.groupdict + "full": leaf name ] }
        num_excellent = 0
        num_good = 0
        num_images = 0
        num_normal = 0
        for filename in all_files:
            m = img_pattern.match(filename)
            if m:
                num_images += 1
                index = m.group("index")
                entry = images[index] = images.get(index,
                                                   { "top_rating": self._RATING_BASE,
                                                     "top_name": None,
                                                     "files": [],
                                                     "ts": [] })
                rating = self._GetRating(m.group("rating"))
                num_normal += (rating == self._RATING_DEFAULT and 1 or 0)
                num_good += (rating == self._RATING_GOOD and 1 or 0)
                num_excellent += (rating == self._RATING_EXCELLENT and 1 or 0)
                if rating > entry["top_rating"]:
                    entry["top_rating"] = rating
                    entry["top_name"] = filename
                entry["files"].append(filename)

        nums = (num_excellent, num_good, num_images, num_normal)

        # Direct call: __GenImage_CreateHtml takes ~0.01ms/item (0.05s total), whereas
        # hashing RelDir + disk cache lookup took ~80s.
        return self.__GenImage_CreateHtml(source_dir, nums, images, keywords)

    def __GenImage_CreateHtml(self, source_dir, nums, images, keywords):
        # TODO: the heuristics below are lousy. Works for me, and even that
        # is questionable and all these constants... pfff. Need something
        # better. Maybe some inline-python mini-rules in the prefs?

        num_excellent, num_good, num_images, num_normal = nums
        series = []
        if num_excellent or num_good:

            if num_excellent:
                # We got some excellent-rated images.
                # Display them all with large previews with a max size ranging
                # from 300 to 800px depending on the number of images.
                size = 400
                if num_excellent > 2:
                    size = 512
                keys = images.keys()
                keys.sort()
                links = []
                for key in keys:
                    entry = images[key]
                    if entry["top_rating"] == self._RATING_EXCELLENT:
                        links.append(self._GetRigLink(keywords, source_dir, entry["top_name"], size))
                series.append(links)

            if num_good:
                # We got some good-rated images. Put them under the excellent ones if any.
                # Display them all with large previews with a max size ranging
                # from 200 to 400px depending on the number of images.
                size = 300
                if num_good > 2:
                    size = max(200, 400 / num_good)
                keys = images.keys()
                keys.sort()
                merge_in_excellent = len(series) > 0 and (num_excellent == 1 or num_good == 1)
                if merge_in_excellent:
                    links = series[0]
                else:
                    links = []
                for key in keys:
                    entry = images[key]
                    if entry["top_rating"] == self._RATING_GOOD:
                        links.append(self._GetRigLink(keywords, source_dir, entry["top_name"], size))
                if not merge_in_excellent:
                    series.append(links)

        #elif num_normal > 0 and num_normal <= 6:  # TODO: max_num_normal site pref
        # FIXME(merlin): I've disabled this, I don't want normal thumbnails
        elif 0:  # TODO: max_num_normal site pref
            # We got some up to 6 normal-rated images.
            # Display them using the default preview size.
            keys = images.keys()
            keys.sort()
            links = []
            for key in keys:
                entry = images[key]
                if entry["top_rating"] == self._RATING_DEFAULT:
                    links.append(self._GetRigLink(keywords, source_dir, entry["top_name"], -1))
            series.append(links)

        else:
            # Note: use else (not elif num_images) because non-rated photo filenames don't
            # match img_pattern (num_images == 0), yet we still want the album link.
            # There are some images but none is considered good enough for the
            # auto-preview. Just generate a link on the album.
            #
            # TODO: the static string should move to the HTML template.
            # TODO: it would make sense to display this even for the other cases
            #       if there were other images not shown.
            title = (keywords and "title" in keywords) and keywords["title"] or None
            return "See more images for " + self._GetRigLink(keywords, source_dir, None, None, title)

        if series:
            content = self._FillTemplate(SiteDefault._TEMPLATE_IMG_TABLE,
                                         theme=keywords["theme"],
                                         lines=series)
            return content
        return None

    def _GetRigLink(self, keywords, source_dir, leafname, size, title=None):
        """
        Generates the URL to a rig image, with a caption, that links to the given image
        (or the album if there's no image).
        Size: Max pixel size or -1 for a thumbnail.

        If title is not None, it is used as the album title or image tooltip.
        If title is None, leafname is used for the image tooltip and the
        directory name is used for the album title.

        If leafname & size are None, creates an URL to the album.

        TODO: site prefs (base url, size, title, thumbnail size, quality)
        """
        album_title = title or cgi.escape(os.path.basename(source_dir.rel_curr))
        album = source_dir.rel_curr
        link = self._RigAlbumLink(keywords, album)
        if leafname:
            tooltip = title or os.path.splitext(leafname)[0]
            link = self._RigImgLink(keywords, album, leafname)
            img = self._RigThumbLink(keywords, album, leafname, size)
            content = '<img title="%(title)s" alt="%(title)s" src="%(img)s"/>' % {
                "title": tooltip,
                "img": img }
        else:
            content = album_title
        html = '<a title="%(title)s" href="%(link)s">%(content)s</a>' % {
            "title": album_title,
            "link": link,
            "content": content }
        return html

    # Utilities, overridable for unit tests

    def _DateToIso(self, date):
        return datetime.utcfromtimestamp(time.mktime(time.gmtime(time.mktime( date.timetuple() )))).isoformat() + "Z"

    def _RigAlbumLink(self, keywords, album):
        if not keywords["rig_base"]:
            return ""
        k = dict(keywords)
        k["album"] = urllib.quote(album)
        return k["rig_album_url"] % k

    def _RigImgLink(self, keywords, album, img):
        if not keywords["rig_base"]:
            return ""
        k = dict(keywords)
        k["album"] = urllib.quote(album)
        k["img"] = urllib.quote(img)
        return k["rig_img_url"] % k

    def _RigThumbLink(self, keywords, album, img, size):
        if not keywords["rig_base"]:
            return ""
        k = dict(keywords)
        k["album"] = urllib.quote(album)
        k["img"] = urllib.quote(img)
        k["size"] = urllib.quote(str(size))
        return k["rig_thumb_url"] % k

    def _GetRating(self, ascii):
        return self._RATING.get(ascii, self._RATING_DEFAULT)

    def _ReadFile(self, full_path, encoding):
        """
        Returns the content of a file as a string.
        Will raise an IOError if the file cannot be read.
        """
        if isinstance(full_path, RelPath):
            full_path = full_path.abs_path

        # First line may have some izu tags
        tags = IzuParser(self._log, None, None).ParseFileFirstLine(full_path, encoding)
        encoding = tags.get("encoding", encoding)

        f = open(full_path, "rU")
        try:
            raw = f.read()
        finally:
            f.close()
        enc = encoding or "iso-8859-1"
        try:
            data = raw.decode(enc)
        except UnicodeDecodeError:
            self._log.Debug("File %s is not valid %s; falling back to iso-8859-1", full_path, enc)
            data = raw.decode("iso-8859-1")

        # Internally we only process ISO-8859-1 and replace
        # unknown entities by their XML hexa encoding
        data = data.encode("iso-8859-1", "xmlcharrefreplace")

        return data

    def _WriteFile(self, data, dest_dir, leafname):
        """
        Writes the given data to the given directory and leaf name.

        If you need the leafname to be sanitized (i.e. if used later in
        URLs), then call _SimpleFileName first.

        If data is None or anything empty (list, string, whatever), it will
        generate an empty file, but a file should be created nonetheless.
        Otherwise data can be anything that can be formatted with str().
        The file is open in binary mode so data need not be human-readable text.

        If the destination exists, it will be overwritten.

        Returns the actual full pathname written to.

        This method is extracted so that it can be mocked in unit tests.
        """

	# munge links for public and private blogs
	data = re.sub('../../media/', '/rigmedia/', data)
# Code now outputs /perso/ here and in the template, instead of cat/...
#	# rewrite all cat URLS to /perso, even in the private blog, except for
#	# a private only category not available under /perso (google in this case)
#	#data = re.sub('../../cat/(?!google)', '/perso/', data)
#	#data = re.sub('href="cat/(?!google)', 'href="/perso/', data)
#	data = re.sub('../../cat/', '/perso/', data)
#	data = re.sub('href="cat/', 'href="/perso/', data)

# Moved to .rig3rc in  cat_exclude
#	if self._site_settings.dest_dir == 'blog':
#	    # public blog gets hidden links
#	    data = re.sub(r'\| <a href="/perso/osa/">Osa</a> ', '', data)
#	    data = re.sub(r'\| <a href="/perso/google/">Google</a> ', '', data)
#	    data = re.sub(r'\| <a href="/perso/family/">Family</a> ', '', data)
#	    # munge links for public blog
#	    data = re.sub('../../">All', '/perso/blog/">All', data)
#
#	# Hide these links everywhere, they're spammy.
#	data = re.sub(r'\| <a href="/perso/oshkosh/">Oshkosh</a> ', '', data)
#	data = re.sub(r'\| <a href="/perso/japan2013/">Japan2013</a> ', '', data)

        dest_file = os.path.join(dest_dir, leafname)
        if self._dry_run:
            self._log.Info("[%s] (Dry-Run) Would write %s",
                           self._site_settings.public_name,
                           dest_file)
        else:
            self._log.Info("[%s] Write %s",
                           self._site_settings.public_name,
                           dest_file)

            f = codecs.open(dest_file, mode="wb",
                            encoding="utf-8",
                            errors="xmlcharrefreplace")
            # Internally the data was processed as iso-8859-1 (with xmlcharrefreplace
            # for non-Latin-1 codepoints). Decode to unicode and restore non-ASCII
            # numeric entities back to native UTF-8 characters (keeping ASCII entities
            # like &amp;, &lt;, &gt;, &quot; intact).
            text_u = data.decode("iso-8859-1") if isinstance(data, str) else data
            f.write(_UnescapeNonAsciiEntities(text_u))
            f.close()
        return dest_file

    def _SimpleFileName(self, leafname, maxlen=0):
        """
        Sanitizes a file name or a path name to a single filename compatible
        with a URL with no need for fancy URL escaping.
        - Aggregates multiples "separators" such as spaces or dashes into single dashes.
        - Aggregates non-alphanums into single underscores.
        - If the name is too long, keep a shorter version with a CRC at the end.
        Returns the new file name.
        """

        ACCENT_MAP = {
            u'é': u'e', u'è': u'e', u'ê': u'e', u'ë': u'e',
            u'É': u'E', u'È': u'E', u'Ê': u'E', u'Ë': u'E',
            u'à': u'a', u'â': u'a', u'î': u'i', u'ï': u'i',
            u'ô': u'o', u'û': u'u', u'ù': u'u', u'ç': u'c',
        }

        name = leafname
        # Do not mangle accents
        #print "--------------- Got name      %s" % (str(name))
        if isinstance(name, str):
            try:
                name = name.decode('utf-8')
            except UnicodeDecodeError:
                name = name.decode('iso-8859-1')

        # Direct translation: replace é with e, etc.
        for accent_char, ascii_char in ACCENT_MAP.items():
            name = name.replace(accent_char, ascii_char)

        # Now that accents are gone, convert to standard ASCII string safely
        name = name.encode('ascii', 'ignore')
        #print "--------------- normalized to %s" % (str(name))


        name = re.sub(r"[ /\\-]+", "-", name)
        name = re.sub(r"[^a-zA-Z0-9-]+", "_", name)
        #print "--------------- Final name    %s" % (str(name))

        if maxlen <= 0:
            maxlen = self._site_settings.mangled_name_len
        if maxlen > 0 and len(name) > maxlen:
            # The adler32 CRC is returned as an int and can thus "seem" negative
            # convert to its true long 64-bit value, always positive
            crc = zlib.adler32(leafname) & 0x0FFffFFffL
            crc = "%8x" % crc
            if name.endswith("_"):
                name = name[:maxlen - len(crc)] + crc
            else:
                name = name[:maxlen - 1 - len(crc)] + "_" + crc
        return name

    def _FillTemplate(self, template, **keywords):
        """
        Renders the given template with the given theme.
        Keywords are the special variables expected by the given template.
        Returns the generated HTML as a string.
        """
        assert "theme" in keywords
        template_file = self._TemplatePath(path=template, **keywords)
        template_dirs = self._TemplateThemeDirs(**keywords)
        template = Template.FromFile(self._log, template_file)
        result = template.Generate(keywords, template_dirs=template_dirs)
        return result

    def _DateAndTitleFromTitle(self, title, keywords=None):
        """
        Parses the a title and extract a date and the real title.
        Returns:
        - a tuple (datetime, title)
        - or (None, original title)
        """
        dt = None
        ti = title

        date_ymd_pattern = None
        if keywords:
            date_ymd_pattern = keywords.get("date_ymd_pattern")
        if not date_ymd_pattern:
            date_ymd_pattern = self._DATE_YMD

        m = date_ymd_pattern.match(title)

        if m:
            ti = (m.group("rest") or "")
            # Default H:M:S changed from 0:0:0 to 1:1:1 (rationale lost)
            try:
                dt = datetime(int(m.group("year" ) or 0),
                              int(m.group("month") or 1),
                              int(m.group("day"  ) or 1),
                              int(m.group("hour" ) or 1),
                              int(m.group("min"  ) or 1),
                              int(m.group("sec"  ) or 1))
            except ValueError, e:
                self._log.Warn("Failed to extract date from title '%s': %s", title, str(e))

            # Fall back, trying again without the time part
            try:
                if dt is None:
                    dt = datetime(int(m.group("year" ) or 0),
                                  int(m.group("month") or 1),
                                  int(m.group("day"  ) or 1),
                                  1,
                                  1,
                                  1)
            except ValueError, e:
                # This time we don't ignore it. If you get an exception here, please
                # check your title or adjust the regexps for your site.
                self._log.Exception("Failed to extract date from title '%s': %s", title, str(e))
                raise

        # get the title, replacing all underscores by spaces
        # also collapse all whitespace to single space
        ti = re.sub("[ _\t\f\r\n]+", " ", ti)
        return (dt, ti.strip())

    def _GetMonth(self, _date):
        """
        Given a datetime object, returns a date with only the year and the
        month and the day set to 1.
        """
        return date(_date.year, _date.month, 1)

    def _ClearCache(self, site_settings):
        """
        Computes a "cache coherency" key that combines the current site
        settings, the rig version and the templates timestamps. Store
        this key in the cache. If we fail to find it, it means either that
        the cache was empty or that one of the parameters changed and we
        consequently clear the cache.
        """
        rig_version = Version()
        # Marc MM hack, now that pages are html includes, changing the theme should not
        # Force regneration of all headers (TODO FIXME)
        cache_coherency_key = {
            "site settings": site_settings,
            "theme": site_settings.theme,
            "theme dirs": self._TemplateThemeDirs(theme=site_settings.theme),
            "theme TS": PathTimestamp(self._TemplateThemeDirs(theme=site_settings.theme)),
            "rig3 vers str": rig_version.VersionString(),
            "rig3 svn rev": rig_version.SvnRevision()
            }
        hash_key = self._cache.GetKey(cache_coherency_key)

        f = self._enable_cache and self._hash_store.Contains(hash_key)

        if self._debug_cache:
            self._log.Debug("Cache Coherency key [site=%s, found=%s, hash=%s] = %s",
                            site_settings.public_name,
                            f,
                            hash_key,
                            repr(cache_coherency_key))

        # Track template/theme changes separately from full site_settings so editing
        # a template or changing template_dir automatically regenerates all HTML pages
        # (clearing _hash_store and forcing _min_generate_date=1900-01-01) while
        # keeping 1.1 Izu and /var/tmp/rig3-img-gen-cache intact.
        template_coherency_key = {
            "theme": site_settings.theme,
            "template_dir": site_settings.template_dir,
            "theme TS": self._template_ts,
            }
        template_hash_key = self._cache.GetKey(template_coherency_key)
        if self._enable_cache and not self._hash_store.Contains(template_hash_key):
            self._log.Info("[%s] Templates changed (theme=%s, dir=%s, ts=%s); "
                           "clearing page hash store and regenerating all HTML pages "
                           "(keeping 1.1 Izu and img-gen caches).",
                           self._site_settings.public_name,
                           site_settings.theme,
                           site_settings.template_dir,
                           self._template_ts)
            self._hash_store.Clear()
            self._hash_store.Add(template_hash_key)
            self._min_generate_date = datetime(1900, 1, 1, 0, 0, 0)

        # Marc MM (TODO FIXME): disable cache clearing, it takes too long if it triggers and don't hvae
        # time for it.
        if not f:
            self._log.Info("[%s] Cache coherency key changed (settings/templates/version); "
                           "NOT clearing cache automatically. Manually delete %s if a full rebuild is needed.",
                           self._site_settings.public_name, self._site_settings.cache_dir)
            #self._cache.Clear()
            #self._hash_store.Clear()
            #self._hash_store.Add(hash_key)



#------------------------
# Local Variables:
# mode: python
# tab-width: 8
# py-continuation-offset: 4
# py-indent-offset: 4
# sentence-end-double-space: nil
# fill-column: 79
# End:
