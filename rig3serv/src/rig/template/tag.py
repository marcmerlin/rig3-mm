#!/usr/bin/python
#-----------------------------------------------------------------------------|
"""
Rig3 module: Template generator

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

import os
import re
import cgi
import urllib
import hashlib

_RE_FIRST_WORD = re.compile(r"\s*(\w+)\s+(.*)")
_RE_URL = re.compile(r"(?:(?P<proto>[a-z]+)://(?P<host>[^/#]+))?(?P<path>.*)")

#------------------------
class Tag(object):
    """
    A tag definition:
    - has_content (boolean): True if this kind of tag requires a content and
                             an end-tag marker.
    """
    def __init__(self, tag, has_content):
        self._tag = tag
        self._has_content = has_content

    def Tag(self):
        return self._tag

    def HasContent(self):
        return self._has_content

    def Generate(self, log, tag_node, context):
        """
        Generates content for the tag node for the given context.
        Returns a string with the generated content.
        """
        raise NotImplementedError("TagDef is abstract")


#------------------------
class TagComment(Tag):
    """
    Tag that represents a comment. It has no content.
    Template syntax:
      [[# .... anything is a comment till the end marker]]
    """
    def __init__(self):
        super(TagComment, self).__init__(tag="#", has_content=False)

    def Generate(self, log, tag_node, context):
        return ""


#------------------------
class TagRaw(Tag):
    """
    Tag that represents a raw expression expansion. The data is represented as-is.
    Template syntax:
      [[raw python_expression]]
    """
    def __init__(self):
        super(TagRaw, self).__init__(tag="raw", has_content=False)

    def Generate(self, log, tag_node, context):
        try:
            result = eval(tag_node.Parameters(), dict(context))
            if not isinstance(result, (str, unicode)):
                result = str(result)
            return result
        except Exception, e:
            raise Exception("%s: %s\nTag: %s\nContext: %s\n" %
                            (type(e), e, tag_node, context))
        return result


_RE_RAW_AMP = re.compile(r"&(?!#(?:\d+|x[0-9a-fA-F]+);)")
_RE_NON_ASCII_ENTITY = re.compile(r"&#(\d+);")


def _UnescapeNonAsciiEntities(u):
    def _repl(m):
        code = int(m.group(1))
        if 128 <= code <= 0x10ffff and not (0xd800 <= code <= 0xdfff):
            return unichr(code)
        return m.group(0)
    return _RE_NON_ASCII_ENTITY.sub(_repl, u)


def _EscapeHtmlPreserveEntities(s):
    s = _RE_RAW_AMP.sub("&amp;", s)
    s = s.replace("<", "&lt;")
    s = s.replace(">", "&gt;")
    return s


#------------------------
class TagHtml(Tag):
    """
    Tag that represents an expression expansion with html encoding.
    Template syntax:
      [[html python_expression]]
    """
    def __init__(self):
        super(TagHtml, self).__init__(tag="html", has_content=False)

    def Generate(self, log, tag_node, context):
        try:
            result = eval(tag_node.Parameters(), dict(context))
            if not isinstance(result, (str, unicode)):
                result = str(result)
            return _EscapeHtmlPreserveEntities(result)
        except Exception, e:
            raise e.__class__("%s\nTag: %s\nContext: %s" % (e, tag_node, context))


#------------------------
class TagXml(Tag):
    """
    Tag that represents an expression expansion with xml encoding.
    Template syntax:
      [[xml python_expression]]

    Note: this is implemented exactly like the [[html]] tag. The difference
    is purely semantic.
    """
    def __init__(self):
        super(TagXml, self).__init__(tag="xml", has_content=False)

    def Generate(self, log, tag_node, context):
        try:
            result = eval(tag_node.Parameters(), dict(context))
            if not isinstance(result, (str, unicode)):
                result = str(result)
            return _EscapeHtmlPreserveEntities(result)
        except Exception, e:
            raise e.__class__("%s\nTag: %s\nContext: %s" % (e, tag_node, context))
        return result


#------------------------
class TagUrl(Tag):
    """
    Tag that represents an expression expansion with url encoding
    Template syntax:
      [[url python_expression]]
    """
    def __init__(self):
        super(TagUrl, self).__init__(tag="url", has_content=False)

    def Generate(self, log, tag_node, context):
        try:
            result = eval(tag_node.Parameters(), dict(context))
            if not isinstance(result, (str, unicode)):
                result = str(result)
            result = _RE_URL.sub(_UrlEncode, result)
        except Exception, e:
            raise e.__class__("%s\nTag: %s\nContext: %s" % (e, tag_node, context))
        return result

def _UrlEncode(m):
    proto = m.group("proto") or ""
    if proto:
        proto = urllib.quote(proto, "") + "://"
    host = m.group("host") or ""
    if host:
        host = urllib.quote(host, ".:@")
    path = m.group("path") or ""
    if path:
        path = urllib.quote(path, "/#")
    return "%s%s%s" % (proto, host, path)


#------------------------
class TagFor(Tag):
    """
    Tag that represents a for loop. It has a content.
    Template syntax:
      [[for x in python_expression]] content [[end]]
    """
    def __init__(self):
        super(TagFor, self).__init__(tag="for", has_content=True)

    def Generate(self, log, tag_node, context):
        params = tag_node.Parameters()

        matches = _RE_FIRST_WORD.match(params)
        var, params = matches.group(1), matches.group(2)
        assert var != ""

        matches = _RE_FIRST_WORD.match(params)
        word, params = matches.group(1), matches.group(2)
        assert word == "in"
        assert params != ""

        result = eval("[%s for %s in %s]" % (var, var, params), dict(context))
        s = ""
        content = tag_node.Content()
        for value in result:
            d = dict(context)  # clone context before udpating it
            d[var] = value
            u = content.Generate(log, d)
            s += u

        return s


#------------------------
class TagIf(Tag):
    """
    Tag that represents a conditional if. It has a content.
    There's no "else" or "elif" yet.
    Template syntax:
      [[if python_expression]] content [[end]]
    """
    def __init__(self):
        super(TagIf, self).__init__(tag="if", has_content=True)

    def Generate(self, log, tag_node, context):
        result = eval(tag_node.Parameters(), dict(context))
        if not not result:
            return tag_node.Content().Generate(log, context)
        return ""


_TAG_INSERT_CACHE = {}


def _TagInsertCacheKey(template_file, context):
    base = os.path.basename(template_file)
    try:
        mtime = int(os.path.getmtime(template_file))
    except OSError:
        return None
    if base == "html_header.html":
        all_cats = context.get("all_categories")
        return (template_file, mtime,
                context.get("public_name"),
                context.get("curr_category"),
                context.get("rel_base_url"),
                context.get("header_img_url"),
                context.get("header_img_height"),
                context.get("cat_exclude"),
                tuple(all_cats) if all_cats is not None else None,
                repr(context.get("toc_categories")))
    elif base == "html_toc.html":
        all_entries = context.get("all_entries") or []
        return (template_file, mtime,
                context.get("curr_category"),
                tuple((e.permalink, getattr(e, "permalink_direct", None), e.title, e.date) for e in all_entries))
    elif base == "html_month_list.html":
        month_pages = context.get("month_pages") or []
        return (template_file, mtime,
                tuple((m.url, m.date) for m in month_pages))
    return None


#------------------------
class TagInsert(Tag):
    """
    Tag that represents a template insertion. The expression must
    evaluate to the path of the template to use.

    Template syntax:
      [[insert python_expression]]
    """
    def __init__(self):
        super(TagInsert, self).__init__(tag="insert", has_content=False)

    def Generate(self, log, tag_node, context):
        filename = eval(tag_node.Parameters(), dict(context))

        if not not filename:
            template_file = None

            from rig.template.template import CONTEXT_FILENAME, CONTEXT_DIRS

            # if there's a list of template directories to use in the context
            # look for the template in there first
            for dir in context.get(CONTEXT_DIRS, []):
                full = os.path.join(dir, filename)
                if os.path.exists(full) and os.path.isfile(full):
                    template_file = full
                    break

            if not template_file:
                # if there's a template_filename setting in the context
                # (set by Template.Generate()) and we can match a relative
                # file, try to do so.
                if CONTEXT_FILENAME in context:
                    full = os.path.join(os.path.dirname(context[CONTEXT_FILENAME]), filename)
                    if os.path.exists(full) and os.path.isfile(full):
                        template_file = full

            if not template_file:
                # was it an absolute path (or at least relative to PWD?
                if os.path.exists(filename) and os.path.isfile(filename):
                    template_file = filename

            if not template_file:
                raise IOError("Template '%s' not found for [[insert]] tag" % filename)

            cache_key = _TagInsertCacheKey(template_file, context)
            if cache_key is not None:
                cached = _TAG_INSERT_CACHE.get(cache_key)
                if cached is not None:
                    return cached

            from rig.template.template import Template
            template = Template.FromFile(log, template_file)
            result = template.Generate(context)

            # munge links for public blog
            result = re.sub('../../">All', '/perso/blog/">All', result)

            if isinstance(result, str):
                try:
                    result_u = result.decode("utf-8")
                except UnicodeDecodeError:
                    result_u = result.decode("iso-8859-1")
            else:
                result_u = result
            result_utf8 = _UnescapeNonAsciiEntities(result_u).encode("utf-8")

            hash = hashlib.md5(result_utf8).hexdigest()
            insert_fn = "include/%s" % hash
            if not os.path.exists(insert_fn):
                f = open(insert_fn, "w")
                f.write(result_utf8)
                f.close()
            ssi = "<!--#include virtual='/rigmedia/%s'-->\n" % insert_fn
            if cache_key is not None:
                _TAG_INSERT_CACHE[cache_key] = ssi
            return ssi
        return ""


#------------------------
class TagEval(Tag):
    """
    Tag that represents a template evulation. The expression must
    evaluate to a string that is the new template to inject and generate
    in-place in the container template.

    This is similar to [[insert]] except here we directly have the text
    of the template rather than the filename of the template.

    Template syntax:
      [[eval python_expression]]
    """
    def __init__(self):
        super(TagEval, self).__init__(tag="eval", has_content=False)

    def Generate(self, log, tag_node, context):
        source = eval(tag_node.Parameters(), dict(context))

        if not not source:
            from rig.template.template import Template
            template = Template(log, source=source)
            result = template.Generate(context)
            return result
        return ""


#------------------------
ALL_TAGS = [TagComment, TagFor, TagIf, TagRaw, TagHtml, TagXml, TagUrl, TagInsert, TagEval]

#------------------------
# Local Variables:
# mode: python
# tab-width: 4
# py-continuation-offset: 4
# py-indent-offset: 4
# sentence-end-double-space: nil
# fill-column: 79
# End:
