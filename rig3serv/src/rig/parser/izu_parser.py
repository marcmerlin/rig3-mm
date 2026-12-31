#!/usr/bin/python
# -*- coding: iso-8859-1 -*-
#-----------------------------------------------------------------------------|
"""
Rig3 module: Parses Izumi files to HTML

===> IMPORTANT: This file MUST be opened using iso-8859-1 encoding, not UTF-8. <===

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

import codecs
import fnmatch
import hashlib
import os
import Queue
import re
import subprocess
import sys
import threading
import unicodedata
import urllib
from datetime import datetime
from StringIO import StringIO

from rig.parser.utf8_accents import UTF8_ACCENTS_TO_HTML
from rig.parser.dir_parser import RelPath, RelFile

_DATE_YMD = re.compile(r"^(?P<year>\d{4})[:/-]?(?P<month>\d{2})[:/-]?(?P<day>\d{2})"
                       r"(?:[ ,:/-]?(?P<hour>\d{2})[:/.-]?(?P<min>\d{2})(?:[:/.-]?(?P<sec>\d{2}))?)?")

_WS_LINE = re.compile(r"^[ \t\r\n\f]*$")

_IZU_CAT_SEP = re.compile("[, \t\f]")

_ACCENTS_TO_HTML = {
    "á": "&aacute;",
    "à": "&agrave;",
    "â": "&acirc;",
    "ä": "&auml;",
    "ã": "&atilde;",

    "ç": "&ccedil;",

    "é": "&eacute;",
    "è": "&egrave;",
    "ê": "&ecirc;",
    "ë": "&euml;",

    "í": "&iacute;",
    "ì": "&igrave;",
    "î": "&icirc;",
    "ï": "&iuml;",

    "ñ": "&mtilde;",

    "ó": "&oacute;",
    "ò": "&ograve;",
    "ô": "&ocirc;",
    "ö": "&ouml;",
    "õ": "&otilde;",

    "ú": "&uacute;",
    "ù": "&ugrave;",
    "û": "&ucirc;",
    "ü": "&uuml;",

    "°": "&deg;",
}

_RE_HTML_TAGS = re.compile(r"<[^>]+>")
_RE_HTML_ENT = re.compile(r"&(?:#\d+|#x[0-9a-fA-F]+|[A-Za-z]+);")


def StripAccentsToAscii(name):
    """
    Strips diacritics from UTF-8/ISO-8859-1/unicode text via NFKD normalization
    and returns a plain ASCII string (shared by permalinks and heading anchors).
    """
    if isinstance(name, str):
        try:
            name = name.decode("utf-8")
        except UnicodeDecodeError:
            name = name.decode("iso-8859-1")
    return unicodedata.normalize("NFKD", name).encode("ascii", "ignore")


def _SlugifyHeading(title):
    """
    Converts a heading title into a URL-safe anchor slug matching
    SiteDefault._SimpleFileName (accent transliteration, spaces/slashes -> -,
    non-alphanums -> _).
    """
    name = _RE_HTML_TAGS.sub("", title)
    name = _RE_HTML_ENT.sub("", name)
    name = StripAccentsToAscii(name)
    name = re.sub(r"[ /\\-]+", "-", name)
    name = re.sub(r"[^a-zA-Z0-9-]+", "_", name)
    name = name.strip("_-")
    return name or "section"


#------------------------
class _State(object):
    def __init__(self, _file, filename, rel_file):
        self._file = _file
        self._filename = filename
        self._rel_file= rel_file
        self._tags = {}
        self._sections = {}
        self._section_needs_paragraph = {}
        self._curr_section = None
        self._curr_formatter = None
        self._headings = {}
        self._heading_slugs = {}

    def Filename(self):
        return self._filename

    def RelFile(self):
        return self._rel_file

    def Tags(self):
        return self._tags

    def CurrSection(self):
        return self._curr_section

    def SetCurrSection(self, curr_section, curr_formatter):
        self._curr_section = curr_section
        self._curr_formatter = curr_formatter

    def SectionNeedsParagraph(self, curr_section):
        return self._section_needs_paragraph.get(curr_section, False)

    def SetSectionNeedsParagraph(self, curr_section, needs_paragraph):
        self._section_needs_paragraph[curr_section] = needs_paragraph

    def CurrFormatter(self):
        return self._curr_formatter

    def Section(self, section):
        return self._sections.get(section, None)

    def InitSection(self, section, default):
        self._sections[section] = self._sections.get(section, default)

    def Append(self, section, content):
        try:
            # lists support append()
            self._sections[section].append(content)
        except AttributeError:
            # strings support +=
            self._sections[section] += content

    def EndsWith(self, section, word):
        return self._sections[section].endswith(word)

    def EndOfFile(self):
        return self._file is None

    def ReadLine(self):
        """
        Reads a line from the input stream. Strips the end-of-line terminator
        if present.

        If the end of the file has been reached, returns None.
        """
        line = None
        if self._file:
            try:
                line = self._file.readline()
                if isinstance(line, unicode):
                    # Internally we only process ISO-8859-1 and replace
                    # unknown entities by their XML hexa encoding
                    line = line.encode("iso-8859-1", "xmlcharrefreplace")
            except UnicodeDecodeError, e:
                raise Exception("Failed to read line from %s" % self._filename,
                                "UnicodeDecodeError: " + str(e))
            if not line:
                self._file = None
                line = None
            else:
                line = line.strip("\r\n")
        return line

    def AddHeading(self, section, level, title):
        base_slug = _SlugifyHeading(title)
        used = self._heading_slugs.setdefault(section, {})
        count = used.get(base_slug, 0) + 1
        used[base_slug] = count
        slug = base_slug if count == 1 else "%s_%d" % (base_slug, count)
        self._headings.setdefault(section, []).append((level, slug, title))
        return slug

    def _BuildHeadingToc(self, headings):
        min_level = min(h[0] for h in headings)
        out = ['<ul class="izu-toc">']
        curr_depth = 0
        for level, slug, title in headings:
            depth = level - min_level
            while curr_depth < depth:
                out.append("<ul>")
                curr_depth += 1
            while curr_depth > depth:
                out.append("</ul>")
                curr_depth -= 1
            out.append('<li><a href="#%s">%s</a></li>' % (slug, title))
        while curr_depth > 0:
            out.append("</ul>")
            curr_depth -= 1
        out.append("</ul>")
        return "\n".join(out) + "\n"

    def Close(self):
        """
        Ends usage of the State and returns a tuple that will be returned by
        RenderFiletoHtml.

        Returns tuple(dict: tags, dict: sections)
        """
        # Insert auto-generated heading TOC before the first [h1]-[h5] heading in each section
        for k, v in self._sections.iteritems():
            if v and isinstance(v, (str, unicode)):
                headings = self._headings.get(k)
                if headings:
                    toc = self._BuildHeadingToc(headings)
                    first_level, first_slug, _ = headings[0]
                    marker = '<a name="%s"></a><a href="#%s"><h%d>' % (first_slug, first_slug, first_level)
                    idx = v.find(marker)
                    if idx != -1:
                        v = v[:idx] + toc + v[idx:]
                    else:
                        v = toc + v
                self._sections[k] = '<span class="izu">%s</span>' % v
        return self._tags, self._sections


#------------------------
class _ListStream(object):
    """Minimal readline()-compatible wrapper over a pre-read list of lines."""
    def __init__(self, lines):
        self._lines = lines
        self._idx = 0

    def readline(self):
        if self._idx < len(self._lines):
            line = self._lines[self._idx]
            self._idx += 1
            return line
        return ""

    def close(self):
        pass


#------------------------
class IzuParser(object):
    """
    Izumi parser.
    This class is stateless.
    """
    def __init__(self, log, rig_base, img_gen_script):
        self._log = log
        self._img_gen_script = img_gen_script
        self._rig_base = rig_base

        # custom section handlers. Unlisted sections use the "default" formatter
        self._escape_block = { "--"    : self._EscapeComment,
                               "html:" : self._EscapeRawHtml }
        self._formatters =   { "images": self._ImagesSection,
                               "html"  : self._HtmlSection }
        self._tag_handlers = { "cat"   : self._CatHandler,
                               "date"  : self._DateHandler }

    def RenderFileToHtml(self, filestream, encoding=None):
        """
        Parses the file 'filename' and returns an HTML snippet for it.
        Renders a <div> section, not a full single HTML file.

        Encoding must be the desired text file encoding, e.g. "utf-8"
        or "iso-8859-1", as supported by the codecs.open() method.

        If source is a string or a RelPath/RelFile, it is considered a path to
        be opened as read-only text.

        Otherwise, it must be a file-like object. Use StringIO if you need to parse
        a string buffer.

        Returns a tuple:
        - dict of izumi header tags (can be an empty list, but not None)
            - most are just srtings. The "cat" (categories) tag is a list of strings.
        - dict of sections.
            - most are HTML content.
            - the "images" section must be a list of RIG urls.
        """
        return self.__RenderContent(filestream, encoding)

    def RenderStringToHtml(self, source, encoding=None, rel_file=None):
        """
        Renders an Izu string to HTML.
        This is an utility wrapper that actually calls RenderFileToHtml.

        Rel_file is the originating file, if any, where the string was
        extracted from. The file itself is not used, only its parent
        directory is used for rigimg/riglink image glob patterns and such.

        Encoding must be the desired text file encoding, e.g. "utf-8"
        or "iso-8859-1", as supported by the codecs.open() method.
        """
        f = StringIO(source)
        return self.__RenderContent(f, encoding, rel_file)

    def _DecodeBytes(self, raw, encoding, filename):
        enc = encoding or "iso-8859-1"
        try:
            return raw.decode(enc)
        except UnicodeDecodeError:
            self._log.Debug("File %s is not valid %s; falling back to iso-8859-1", filename, enc)
            return raw.decode("iso-8859-1")

    def _ReadFileLines(self, filename, encoding):
        f = open(filename, "rU")
        try:
            raw = f.read()
        finally:
            f.close()
        return self._DecodeBytes(raw, encoding, filename).splitlines(True)

    def __RenderContent(self, filestream, encoding=None, rel_file=None):
        result = None
        try:
            if isinstance(filestream, (str, unicode)):
                filename = filestream
                rel_file = RelFile(os.path.dirname(filestream), os.path.basename(filestream))
                lines = self._ReadFileLines(filename, encoding)
                if self._img_gen_script and os.getenv("DISABLE_RIG3_CACHE") is None:
                    self._PrewarmImgGenCache(lines, filename, rel_file)
                stream = _ListStream(lines)
            elif isinstance(filestream, RelPath):
                filename = filestream.abs_path
                rel_file = filestream
                lines = self._ReadFileLines(filename, encoding)
                if self._img_gen_script and os.getenv("DISABLE_RIG3_CACHE") is None:
                    self._PrewarmImgGenCache(lines, filename, rel_file)
                stream = _ListStream(lines)
            else:
                stream = filestream
                filename = "<internal stream>"

            state = _State(stream, filename, rel_file)
            self._ParseStream(state)
            result = state.Close()
        except IOError:
            self._log.Exception("Read-error for %s" % filestream)
        return result

    def ParseFirstLine(self, source):
        """
        Parses the *first* line of a *string* -- the string is actual content,
        not a filename. It returns any Izu tags found on the line.

        This is mostly an utility method to parse izu tags embedded in the
        first line of an HTML file.
        """
        a = source.find("\n")
        if a != -1:
            source = source[:a]
        a = source.find("\r")
        if a != -1:
            source = source[:a]
        tags, sections = self.RenderStringToHtml(source) #@UnusedVariable
        return tags

    def ParseFileFirstLine(self, filename, encoding):
        """
        Parses the *first* 2 lines of a *file*, using the given optional encoding.

        Note: actually we use 2 lines, as it's entirely possible that the
        file needs the first line to be different, typically an XHTML file
        might need to have an <xml> declaration on the first line.

        This is a wrapper to open the file, extract the first line and
        return the result of ParseFirstLine on it.
        """
        f = None
        try:
            if isinstance(filename, RelPath):
                filename = filename.abs_path
            f = open(filename, "rU")
            raw = f.readline() + f.readline()
            line = self._DecodeBytes(raw, encoding, filename)
            if isinstance(line, unicode):
                # Internally we only process ISO-8859-1 and replace
                # unknown entities by their XML hexa encoding
                line = line.encode("iso-8859-1", "xmlcharrefreplace")
            # strip \r\n from it
            line = re.sub("[\r\n]", "", line)
            return self.ParseFirstLine(line)
        finally:
            if f:
                f.close()

    def _ParseStream(self, state):
        is_block = None
        state.SetCurrSection("en",
                             self._formatters.get("en", self._DefaultSection))

        while not state.EndOfFile():
            line = state.ReadLine()
            if line is None:
                break
            # A backslash at the end of a line means the line must be merged
            # with the next one. This is useful to split tags on several lines.
            while line.endswith("\\"):
                line = line[:-1]
                temp = state.ReadLine()
                if not temp is None:
                    line += temp

            is_block, line = self._ParseEscapeBlock(is_block, state, line)
            if not is_block:
                self._ParseLine(state, line)
        # end of file reached

    def _ParseEscapeBlock(self, is_block, state, line):
        """
        Parses one line of the input stream and detect blocks based on 3
        rules:
        - blocks completely held in the same line.
        - opened blocks ending on this line.
        - new blocks opened on this line.

        Input/Output:
        - is_block (string): Non-empty if there's currently a block opened,
          in which case the string is the key value for the _escape_block
          map. The map points to the method to be called to handle the line
          inside the escaped block.
        """
        # First take care of the case of a block that opens and closes on the same line
        while line:
            m = self._RE_PEB_BLOCK_SAME_LINE.match(line)
            if not m:
                break
            start = m.group("start")
            line  = m.group("end")
            name  = m.group("name")
            body  = m.group("body")
            if start:
                self._ParseLine(state, start)
            if body:
                self._escape_block[name](state, body)

        # Now handle the case of a block that gets closed and another one opened
        # on the line...
        if is_block:
            m = self._RE_PEB_BLOCK_CLOSE.match(line)
            if m:
                # A block is being closed.
                body  = m.group("body")
                if body:
                    self._escape_block[is_block](state, body)
                is_block = None
                line = m.group("line") or ""
            else:
                # We're still in a block and it's not being closed, process line.
                self._escape_block[is_block](state, line)

        if not is_block:
            m = self._RE_PEB_BLOCK_OPEN.match(line)
            if m:
                # A block has been opened, just use the start of the line
                start  = m.group("start")
                name  = m.group("name")
                body  = m.group("body")

                is_block = name
                line = ""

                if start:
                    self._ParseLine(state, start)
                if body:
                    self._escape_block[name](state, body)

        return is_block, line

    _RE_PEB_BLOCK_SAME_LINE = re.compile(r"(?P<start>(?:^|.*?[^\[]))\[!(?P<name>--|html:)(?P<body>.*?)--\](?P<end>.*)$")
    _RE_PEB_BLOCK_CLOSE     = re.compile(r"(?P<body>.*?)--\](?P<line>.*)$")
    _RE_PEB_BLOCK_OPEN      = re.compile(r"(?P<start>.*?(?:^|[^\[]))\[!(?P<name>--|html:)(?P<body>.*)$")

    def _EscapeComment(self, state, line):
        """
        Process an escaped line in an [!-- ... --] comment block.
        We simply drop the line.
        """
        pass

    def _EscapeRawHtml(self, state, line):
        """
        Process an escaped line in an [!html: ... --] block.

        We simply append the line as-is, non-escaped, to the current section
        without using the current section formatter.

        The line splitter (in _ParseStream) removed the line separator so
        we need to re-inject one. This is necessary for some HTML tags such
        as <pre> which are line-sensitive.
        """
        curr_section = state.CurrSection()
        state.InitSection(curr_section, "")
        state.Append(curr_section, line + "\n")


    # --- structural parsers

    def _ParseLine(self, state, line):
        """
        Parses a line, or part of a line:
        - first process all tags and strips them out
        - then splits into sections, formatting whatever is before the current section
        - finally formats whatever is left
        """
        while line is not None:
            line = self._ParseIzuTags(state, line)
            loop, line = self._ParseIzuSection(state, line)
            if loop:
                continue
            # Process according to current formatter
            state.CurrFormatter()(state, line)
            return

    def _ParseIzuTags(self, state, line):
        """
        Handles [izu:tag:value]
        """
        while line:
            m = self._RE_PARSE_IZU_TAG.match(line)
            if m:
                start = m.group("start") or ""
                end   = m.group("end") or ""
                line = start + end

                tag  = m.group("tag")
                value  = m.group("value")

                if tag == "image":
                    # izu:image is handled here for legacy reasons.
                    # In Izumi, this is an HTML tag formatter, not a meta
                    # processing tag. So we'll just rewrite it as izu_image
                    # and let _DefaultSection handle it.
                    line = start + "[izu_%s:%s]" % (tag, value) + end

                elif tag:
                    self._tag_handlers.get(tag, self._DefaultTagHandler)(state, tag, value)
                else:
                    # log an error and ignore
                    self._log.Error("Invalid tag %s:%s in %s", tag, value, state.Filename())
            else:
                break
        return line

    _RE_PARSE_IZU_TAG = re.compile(r"(?P<start>(?:^|.*[^\[]))\[izu:(?P<tag>[^:\]]+):(?P<value>[^\]]*)\](?P<end>.*)$")

    def _ParseIzuSection(self, state, line):
        """
        Handles [s:section_name], allowing multiple per line.
        """
        # section. Supports multile [s:section_name] per line.
        m = self._RE_PARSE_IZU_SECTION.match(line)
        if m:
            start = m.group("start")
            line  = m.group("end")
            name  = m.group("name")

            if start:
                state.CurrFormatter()(state, start)

            if name:
                state.SetCurrSection(name,
                                     self._formatters.get(name, self._DefaultSection))
                return True, line  # loop on line
            else:
                # log an error and ignore
                self._log.Error("Invalid section name in %s", state.Filename())
        return False, line  # don't loop

    _RE_PARSE_IZU_SECTION = re.compile(r"(?P<start>(?:^|.*[^\[]))\[s:(?P<name>[^\]:]+)\](?P<end>.*)$")


    # --- section formatters
        # finally append the line to the section

    def _DefaultSection(self, state, line):
        """
        Default formatter for Izu section.
        """
        curr_section = state.CurrSection()
        state.InitSection(curr_section, "")

        # --- formatting tags
        line = self._FormatBoldItalicHtmlEmpty(line)
        line = self._FormatSimpleTags(state, line)
        line = self._FormatHtmlTags(state, line)
        line = self._FormatTableTags(state, line)
        line = self._FormatIzuImage(state, line)
        line = self._FormatYoutube(state, line)
        line = self._FormatCenter(state, line)
        line = self._FormatLinks(state, line)
        line = self._FormatLists(state, line)
	line = self._FormatHtml(line)
        line = self._FormatHeadings(state, line)

        # --- cleanup
        line = self._RemoveEscapes(line)
        line = self._FormatSmileys(line)
        line = self._ConvertAccents(line)

        # --- append to buffer
        # empty lines or line solely made of whitespace are to be treated as
        # paragraphs (<p>) and merged togethers *iif* we'll have content later
        # that is inline and we *already* had content.
        if _WS_LINE.match(line):
            state.SetSectionNeedsParagraph(curr_section, state.Section(curr_section))
            return

        # don't append <br> to <br> or <p> to <p>
        has_br = False
        if state.EndsWith(curr_section, "<br>") or state.EndsWith(curr_section, "<br/>"):
            has_br = True
            while line.startswith("<br>") or line.startswith("<br/>"):
                line = line[4:]
        has_p = False
        if state.EndsWith(curr_section, "<p>") or state.EndsWith(curr_section, "<p/>"):
            has_p = True
            while line.startswith("<p>") or line.startswith("<p/>"):
                line = line[3:]
        if not line:
            return

        if (state.SectionNeedsParagraph(curr_section) and
                not has_br and not has_p and
                not line.startswith("<p>") and
                not line.startswith("<p/>") and
                not line.startswith("<table") and
                not line.startswith("<ul>") and
                not line.startswith("<pre") and
                not line.startswith("<blockquote")):
            state.SetSectionNeedsParagraph(curr_section, False)
            state.Append(curr_section, "\n<p/>")

        if (not line.startswith("</") and
                not line.startswith("\n") and
                not state.Section(curr_section).endswith("\n")):
            state.Append(curr_section, "\n")

        # finally append the line to the section
        state.Append(curr_section, line)

    def _RemoveEscapes(self, line):
        """
        Remove escapes at the very end: double-[ which were used
        to escape normal [ tags and same for double-underscore, double-quotes
        """
        line = self._RE_RMV_ESC_DOUBLE_CHAR.sub(r"\2", line)

        # The double-underscore case must not be escaped from within URLs where
        # it is valid. We define an URL context is as being a non-special chars
        # string that contains :// somewhere before the underline, unfortunately
        # we can't use a non-capturing look-behind expression (?<!...) with a
        # variable width, so instead we'll use a capturing group and filter
        # using a lambda.
        line = self._RE_RMV_ESC_DOUBLE_UNDER.sub(
                     lambda m: not m.group(1) and m.group(3) or m.group(0), line)

        return line

    _RE_RMV_ESC_DOUBLE_CHAR = re.compile(r"(['=\[])(\1+)")
    _RE_RMV_ESC_DOUBLE_UNDER = re.compile(r"(://(?:[^ \"\[\]_]|_[^_])*)?(_)(\2+)")

    _SMILEY_MAP = {
        ":)":  "&#128578;",  # U+1F642 Slightly Smiling Face
        ":-)": "&#128522;",  # U+1F60A Smiling Face with Smiling Eyes
        ";)":  "&#128521;",  # U+1F609 Winking Face
        ";-)": "&#128540;",  # U+1F61C Winking Face with Tongue
    }
    _RE_SMILEY_SKIP = re.compile(
        r"(?is)(<(?:code|pre|script|style)\b[^>]*>.*?</(?:code|pre|script|style)>|<[^>]+>)"
    )
    _RE_SMILEY = re.compile(r"(?<![\w:;/])(:-?\)|;-?\))(?!\w)")

    def _FormatSmileys(self, line):
        """
        Replaces :) :-) ;) ;-) with 4 distinct Unicode smileys (as numeric HTML
        entities, which _WriteFile() writes out as native UTF-8 characters),
        skipping HTML tags, code/pre/script/style blocks, and entities like &gt;).
        """
        if ":)" not in line and ";)" not in line and ":-)" not in line and ";-)" not in line:
            return line
        parts = self._RE_SMILEY_SKIP.split(line)
        for i in xrange(0, len(parts), 2):
            if parts[i]:
                parts[i] = self._RE_SMILEY.sub(
                    lambda m: self._SMILEY_MAP[m.group(1)], parts[i]
                )
        return "".join(parts)

    def _ConvertAccents(self, line):
        """
        Keep native accented characters instead of converting them to HTML
        entities (&eacute;, etc.); _WriteFile() outputs native UTF-8 HTML.
        """
        return line
        is_unicode = isinstance(line, unicode)
        for k, v in _ACCENTS_TO_HTML.iteritems():
            if is_unicode:
                # If line is of type unicode, k cannot be str, it must
                # be converted to unicode using the encoding of _ACCENTS_TO_HTML
                # otherwise the "k in line" will fail with a type error.
                k = unicode(k, "iso-8859-1")
            if k in line:
                line = line.replace(k, v)

        try:
            if is_unicode:
                us = line
            else:
                us = unicode(line, "utf-8")

            for k, v in UTF8_ACCENTS_TO_HTML.iteritems():
                if k in us:
                    us = us.replace(k, v)
            line = us
        except Exception:
            pass

        return line

    def _FormatHtml(self, line):
        """
	Allow inserting html tags as [html:tag] (< and > are added, so you'd
	want [html:/p] for </p>
        """

	line = re.sub(r'\[html:(.+?)\]', r"<\1>", line)
        return line

    _RE_TAG_HEADING = re.compile(r"(?<!\[)\[h([1-5])\](.*?)\[/h\1\]")

    def _FormatHeadings(self, state, line):
        """
        Formats [h1]...[/h1] through [h5]...[/h5] into anchored clickable headings
        and records them in state for automatic nested TOC insertion.
        """
        if "[h" not in line:
            return line
        curr_section = state.CurrSection()
        def _repl(m):
            level = int(m.group(1))
            title = m.group(2)
            slug = state.AddHeading(curr_section, level, title)
            return '<a name="%s"></a><a href="#%s"><h%d>%s</h%d></a>' % (slug, slug, level, title, level)
        return self._RE_TAG_HEADING.sub(_repl, line)

    def _FormatBoldItalicHtmlEmpty(self, line):
        """
        Strips html, formats bold, italics, code, empty paragraphs.
        Returns the formatted line.
        """
        # disable HTML as early as possible: only & < >
        # Preserve numeric XML/HTML entities (e.g. &#8212;, &#128512;) produced by xmlcharrefreplace
        line = re.sub(r"&(?!#(?:\d+|x[0-9a-fA-F]+);)", "&amp;", line)
        line = line.replace(">", "&gt;")
        line = line.replace("<", "&lt;")

        # Bold: __word__
        line = self._RE_TAG_BOLD.sub(r"<b>\1</b>", line)

        # Italics: ''word''
        line = self._RE_TAG_ITALIC.sub(r"<i>\1</i>", line)

        # Code: ==word==
        line = self._RE_TAG_CODE.sub(r"<code>\1</code>", line)

        return line

    _RE_TAG_BOLD   = re.compile(r"(?<!_)__([^_].*?)__(?!_)")
    _RE_TAG_ITALIC = re.compile(r"(?<!')''([^'].*?)''(?!')")
    _RE_TAG_CODE   = re.compile(r"(?<!=)==([^=].*?)==(?!=)")

    def _FormatSimpleTags(self, state, line):
        """
        Formats simple tags. Currently only [br] and [p].
        An alternative line break is to use / as the last character of the line.
        Returns the formatted line.
        """
        # [br] generates an HTML <br> in-place
        # A single forward-slash at the end of a line generates a <br> too
        line = self._RE_TAG_BR.sub("<br/>", line)

        # [p] generates an HTML <p/> in-place
        line = self._RE_TAG_P.sub(r"<p/>", line)

        return line

    _RE_TAG_BR = re.compile(r"(?<!\[)\[br\]|(?<!/)/$")
    _RE_TAG_P  = re.compile(r"(?<!\[)\[p\]")

    def _FormatHtmlTags(self, state, line):
        """
        Formats simple escaped HTML tags, either of the form
        [html:foo] or [html:/foo] where the expression must be
        solely an a-z name.

        This replaces all the occurrences of any [html:foo] in the line.
        """
        m = True
        while m:
            m = self._RE_TAG_HTML.match(line)
            if m:
                before = m.group("before") or ""
                tag    = m.group("tag") or ""
                after  = m.group("after")  or ""
                line = "%s<%s>%s" % (before, tag, after)

        return line

    _RE_TAG_HTML = re.compile(r"(?P<before>.*?)(?<!\[)\[html:(?P<tag>/?[a-z]+)\](?P<after>.*)")

    def _FormatCenter(self, state, line):
        """
        Formats a [c] that centers the whole line, that is it wraps the
        text between [c] and the end of the line in a <center></center> tag.

        Since [c] formats all the _remainder_ of the line as a center block,
        only the first occurrence of [c] is used and any following one is removed.
        """
        m = self._RE_TAG_C_LINE.match(line)
        if m:
            # Replace the first occurrence of [c], centering the rest of the line
            before = m.group("before") or ""
            after  = m.group("after")  or ""

            # Any occurrence found after the first one is removed
            after = self._RE_TAG_C_ONLY.sub(r"", after)

            line = "%s<center>%s</center>" % (before, after)

        return line

    _RE_TAG_C_LINE = re.compile(r"(?P<before>.*?)(?<!\[)\[c\](?P<after>.*)")
    _RE_TAG_C_ONLY = re.compile(r"(?<!\[)\[c\]")

    def _FormatYoutube(self, state, line):
        """
        Formats any [youtube:ID:t=time:SXxSY] tag.
        The "t=time" and ":SXxSY" parts are optional.
        """
        m = True
        while m:
            m = self._RE_TAG_YOUTUBE.match(line)
            if m:
                before = m.group("before") or ""
                id     = m.group("id") or ""
                sx     = m.group("sx") or "youtube_sx"
                sy     = m.group("sy") or "youtube_sy"
                t      = m.group("t")  or ""
                after  = m.group("after")  or ""

                url_extra = t and ("?start=%s&cc_lang_pref=en&cc_load_policy=1" % t) or "?cc_lang_pref=en&cc_load_policy=1"
                cmd = '[[[raw youtube_html %% { "id": "%s", "sx": %s, "sy": %s, "url_extra": "%s" } ]]' \
                        % (id, sx, sy, url_extra)

                line = "%s%s%s" % (before, cmd, after)

        return line

    _RE_TAG_YOUTUBE = re.compile(r"(?P<before>.*?)(?<!\[)\[youtube:(?P<id>[^:\"\'\<\>\]]+)(?::t=(?P<t>[0-9]+))?(?::(?P<sx>[0-9]+)x(?P<sy>[0-9]+))?\](?P<after>.*)")

    def _FormatTableTags(self, state, line):
        """
        Formats table tags:
            [table:begin:100%:50px]
                where first 100% or 100px is the table width and second one is column width
                and are both optional.
            [col:50%]
            [row:50%]
                where 50% or 50px is the column width, optional.
            [table:end]
        """

        for regexp, replace in [ ( self._RE_TAG_TABLE_BEGIN,
                                   "<table border=\"0\" %s><tr valign=\"top\"><td %s>" ),
                                 ( self._RE_TAG_TABLE_COL,
                                   "</td><td %s>" ),
                                 ( self._RE_TAG_TABLE_ROW,
                                   "</td></tr><tr valign=\"top\"><td %s>" ),
                                 ( self._RE_TAG_TABLE_END,
                                   "</td></tr></table>" )
                                 ]:
            m = True
            while m:
                m = regexp.match(line)
                if m:
                    before = m.group("before") or ""
                    after  = m.group("after")  or ""

                    try:
                        # first width (table with for begin, column width for row/col)
                        w1 = m.group("w1") or ""
                        if w1:
                            w1 = " width=\"" + w1 + "\""

                        # second width (column width for begin, none for the others)
                        try:
                            w2 = m.group("w2") or ""
                            if w2:
                                w2 = " width=\"" + w2 + "\""
                            replace = replace % ( w1, w2 )
                        except IndexError:
                            # no w2 argument
                            replace = replace % ( w1 )
                    except IndexError:
                        pass # no w1 argument

                    line = "%s%s%s" % (before, replace, after)



        return line

    _RE_TAG_TABLE_BEGIN = re.compile(r"(?P<before>.*?)(?<!\[)\[table:begin(?::(?P<w1>[0-9]+(?:%|px))(?::(?P<w2>[0-9]+(?:%|px)))?)?\](?P<after>.*)")
    _RE_TAG_TABLE_COL   = re.compile(r"(?P<before>.*?)(?<!\[)\[col(?::(?P<w1>[0-9]+(?:%|px)))?\](?P<after>.*)")
    _RE_TAG_TABLE_ROW   = re.compile(r"(?P<before>.*?)(?<!\[)\[row(?::(?P<w1>[0-9]+(?:%|px)))?\](?P<after>.*)")
    _RE_TAG_TABLE_END   = re.compile(r"(?P<before>.*?)(?<!\[)\[table:end\](?P<after>.*)")

    def _FormatIzuImage(self, state, line):
        """
        Formats izu_image with optional align tag, optional link and optional label
        Syntax is [izu_image:url_img(,align=blah)(|url_link)(:label)]
        If label is defined, it is used for <img title>.
        If url_link is defined, it is used to wrap the img using an <a href>.
        Url_link must start with http. The link cannot contain " : or < >
        """
        m = True
        while m:
            m = self._RE_TAG_IZU_IMG.match(line)
            if m:
                before = m.group("before") or ""
                after  = m.group("after")  or ""
                img    = m.group("img")    or ""
                tag    = m.group("tag")    or ""
                value  = m.group("value")  or ""
                link   = m.group("link")   or ""
                label  = m.group("label")  or ""

                if tag and value:
                    tag = "%s=%s" % (tag, value)
                else:
                    tag = ""
                if label:
                    tag = "%s title=\"%s\"" % (tag, label)

                img = "<img src=\"%s\" %s />" % (img, tag)

                if link:
                    link = "<a href=\"%s\">%s</a>" % (link, img)
                else:
                    link = img

                line = "%s%s%s" % (before, link, after)

        return line

    # Note: the [izu:image:..] tag is rewritten to [izu_image:..] by _ParseIzuTags
    _RE_TAG_IZU_IMG = re.compile(r"(?i)(?P<before>.*?)(?<!\[)\[izu_image:(?P<img>https?://[^\],\"<>]+\.(?:gif|jpe?g|png|svg))(?:,(?P<tag>[a-z]+)=(?P<value>[a-z]+))?(?:\|(?P<link>(?:https?://|ftp://|#)[^:\"<>\]]+))?(?::(?P<label>[^\]]+))?\](?P<after>.*)")

    def _FormatLinks(self, state, line):
        """
        Formats straight URLs and tags for URLs & images
        Returns the formatted line.
        """
        # -- format external links --

        # named image link: [title|http://blah/blah.gif,jpeg,jpg,png,svg], without [[
        line = self._RE_LINK_NAMED_IMG.sub(r'<img alt="\1" title="\1" src="\2">', line)

        # unnamed image link: [http://blah/blah.gif,jpeg,jpg,png,svg], without [[
        line = self._RE_LINK_UNNAMED_IMG.sub(r'<img src="\1">', line)

        # named link: [name|http://blah/blah], accept ftp:// and #name, without [[
        line = self._RE_LINK_NAMED_URL.sub(r'<a href="\2">\1</a>', line)

        # unnamed link: [http://blah/blah], accepts ftp:// and #name, without [[
        line = self._RE_LINK_UNNAMED_URL.sub(r'<a href="\1">\1</a>', line)

        # rig link: [name|riglink:image_glob]
        line = self._RE_RIGLINK.sub(
            lambda m: self._ReplRigLink(state, m.group(1), m.group(2)), line)

        # rig image: [name|rigimg:size:image_glob]
        line = self._ParseRigImage(state, line, accept_rest=True)

        # izumi post link: [name|/category#s:date:title] or [name|#s:date:title]
        line = self._RE_IZU_POST_LINK.sub(
            lambda m: self._ReplIzuPostLink(state, m.group(1), m.group(2), m.group(3), m.group(4)),
            line)

        # unformatted link: http://blah or ftp:// (link cannot contain quotes)
        # and must not be surrounded by quotes
        # and must not be surrounded by brackets
        # and must not be surrounded by < >        -- RM 20041120 fixed
        # and must not be prefixed by [] or |
        # (all these exceptions to prevent processing twice links in the form <a href="http...">http...</a>
        line = self._RE_LINK_UNFORMATTED.sub(r'\1<a href="\2">\2</a>\3', line)

        return line

    _RE_LINK_NAMED_IMG   = re.compile(r'(?<!\[)\[([^\|\[\]]+)\|((?:https?://|/)[^\] "<>]+\.(?:gif|jpe?g|png|svg))\]')
    _RE_LINK_UNNAMED_IMG = re.compile(r'(?<!\[)\[((?:https?://|/)[^\]" <>]+\.(?:gif|jpe?g|png|svg))\]')
    _RE_LINK_NAMED_URL   = re.compile(r'(?<!\[)\[([^\|\[\]]+)\|((?:https?://|ftp://|#|/)[^ "<>]+?)\]')
    _RE_LINK_UNNAMED_URL = re.compile(r'(?<!\[)\[((?:https?://|ftp://|#)[^ "<>]+?)\]')
    _RE_LINK_UNFORMATTED = re.compile(r'(^|[^\[]\]|[^"\[\]\|>])((?:https?://|ftp://)[^ "<>]+)($|[^"\]])')
    _RE_RIGLINK = re.compile(r'(?<!\[)\[([^\|\[\]]+)\|riglink:([^"<>]+?)\]')
    _RE_IZU_POST_LINK = re.compile(r'(?<!\[)\[([^\|\[\]]+)\|(/[^ #:\[\]\|]+)?#s:([0-9]{8})(?::([^\|\[\]]+))?\]')

    def _ReplIzuPostLink(self, state, label, category, date, title):
        """
        Generates an izumi blog post link, either within the same category or to
        another category.

        If category is available, we link to:
          <album_base_url>/cat/<category>/post_<date>_<title>.html
        If the category is not available, we need to figure the current one.
        """
        return ("<pre> *** "
                "curr_category=[[[[raw locals().get('curr_category', 'NOT-SET2')]] "
                "permalink_url=[[[[raw locals().get('permalink_url', 'NOT-SET')]] "
                "rel_permalink_url=[[[[raw locals().get('rel_permalink_url', 'NOT-SET')]] "
                "</pre>")

    def _ParseRigImage(self, state, line, accept_rest):
        """
        Parses the line for a [name|rigimg:size:image_glob] tag.

        If accept_rest is True, a sub-replacement is done so the tag can be anywhere
        in the line. If accept_rest is False, a pure match is done so the tag must
        start at the beginning of the line and anything after the tag is ignored.
        """
        if accept_rest:
            line = self._RE_RIGIMGLINK.sub(
                       lambda m: self._ReplRigImage(state, m.group(1), m.group(2), m.group(3), m.group(4), m.group(5)),
                       line)
        else:
            m = self._RE_RIGIMGLINK.match(line)
            if m:
                line = self._ReplRigImage(state, m.group(1), m.group(2), m.group(3), m.group(4), m.group(5))
        return line

    # groups:                     . first     1 title               2 islink.  3 size       4 img glob .    5 caption
    _RE_RIGIMGLINK = re.compile(r'(?<!\[)\[(?:([^\|\[\]]+)\|)?rigimg(link)?:(?:([^:\]]*?):)?([^"<>|]+?)(?:\|([^<>\]]+?))?\]')

    def _ReplRigLink(self, state, title, image_glob):
        """
        Returns the replacement string for a [name|riglink:...] tag.

        The image_glob parameter must be a leaf name (no paths) and will be
        located in the current Izu's file directory or subdirectories. if possible.
        """
        result = ""
        filename = state.Filename()
        rel_file = state.RelFile()
        if (rel_file or (filename and not filename.startswith("<"))) and image_glob:
            if rel_file:
                abs_dir = rel_file.dirname().abs_path
            else:
                abs_dir = os.path.dirname(filename)
            choice = self._GlobGlob(abs_dir, image_glob)
            if choice:
                subdir = os.path.dirname(choice)
                filename = os.path.basename(choice)
                album = "curr_album"
                if subdir:
                    if os.path.sep != "/":
                        subdir = subdir.replace(os.path.sep, "/")
                    album += ' + (curr_album and "/" or "") + "%s"' % urllib.quote(subdir, "/")
                result = '[[[if rig_base]]<a title="%(name)s" href="[[[raw rig_img_url %% { "rig_base": rig_base, "album": %(album)s, "img": "%(img)s" } ]]">%(name)s</a>[[[end]]'
                result %= { "name":  title,
                            "album": album,
                            "img":   urllib.quote(filename, "/") }
        return result

    def _ReplRigImage(self, state, title, is_link, size, image_glob, caption):
        """
        Returns the replacement string for a [name|rigimg:size:image_glob|caption]
        Title and size are optional and can be empty or None.

        If the glob pattern returns more than one name, only the first one is used.

        The image_glob parameter must be a leaf name (no paths) and will be
        located in the current Izu's file directory if possible.
        """
        result = ""
        filename = state.Filename()
        rel_file = state.RelFile()
        if (rel_file or (filename and not filename.startswith("<"))) and image_glob:
            if rel_file:
                abs_dir = rel_file.dirname().abs_path
            else:
                abs_dir = os.path.dirname(filename)
            choice = self._GlobGlob(abs_dir, image_glob)
            if choice:
                if rel_file:
                    rel_file = rel_file.dirname().join(choice)
                subdir = os.path.dirname(choice)
                filename = os.path.basename(choice)
                result = self._ExternalGenRigUrl(rel_file, abs_dir, choice, title, is_link, size, caption)
                if not result:
                    #result = self._InternalGenRigUrl(choice, title, is_link, size, caption)
		    result = self._InternalGenRigUrl(subdir, filename, title, is_link, size, caption)
            else:
                self._log.Error("Cannot find image %s" % image_glob)
                sys.exit(2)
        # Don't center if there is no picture:
        if result.find("<img ") != -1:
            return "<p align=center>\n" + result + "\n</p>"
        else:
            return result

    def _GetBlockpicturesMtime(self, script):
        if not hasattr(self, "_blockpictures_mtime"):
            bp_mtime = 0
            for bp in (os.path.join(os.path.dirname(script), "blockpictures"),
                       os.path.expanduser("~/.rig3/blockpictures")):
                try:
                    bp_mtime = max(bp_mtime, int(os.path.getmtime(bp)))
                except OSError:
                    pass
            self._blockpictures_mtime = bp_mtime
        return self._blockpictures_mtime

    def _BuildImgGenCacheLookup(self, rel_file, abs_dir, filename, title, is_link, size, caption):
        script = self._img_gen_script
        rig_base = self._rig_base
        env = { "ABS_DIR":     abs_dir,
                "REL_FILE":    rel_file and rel_file.rel_curr or "",
                "IMG_NAME":    filename,
                "IS_LINK":     is_link and "1"          or "0",
                "OPT_SIZE":    size    and str(size)    or "",
                "OPT_TITLE":   title   and str(title).replace('"', '&quot;')   or "",
                "OPT_CAPTION": caption and str(caption).replace('"', '&quot;') or "",
                "RIG_BASE":    rig_base                 or ""
              }

        # Sharded plain-file cache for img-gen output (no DB needed: btrfs already uses
        # a B-tree for directories and inlines small <=2KB files directly in metadata leaves).
        # Stored under /var/tmp/rig3-img-gen-cache so it rides along with /var/tmp/rig3*
        # laptop syncs without adding 50k files to production blogimg rsyncs.
        cache_file = None
        output = None
        if abs_dir != "@test@" and os.getenv("DISABLE_RIG3_CACHE") is None:
            cache_dir = os.getenv("RIG3_IMGGEN_CACHE_DIR", "/var/tmp/rig3-img-gen-cache")
            src_img = os.path.join(abs_dir, filename)
            try:
                src_mtime = int(os.path.getmtime(src_img))
            except OSError:
                src_mtime = None
            if src_mtime is not None:
                bp_mtime = self._GetBlockpicturesMtime(script)
                if bp_mtime > src_mtime:
                    src_mtime = bp_mtime

                key_str = "\0".join([env["REL_FILE"], env["IMG_NAME"], env["IS_LINK"],
                                      env["OPT_SIZE"], env["OPT_TITLE"], env["OPT_CAPTION"],
                                      env["RIG_BASE"]])
                h = hashlib.sha1(key_str).hexdigest()
                cache_file = os.path.join(cache_dir, h[0:2], h + ".rigimg")
                try:
                    if int(os.path.getmtime(cache_file)) >= src_mtime:
                        f = open(cache_file, "r")
                        try:
                            output = f.read()
                        finally:
                            f.close()
                except OSError:
                    output = None
        return env, cache_file, output

    def _WriteImgGenCache(self, cache_file, output):
        if not (cache_file and output):
            return
        try:
            cdir = os.path.dirname(cache_file)
            if not os.path.exists(cdir):
                try:
                    os.makedirs(cdir, 0777)
                except OSError:
                    pass
            tmp_file = "%s.%d.%d.tmp" % (cache_file, os.getpid(), threading.current_thread().ident)
            f = open(tmp_file, "w")
            try:
                f.write(output)
            finally:
                f.close()
            os.rename(tmp_file, cache_file)
        except OSError:
            pass

    def _RunImgGenSubprocess(self, script, env):
        p = self._SubprocessPopen( [ script,
                                     env["ABS_DIR"],
                                     env["REL_FILE"],
                                     env["IMG_NAME"],
                                     env["IS_LINK"],
                                     env["OPT_SIZE"],
                                     env["OPT_TITLE"],
                                     env["OPT_CAPTION"],
                                     env["RIG_BASE"],
                                   ],
                             executable=None,
                             stdin=None,
                             stdout=subprocess.PIPE,
                             stderr=None,
                             shell=False,
                             cwd=None,
                             env=env,
                             universal_newlines=True)
        output = p.communicate()[0]
        ret = -1
        if output:
            ret = p.wait()
        return ret, output

    def _PrewarmImgGenCache(self, lines, filename, rel_file):
        """
        Pre-warms /var/tmp/rig3-img-gen-cache in parallel across CPU cores for all
        uncached [rigimg] tags in a file before the single-threaded parse loop runs.
        """
        script = self._img_gen_script
        if not script or not filename or filename.startswith("<"):
            return
        try:
            jobs = int(os.getenv("RIG3_IMGGEN_JOBS", "8"))
        except ValueError:
            jobs = 8
        if jobs <= 1:
            return

        abs_dir = rel_file and rel_file.dirname().abs_path or os.path.dirname(filename)
        if abs_dir == "@test@":
            return

        # Pre-populate shared mtime on main thread before spawning workers
        self._GetBlockpicturesMtime(script)

        uncached = []
        seen = set()
        for raw_line in lines:
            if "rigimg" not in raw_line:
                continue
            line = raw_line.encode("iso-8859-1", "xmlcharrefreplace") if isinstance(raw_line, unicode) else raw_line
            line = line.strip("\r\n")
            for m in self._RE_RIGIMGLINK.finditer(line):
                title, is_link, size, image_glob, caption = m.group(1), m.group(2), m.group(3), m.group(4), m.group(5)
                if not image_glob:
                    continue
                choice = self._GlobGlob(abs_dir, image_glob)
                if not choice:
                    continue
                img_rel_file = rel_file and rel_file.dirname().join(choice) or None
                # Match _FormatBoldItalicHtmlEmpty &-escaping so keys match the main parse pass
                if title:
                    title = re.sub(r"&(?!#(?:\d+|x[0-9a-fA-F]+);)", "&amp;", title)
                if caption:
                    caption = re.sub(r"&(?!#(?:\d+|x[0-9a-fA-F]+);)", "&amp;", caption)
                env, cache_file, output = self._BuildImgGenCacheLookup(
                    img_rel_file, abs_dir, choice, title, is_link, size, caption)
                if cache_file and not output and cache_file not in seen:
                    seen.add(cache_file)
                    uncached.append((env, cache_file))

        if len(uncached) <= 1:
            return

        q = Queue.Queue()
        for item in uncached:
            q.put(item)

        def _worker():
            while True:
                try:
                    env, cache_file = q.get_nowait()
                except Queue.Empty:
                    return
                try:
                    ret, output = self._RunImgGenSubprocess(script, env)
                    if ret == 0 and output:
                        self._WriteImgGenCache(cache_file, output)
                finally:
                    q.task_done()

        threads = []
        for _ in xrange(min(jobs, len(uncached))):
            t = threading.Thread(target=_worker)
            t.daemon = True
            t.start()
            threads.append(t)
        for t in threads:
            t.join()

    def _ExternalGenRigUrl(self, rel_file, abs_dir, filename, title, is_link, size, caption):
        """
        Calls external script.
        Returns None if there is no external script.
        Returns False if script is dies with ret != 0, in which case we just die painfully
        anyway.
        Otherwise returns the replacement string to use for the image.
        """
        script = self._img_gen_script
        if not script:
            return None

        env, cache_file, output = self._BuildImgGenCacheLookup(
            rel_file, abs_dir, filename, title, is_link, size, caption)

        if not output:
            ret, output = self._RunImgGenSubprocess(script, env)
            if ret != 0:
                self._log.Error("Image Gen Script failed. Ret=%d, Args=%s", ret, repr(env))
                if abs_dir != "@test@":
                    # Don't do a sys.exit during unit-tests :-)
                    sys.exit(2)
                return None

            self._WriteImgGenCache(cache_file, output)

        # img-gen outputs UTF-8 bytes (e.g. UTF-8 filenames like Chateau_Perche.webm);
        # convert to rig3's internal iso-8859-1 (+ xmlcharrefreplace) so _WriteFile()
        # does not double-encode them into mojibake (Chateau_PerchA(c).webm).
        if isinstance(output, str):
            try:
                output = output.decode("utf-8").encode("iso-8859-1", "xmlcharrefreplace")
            except UnicodeDecodeError:
                pass

        result = output
        if output.find("<a href") == -1 and output.find("<img ") == -1:
            # result must be an URL. Wrap in <img> tag.
            result = '<img '
            if title:
                result += 'title="%(title)s" '
            result += 'src="%(output)s">'

        if caption and output.find("<tt>") == -1:
            result += "<br/><tt>%(caption)s</tt>"

        # Disabled: img-gen returns complete HTML containing %2F URL escapes which break Python's % operator.
#        result %= { "output": output,
#                    "title": title,
#                    "caption": caption }
        return result


    def _InternalGenRigUrl(self, subdir, filename, title, is_link, size, caption):
        """
        Returns the replacement string for a [name|rigimg:size:image_glob|caption]
        based on the rig_img_url and rig_thumb_url variables.
        """
        result = '[[[if rig_base]]'
        album = "curr_album"
        if subdir:
            if os.path.sep != "/":
                subdir = subdir.replace(os.path.sep, "/")
            album += ' + (curr_album and "/" or "") + "%s"' % urllib.quote(subdir, "/")
        if is_link:
            result += '<a '
            if title:
                result += 'title="%(name)s" '
            result += 'href="[[[raw rig_img_url %% { "rig_base": rig_base, "album": %(album)s, "img": "%(img)s" } ]]">'
        result += '<img '
        if title:
            result += 'title="%(name)s" '
        result += 'src="[[[raw rig_thumb_url %% { "rig_base": rig_base, "album": %(album)s, "img": "%(img)s", "size": %(size)s } ]]">'
        if is_link:
            result += '</a>'
        if caption:
            result += "<br/><tt>%(caption)s</tt>"
        result += '[[[end]]'
        result %= { "name":    title,
                    "album":   album,
                    "img":     urllib.quote(filename, "/"),
                    "size":    size and ('"%s"' % size) or "rig_img_size",
                    "caption": caption }
        return result

    def _FormatLists(self, state, line):
        """
        Formats straight URLs and tags for URLs & images
        Returns the formatted line.
        """
        # simple one-level list: "* blah"
        line = self._RE_LIST_1.sub(r"<li>\1</li>", line)
        return line

    _RE_LIST_1 = re.compile(r"^\* (.*)$")

    def _ImagesSection(self, state, line):
        """
        Specific formatter for images section.
        When present, the [s:images] section must contain a line-separated
        list of [name|rigimg:size:image_glob] tags. Everything else is
        ignored.
        """
        curr_section = state.CurrSection()
        state.InitSection(curr_section, [])
        if line:
            line = self._FormatBoldItalicHtmlEmpty(line)
            reference = line
            line = self._ParseRigImage(state, line.strip(), accept_rest=False)
            if line and line != reference:
                line = self._RemoveEscapes(line)
                line = self._ConvertAccents(line)
                state.Append(curr_section, line)

    def _HtmlSection(self, state, line):
        """
        Specific formatter for HTML section.
        """
        curr_section = state.CurrSection()
        state.InitSection(curr_section, "")
        state.Append(curr_section, line)

    # --- tag handlers

    def _DefaultTagHandler(self, state, tag, value):
        """
        Handles unknown izu:<tag>
        """
        state.Tags()[tag] = value.strip()

    def _DateHandler(self, state, tag, value):
        """
        Handles izu:date tags
        """
        m = _DATE_YMD.match(value.strip())
        if m:
            try:
                d = datetime(int(m.group("year" ) or 0),
                             int(m.group("month") or 0),
                             int(m.group("day"  ) or 0),
                             int(m.group("hour" ) or 0),
                             int(m.group("min"  ) or 0),
                             int(m.group("sec"  ) or 0))
                state.Tags()[tag] = d
            except ValueError:
                self._log.Error("Invalid tag 'izu:%s:%s' in %s", tag, value, state.Filename())


    def _CatHandler(self, state, tag, value):
        """
        Handle izu:cat (categories) tags.
        """
        #print 'vvvvvvvvvvvvvvvvvvvv\n'
        cats = state.Tags().get(tag, {})
        for cat in _IZU_CAT_SEP.split(value.lower()):
            if cat:
                #print '>>>> Cats '+cat+'\n'
                cats[cat] = True
                # ncars, ndining, nflying, ntrips generate hidden /perso/n<cat>/ pages
                # (excluded from category index) containing all public indexable posts from
                # <cat> plus posts tagged only with n<cat>.
                if cat in ('cars', 'dining', 'flying', 'trips'):
                    cats['n'+cat] = True
                    #print '>++> ' + 'n'+cat +'\n'
        state.Tags()[tag] = cats
        #print '^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\n'


    # --- Utilites

    def _GlobGlob(self, dir, pattern):
        """
        Traverse a directory tree starting at directory "dir" and using
        the glob-like pattern.

        Pattern can be composed of several path segments, each one
        being a glob-like expression. Each segment is resolved once
        going forward, thus making sure you can only select things in
        the current or sub-directories. For each glob resolved, only
        the first choice is taken into account.

        This is used by _ReplRigLink.
        """
        if isinstance(pattern, list):
            segments = pattern
        else:
            segments = pattern.split(os.path.sep)

        while segments:
            segment = segments[0]
            segments = segments[1:]

            # ignore invalid segments, the root segment (None) or
            # attemps to go backward (..)
            if not segment or segment == "." or segment == "..":
                continue

            listdir_cache = getattr(self, "_listdir_cache", None)
            if listdir_cache is None:
                listdir_cache = self._listdir_cache = {}
            entries = listdir_cache.get(dir)
            if entries is None:
                entries = listdir_cache[dir] = os.listdir(dir)
            for d in entries:
                leaf = os.path.basename(d)
                if fnmatch.fnmatch(leaf, segment):

                    if not segments:
                        return leaf
                    dir2 = os.path.join(dir, leaf)
                    found = self._GlobGlob(dir2, segments)
                    if found:
                        return os.path.join(leaf, found)

        return None

    def _SubprocessPopen(self, *popenargs, **kwargs):
        """
        Returns the result from subprocess.Popen().
        This is useful for mocking in unit tests.
        """
        return subprocess.Popen(*popenargs, **kwargs)

#------------------------
# Local Variables:
# mode: python
# tab-width: 4
# py-continuation-offset: 4
# py-indent-offset: 4
# sentence-end-double-space: nil
# fill-column: 79
# End:
