use std::borrow::Cow;
use std::fmt::Debug;

#[cfg(feature = "encoding")]
use encoding_rs::UTF_8;

use crate::errors::{Error, IllFormedError, Result};
use crate::events::{
    BytesCData, BytesComment, BytesDecl, BytesEnd, BytesPI, BytesStart, BytesText, Event,
};
use crate::parser::{Parser, PiParser};
#[cfg(feature = "encoding")]
use crate::reader::EncodingRef;
use crate::reader::{BangType, Config, DtdParser, ParseState};
use crate::utils::{is_whitespace, name_len};

/// A name is invalid if it does not start with a letter, `_` or `:`.
///
/// This is an incomplete approximation of the XML `NameStartChar`
/// production, not a full validation of the name:
///
/// - Only the first character is checked. The remaining characters are
///   not validated at all, so a name such as `a$b` is accepted even
///   though `$` is not a `NameChar`.
/// - The first character is accepted if it is `_`, `:` or a Unicode
///   alphabetic character ([`char::is_alphabetic`]), instead of the
///   exact code point ranges of `NameStartChar`. This both accepts
///   some characters the production excludes and rejects some it
///   allows, for example the zero-width joiner/non-joiner
///   (U+200C/U+200D) and CJK punctuation such as U+3001.
///
/// In practice it rejects tags without a name (`<>`, `< >`, `< />`,
/// `</>`, `</ >`) and names starting with a digit or punctuation
/// (`<1stElement>`, `<-foo>`), which are the cases that previously
/// produced events with an empty or clearly invalid name.
fn invalid_element_name(name: &str) -> bool {
    !matches!(name.chars().next(), Some(c) if c.is_alphabetic() || c == '_' || c == ':')
}

/// A struct that holds a current reader state and a parser configuration.
/// It is independent on a way of reading data: the reader feed data into it and
/// get back produced [`Event`]s.
#[derive(Clone, Debug)]
pub(super) struct ReaderState {
    /// Number of bytes read from the source of data since the reader was created
    pub offset: u64,
    /// A snapshot of an `offset` of the last error returned. It can be less than
    /// `offset`, because some errors conveniently report at earlier position,
    /// and changing `offset` is not possible, because `Error::IllFormed` errors
    /// are recoverable.
    pub last_error_offset: u64,
    /// Defines how to process next byte
    pub state: ParseState,
    /// User-defined settings that affect parsing
    pub config: Config,
    /// All currently Started elements which didn't have a matching
    /// End element yet.
    ///
    /// For an XML
    ///
    /// ```xml
    /// <root><one/><inner attr="value">|<tag></inner></root>
    /// ```
    /// when cursor at the `|` position buffer contains:
    ///
    /// ```text
    /// rootinner
    /// ^   ^
    /// ```
    ///
    /// The `^` symbols shows which positions stored in the [`Self::opened_starts`]
    /// (0 and 4 in that case).
    opened_buffer: String,
    /// Opened name start indexes into [`Self::opened_buffer`]. See documentation
    /// for that field for details
    opened_starts: Vec<usize>,

    #[cfg(feature = "encoding")]
    /// Reference to the encoding used to read an XML
    pub encoding: EncodingRef,
}

impl ReaderState {
    /// Trims end whitespaces from `buf`, if required, and returns a text event.
    ///
    /// # Parameters
    /// - `buf`: data from the start of stream to the first `<` or from `>` to `<`
    pub fn emit_text<'b>(&mut self, buf: &'b str) -> Result<BytesText<'b>> {
        let content = if self.config.trim_text_end {
            // Skip the ending '<'
            let len = buf
                .as_bytes()
                .iter()
                .rposition(|&b| !is_whitespace(b))
                .map_or(0, |p| p + 1);
            &buf[..len]
        } else {
            buf
        };
        Ok(BytesText::wrap(content))
    }

    /// Returns `Comment`, `CData` or `DocType` event.
    ///
    /// `buf` contains data between `<` and `>`:
    /// - CDATA: `<![CDATA[...]]`
    /// - Comment: `<!--...--`
    /// - Doctype (uppercase): `<!D...`
    /// - Doctype (lowercase): `<!d...`
    pub fn emit_bang<'b>(&mut self, bang_type: BangType, buf: &'b str) -> Result<Event<'b>> {
        let buf_bytes = buf.as_bytes();
        debug_assert!(
            buf_bytes.starts_with(b"<!"),
            "CDATA, comment or DOCTYPE must start from '<!':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );
        debug_assert!(
            buf_bytes.ends_with(b">"),
            "CDATA, comment or DOCTYPE must end with '>':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );

        let uncased_starts_with = |string: &[u8], prefix: &[u8]| {
            string.len() >= prefix.len() && string[..prefix.len()].eq_ignore_ascii_case(prefix)
        };

        let len = buf.len();
        match bang_type {
            BangType::Comment if buf_bytes.starts_with(b"<!--") => {
                debug_assert!(
                    buf_bytes.ends_with(b"-->"),
                    "comment must end with '-->':\n{:?}",
                    crate::utils::Bytes(buf_bytes)
                );
                if self.config.check_comments {
                    // search if '--' not in comments
                    let mut haystack = &buf_bytes[4..len - 3];
                    let mut off = 0;
                    while let Some(p) = memchr::memchr(b'-', haystack) {
                        off += p + 1;
                        // if next byte after `-` is also `-`, return an error
                        if buf_bytes[4 + off] == b'-' {
                            // Explanation of the magic:
                            //
                            // - `self.offset` just after `>`,
                            // - `buf` contains `<!-- con--tent --`
                            // - `p` is counted from byte after `<!--`
                            //
                            // <!-- con--tent -->:
                            // ~~~~~~~~~~~~~~~~~~: - buf
                            //  :  ===========   : - zone of search (possible values of `p`)
                            //  :  |---p         : - p is counted from | (| is 0)
                            //  :  :   :         ^ - self.offset
                            //  ^  :   :           - self.offset - len
                            //     ^   :           - self.offset - len + 4
                            //         ^           - self.offset - len + 4 + p
                            self.last_error_offset = self.offset - len as u64 + 4 + p as u64;
                            return Err(Error::IllFormed(IllFormedError::DoubleHyphenInComment));
                        }
                        // Continue search after single `-` (+1 to skip it)
                        haystack = &haystack[p + 1..];
                    }
                }
                Ok(Event::Comment(BytesComment::wrap(
                    // Cut of `<!--` and `-->` from start and end
                    &buf[4..len - 3],
                )))
            }
            // XML requires uppercase only:
            // https://www.w3.org/TR/xml11/#sec-cdata-sect
            // Even HTML5 required uppercase only:
            // https://html.spec.whatwg.org/multipage/parsing.html#markup-declaration-open-state
            BangType::CData if buf_bytes.starts_with(b"<![CDATA[") => {
                debug_assert!(
                    buf_bytes.ends_with(b"]]>"),
                    "CDATA must end with ']]>':\n{:?}",
                    crate::utils::Bytes(buf_bytes)
                );
                Ok(Event::CData(BytesCData::wrap(
                    // Cut of `<![CDATA[` and `]]>` from start and end
                    &buf[9..len - 3],
                )))
            }
            // XML requires uppercase only, but we will check that on validation stage:
            // https://www.w3.org/TR/xml11/#sec-prolog-dtd
            // HTML5 allows mixed case for doctype declarations:
            // https://html.spec.whatwg.org/multipage/parsing.html#markup-declaration-open-state
            BangType::DocType(DtdParser::Finished)
                if uncased_starts_with(buf_bytes, b"<!DOCTYPE") =>
            {
                match buf_bytes[9..len - 1]
                    .iter()
                    .position(|&b| !is_whitespace(b))
                {
                    Some(start) => Ok(Event::DocType(BytesText::wrap(
                        // Cut of `<!DOCTYPE` and any number of spaces from start and `>` from the end
                        &buf[9 + start..len - 1],
                    ))),
                    None => {
                        // Because we here, we at least read `<!DOCTYPE>` and offset after `>`.
                        // We want report error at place where name is expected - this is just
                        // before `>`
                        self.last_error_offset = self.offset - 1;
                        Err(Error::IllFormed(IllFormedError::MissingDoctypeName))
                    }
                }
            }
            _ => {
                // <!....>
                // ~~~~~~~- `buf` contains that and `self.offset` is after `>`.
                // ^------- We report error at that position, so we need to subtract buf len
                self.last_error_offset = self.offset - len as u64;
                Err(Error::Syntax(bang_type.to_err()))
            }
        }
    }

    /// Wraps content of `buf` into the [`Event::End`] event. Does the check that
    /// end name matches the last opened start name if `self.config.check_end_names` is set.
    ///
    /// `buf` contains data between `<` and up to, including, `>`, for example `</tag>`.
    pub fn emit_end<'b>(&mut self, buf: &'b str) -> Result<Event<'b>> {
        let buf_bytes = buf.as_bytes();
        debug_assert!(
            buf_bytes.starts_with(b"</"),
            "end tag must start from '</':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );
        debug_assert!(
            buf_bytes.ends_with(b">"),
            "end tag must end with '>':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );

        // Strip the `</` and `>` characters. `content` contains data between `</` and `>`
        let content = &buf[2..buf.len() - 1];
        // XML standard permits whitespaces after the markup name in closing tags.
        // Let's strip them from the buffer before comparing tag names.
        let name = if self.config.trim_markup_names_in_closing_tags {
            if let Some(pos_end_name) = content.as_bytes().iter().rposition(|&b| !is_whitespace(b))
            {
                &content[..pos_end_name + 1]
            } else {
                content
            }
        } else {
            content
        };

        // An end tag with an invalid name does not close anything, so reject
        // it before touching the opened stack
        if self.check_element_names() && invalid_element_name(name) {
            // Report error at start of the end tag at `<` character
            self.last_error_offset = self.offset - buf.len() as u64;
            return Err(Error::IllFormed(IllFormedError::InvalidElementName));
        }

        // Get the index in self.opened_buffer of the name of the last opened tag
        match self.opened_starts.pop() {
            Some(start) => {
                if self.config.check_end_names {
                    let expected = &self.opened_buffer[start..];
                    if name != expected {
                        let expected = expected.to_owned();
                        // #513: In order to allow error recovery we should drop content of the buffer
                        self.opened_buffer.truncate(start);

                        // Report error at start of the end tag at `<` character
                        self.last_error_offset = self.offset - buf.len() as u64;
                        return Err(Error::IllFormed(IllFormedError::MismatchedEndTag {
                            expected,
                            found: name.to_owned(),
                        }));
                    }
                }

                self.opened_buffer.truncate(start);
            }
            None => {
                if !self.config.allow_unmatched_ends {
                    // Report error at start of the end tag at `<` character
                    self.last_error_offset = self.offset - buf.len() as u64;
                    return Err(Error::IllFormed(IllFormedError::UnmatchedEndTag(
                        name.to_owned(),
                    )));
                }
            }
        }

        Ok(Event::End(BytesEnd::wrap(Cow::Borrowed(name))))
    }

    /// `buf` contains data between `<` and `>` and the first byte is `?`.
    /// `self.offset` already after the `>`
    ///
    /// Returns `Decl` or `PI` event
    pub fn emit_question_mark<'b>(&mut self, buf: &'b str) -> Result<Event<'b>> {
        let buf_bytes = buf.as_bytes();
        debug_assert!(
            buf_bytes.starts_with(b"<?"),
            "processing instruction or XML declaration must start from '<?':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );
        debug_assert!(
            buf_bytes.ends_with(b"?>"),
            "processing instruction or XML declaration must end with '?>':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );

        let len = buf.len();
        // We accept at least <??>
        //                    ~~~~ - len = 4
        if len > 3 {
            // Cut of `<?` and `?>` from start and end
            let content = &buf[2..len - 2];
            let content_bytes = content.as_bytes();
            let len = content.len();

            if content_bytes.starts_with(b"xml") && (len == 3 || is_whitespace(content_bytes[3])) {
                let event = BytesDecl::from_start(BytesStart::wrap(content, 3));

                // Try getting encoding from the declaration event
                #[cfg(feature = "encoding")]
                if self.encoding.can_be_refined() {
                    if let Some(encoding) = event.encoder() {
                        self.encoding = EncodingRef::XmlDetected(encoding);
                    }
                }

                Ok(Event::Decl(event))
            } else {
                Ok(Event::PI(BytesPI::wrap(content, name_len(content_bytes))))
            }
        } else {
            // <?...?>
            // ~~~~~~~- `buf` contains that and `self.offset` is after `>`.
            // ^------- We report error at that position, so we need to subtract buf len
            self.last_error_offset = self.offset - len as u64;
            Err(Error::Syntax(PiParser(false).eof_error(buf_bytes)))
        }
    }

    /// Converts content of a tag to a `Start` or an `Empty` event
    ///
    /// # Parameters
    /// - `content`: Content of a tag between `<` and `>`
    pub fn emit_start<'b>(&mut self, buf: &'b str) -> Result<Event<'b>> {
        let buf_bytes = buf.as_bytes();
        debug_assert!(
            buf_bytes.starts_with(b"<"),
            "start or empty tag must start from '<':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );
        debug_assert!(
            buf_bytes.ends_with(b">"),
            "start or empty tag must end with '>':\n{:?}",
            crate::utils::Bytes(buf_bytes)
        );

        // strip `<`
        let content = &buf[1..];
        let content_bytes = &buf_bytes[1..];
        if let Some(content_bytes) = content_bytes.strip_suffix(b"/>") {
            // This is self-closed tag `<something/>`
            let content = &content[..content_bytes.len()];
            let event = BytesStart::wrap(content, name_len(content_bytes));

            if self.config.expand_empty_elements {
                self.state = ParseState::InsideEmpty;
                self.opened_starts.push(self.opened_buffer.len());
                self.opened_buffer.push_str(event.name().as_ref());
                Ok(Event::Start(event))
            } else {
                Ok(Event::Empty(event))
            }
        } else {
            // strip `>`
            let content_bytes = &content_bytes[..content_bytes.len() - 1];
            let content = &content[..content_bytes.len()];
            let event = BytesStart::wrap(content, name_len(content_bytes));

            // #514: Always store names event when .check_end_names == false,
            // because checks can be temporary disabled and when they would be
            // enabled, we should have that information
            self.opened_starts.push(self.opened_buffer.len());
            self.opened_buffer.push_str(event.name().as_ref());
            Ok(Event::Start(event))
        }
    }

    /// Whether element names should be validated for the next event.
    ///
    /// The check is skipped for encodings that are not ASCII compatible
    /// (UTF-16, ISO-2022-JP): without a decoding reader the name is still
    /// in the original encoding, for example interleaved with NUL bytes
    /// for UTF-16LE, so it cannot be validated as text. This also keeps
    /// encoding detection working, which relies on reading the first
    /// events of such documents with a plain reader.
    fn check_element_names(&self) -> bool {
        if !self.config.check_element_names {
            return false;
        }
        #[cfg(feature = "encoding")]
        if !self.encoding.encoding().is_ascii_compatible() {
            return false;
        }
        true
    }

    /// Validates a produced event according to the enabled checks in
    /// [`Config`]. Currently this only implements
    /// [`Config::check_element_names`]: a start, empty or end tag without a
    /// name is reported as [`IllFormedError::InvalidElementName`] instead of
    /// being returned as an event with an empty name.
    ///
    /// [`Config`]: crate::reader::Config
    /// [`Config::check_element_names`]: crate::reader::Config::check_element_names
    pub fn validate_event<'b>(&mut self, event: Event<'b>) -> Result<Event<'b>> {
        if !self.check_element_names() {
            return Ok(event);
        }
        match event {
            Event::Start(event) if invalid_element_name(event.name().as_ref()) => {
                // An expanded empty element is followed by a synthetic end
                // event, which should not be produced for a rejected tag
                let expanded = matches!(self.state, ParseState::InsideEmpty);
                // Report error at start of the tag at `<` character.
                // `event` does not contain `<` and `>` (or `/>` if expanded)
                self.last_error_offset =
                    self.offset - event.len() as u64 - if expanded { 3 } else { 2 };
                // Drop the rejected element from the opened stack so that
                // parsing can continue after the error
                if let Some(start) = self.opened_starts.pop() {
                    self.opened_buffer.truncate(start);
                }
                if expanded {
                    self.state = ParseState::InsideText;
                }
                Err(Error::IllFormed(IllFormedError::InvalidElementName))
            }
            Event::Empty(event) if invalid_element_name(event.name().as_ref()) => {
                // Report error at start of the tag at `<` character.
                // `event` does not contain `<` and `/>`
                self.last_error_offset = self.offset - event.len() as u64 - 3;
                Err(Error::IllFormed(IllFormedError::InvalidElementName))
            }
            Event::End(event) if invalid_element_name(event.name().as_ref()) => {
                // Report error at start of the end tag at `<` character.
                // `event` contains only the name, without `</` and `>`
                self.last_error_offset = self.offset - event.len() as u64 - 3;
                Err(Error::IllFormed(IllFormedError::InvalidElementName))
            }
            event => Ok(event),
        }
    }

    #[inline]
    pub fn close_expanded_empty<'b>(
        &mut self,
        store: impl FnOnce(&str) -> Cow<'b, str>,
    ) -> BytesEnd<'b> {
        self.state = ParseState::InsideText;
        let start = self.opened_starts.pop().unwrap();
        let name = store(&self.opened_buffer[start..]);
        self.opened_buffer.truncate(start);
        BytesEnd::wrap(name)
    }
}

impl Default for ReaderState {
    fn default() -> Self {
        Self {
            offset: 0,
            last_error_offset: 0,
            state: ParseState::Init,
            config: Config::default(),
            opened_buffer: String::new(),
            opened_starts: Vec::new(),

            #[cfg(feature = "encoding")]
            encoding: EncodingRef::Implicit(UTF_8),
        }
    }
}
