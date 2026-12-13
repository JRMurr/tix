// ==============================================================================
// LineIndex — byte offset to line and column
// ==============================================================================

/// Minimal line index for converting byte offsets to 1-indexed (line, column).
/// Column is measured in UTF-8 characters (not bytes), matching editor behavior.
pub struct LineIndex {
    /// Byte offset of the start of each line.
    line_starts: Vec<u32>,
}

impl LineIndex {
    pub fn new(text: &str) -> Self {
        let mut line_starts = vec![0u32];
        for (i, byte) in text.bytes().enumerate() {
            if byte == b'\n' {
                line_starts.push((i + 1) as u32);
            }
        }
        LineIndex { line_starts }
    }

    /// The 0-indexed line containing `byte_offset`.
    pub fn line(&self, byte_offset: u32) -> u32 {
        match self.line_starts.binary_search(&byte_offset) {
            Ok(exact) => exact as u32,
            Err(insert) => insert.saturating_sub(1) as u32,
        }
    }

    /// Returns `(line, column)`, both 1-indexed.
    /// Column counts UTF-8 characters from the start of the line.
    pub fn line_col(&self, text: &str, byte_offset: u32) -> (u32, u32) {
        let byte_offset = byte_offset.min(text.len() as u32);
        let line_idx = self.line(byte_offset) as usize;
        let line_start = self.line_starts[line_idx] as usize;
        let byte_offset = byte_offset as usize;
        let col_chars = text[line_start..byte_offset].chars().count();
        ((line_idx + 1) as u32, (col_chars + 1) as u32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_col_single_line() {
        let text = "hello world";
        let idx = LineIndex::new(text);
        assert_eq!(idx.line_col(text, 0), (1, 1));
        assert_eq!(idx.line_col(text, 5), (1, 6));
        assert_eq!(idx.line_col(text, 11), (1, 12));
    }

    #[test]
    fn line_col_multi_line() {
        let text = "abc\ndef\nghi";
        let idx = LineIndex::new(text);
        // 'a' at offset 0
        assert_eq!(idx.line_col(text, 0), (1, 1));
        // 'c' at offset 2
        assert_eq!(idx.line_col(text, 2), (1, 3));
        // '\n' at offset 3
        assert_eq!(idx.line_col(text, 3), (1, 4));
        // 'd' at offset 4
        assert_eq!(idx.line_col(text, 4), (2, 1));
        // 'g' at offset 8
        assert_eq!(idx.line_col(text, 8), (3, 1));
        // 'i' at offset 10
        assert_eq!(idx.line_col(text, 10), (3, 3));
    }

    #[test]
    fn line_col_clamps_past_eof() {
        let text = "ab";
        let idx = LineIndex::new(text);
        // Past end of text — clamped to end
        assert_eq!(idx.line_col(text, 100), (1, 3));
    }

    #[test]
    fn line_col_empty_text() {
        let text = "";
        let idx = LineIndex::new(text);
        assert_eq!(idx.line_col(text, 0), (1, 1));
    }

    #[test]
    fn line_col_multibyte_chars() {
        // "é" is 2 bytes in UTF-8, column should count chars not bytes
        let text = "éb";
        let idx = LineIndex::new(text);
        assert_eq!(idx.line_col(text, 0), (1, 1)); // start of 'é'
        assert_eq!(idx.line_col(text, 2), (1, 2)); // 'b' at byte 2, char col 2
        assert_eq!(idx.line_col(text, 3), (1, 3)); // past 'b'
    }

    #[test]
    fn line_col_at_newline_boundary() {
        let text = "a\nb";
        let idx = LineIndex::new(text);
        // At the newline itself (offset 1)
        assert_eq!(idx.line_col(text, 1), (1, 2));
        // After the newline (offset 2)
        assert_eq!(idx.line_col(text, 2), (2, 1));
    }

    #[test]
    fn line_matches_line_of_offset() {
        let text = "a\nbc\n\nd";
        let idx = LineIndex::new(text);
        for offset in 0..=text.len() {
            assert_eq!(
                idx.line(offset as u32),
                crate::line_of_offset(text, offset),
                "offset {offset}"
            );
        }
    }
}
