// ==============================================================================
// tix/embeddedRegions: the wire form of embedded regions
// ==============================================================================

use lsp_types::{Range, TextDocumentIdentifier};
use serde::{Deserialize, Serialize};

use super::decode::Piece;
use super::Region;
use crate::convert::LineIndex;

/// `experimental` server capability announcing the request. Its
/// `highlightLanguages` are those the server highlights in semantic tokens.
pub const CAPABILITY: &str = "tixEmbeddedRegions";

pub enum EmbeddedRegions {}

impl lsp_types::request::Request for EmbeddedRegions {
    type Params = EmbeddedRegionsParams;
    type Result = Option<Vec<RegionInfo>>;
    const METHOD: &'static str = "tix/embeddedRegions";
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EmbeddedRegionsParams {
    pub text_document: TextDocumentIdentifier,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RegionInfo {
    pub lang: String,
    /// The whole literal, delimiters included.
    pub range: Range,
    /// The literal's decoded text, in order: a part's text is its source
    /// range's, or the value of the one escape there.
    pub parts: Vec<PartInfo>,
    /// Interpolations, `${` to `}`.
    pub holes: Vec<Range>,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct PartInfo {
    pub range: Range,
    pub text: String,
}

pub fn region_info(region: &Region, lines: &LineIndex) -> RegionInfo {
    let mut parts = Vec::new();
    let mut holes = Vec::new();
    for piece in &region.decoded.pieces {
        match piece {
            Piece::Text(part) => parts.push(PartInfo {
                range: lines.range(part.range),
                text: part.text.clone(),
            }),
            Piece::Hole(range) => holes.push(lines.range(*range)),
        }
    }

    RegionInfo {
        lang: region.lang.to_string(),
        range: lines.range(region.range),
        parts,
        holes,
    }
}
