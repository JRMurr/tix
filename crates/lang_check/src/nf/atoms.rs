//! `Atoms`: a finite Boolean set over the primitive heads and string literals.

use std::collections::BTreeSet;

use lang_ty::PrimitiveTy;
use smol_str::SmolStr;

const NULL: u8 = 1 << 0;
const BOOL: u8 = 1 << 1;
const INT: u8 = 1 << 2;
const FLOAT: u8 = 1 << 3;
const PATH: u8 = 1 << 4;
const URI: u8 = 1 << 5;
const ALL_PRIMS: u8 = NULL | BOOL | INT | FLOAT | PATH | URI;
pub(crate) const NUMBER: u8 = INT | FLOAT;

/// Non-string primitive bits, in display order. `Number` is `int ∨ float`.
pub(crate) const PRIM_BITS: [(u8, PrimitiveTy); 6] = [
    (NULL, PrimitiveTy::Null),
    (BOOL, PrimitiveTy::Bool),
    (INT, PrimitiveTy::Int),
    (FLOAT, PrimitiveTy::Float),
    (PATH, PrimitiveTy::Path),
    (URI, PrimitiveTy::Uri),
];

/// The `string` head: some literals, or every string except some literals.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Strs {
    Only(BTreeSet<SmolStr>),
    Except(BTreeSet<SmolStr>),
}

impl Strs {
    fn none() -> Self {
        Strs::Only(BTreeSet::new())
    }

    fn all() -> Self {
        Strs::Except(BTreeSet::new())
    }

    fn union(&self, other: &Self) -> Self {
        use Strs::*;
        match (self, other) {
            (Only(a), Only(b)) => Only(a | b),
            (Only(a), Except(b)) | (Except(b), Only(a)) => Except(b - a),
            (Except(a), Except(b)) => Except(a & b),
        }
    }

    fn inter(&self, other: &Self) -> Self {
        use Strs::*;
        match (self, other) {
            (Only(a), Only(b)) => Only(a & b),
            (Only(a), Except(b)) | (Except(b), Only(a)) => Only(a - b),
            (Except(a), Except(b)) => Except(a | b),
        }
    }

    fn complement(&self) -> Self {
        match self {
            Strs::Only(a) => Strs::Except(a.clone()),
            Strs::Except(a) => Strs::Only(a.clone()),
        }
    }

    fn is_empty(&self) -> bool {
        matches!(self, Strs::Only(a) if a.is_empty())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Atoms {
    pub(crate) prims: u8,
    pub(crate) strs: Strs,
}

impl Atoms {
    pub(crate) fn empty() -> Self {
        Self {
            prims: 0,
            strs: Strs::none(),
        }
    }

    pub(crate) fn all() -> Self {
        Self {
            prims: ALL_PRIMS,
            strs: Strs::all(),
        }
    }

    pub(crate) fn prim(prim: PrimitiveTy) -> Self {
        let prims = match prim {
            PrimitiveTy::String => return Self::string(),
            PrimitiveTy::Null => NULL,
            PrimitiveTy::Bool => BOOL,
            PrimitiveTy::Int => INT,
            PrimitiveTy::Float => FLOAT,
            PrimitiveTy::Path => PATH,
            PrimitiveTy::Uri => URI,
            PrimitiveTy::Number => NUMBER,
        };
        Self {
            prims,
            strs: Strs::none(),
        }
    }

    fn string() -> Self {
        Self {
            prims: 0,
            strs: Strs::all(),
        }
    }

    pub(crate) fn lit(text: SmolStr) -> Self {
        Self {
            prims: 0,
            strs: Strs::Only(BTreeSet::from([text])),
        }
    }

    pub(crate) fn union(&self, other: &Self) -> Self {
        Self {
            prims: self.prims | other.prims,
            strs: self.strs.union(&other.strs),
        }
    }

    pub(crate) fn inter(&self, other: &Self) -> Self {
        Self {
            prims: self.prims & other.prims,
            strs: self.strs.inter(&other.strs),
        }
    }

    pub(crate) fn complement(&self) -> Self {
        Self {
            prims: !self.prims & ALL_PRIMS,
            strs: self.strs.complement(),
        }
    }

    pub(crate) fn minus(&self, other: &Self) -> Self {
        self.inter(&other.complement())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.prims == 0 && self.strs.is_empty()
    }

    pub(crate) fn is_all(&self) -> bool {
        *self == Self::all()
    }

    /// The one primitive these atoms are within: `string` for any strings,
    /// `number` for ints and floats.
    pub(crate) fn single_prim(&self) -> Option<PrimitiveTy> {
        if !self.strs.is_empty() {
            return (self.prims == 0).then_some(PrimitiveTy::String);
        }
        if self.prims == NUMBER {
            return Some(PrimitiveTy::Number);
        }
        PRIM_BITS
            .iter()
            .find(|(bit, _)| *bit == self.prims)
            .map(|&(_, prim)| prim)
    }
}
