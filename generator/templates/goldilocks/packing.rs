use core::cmp::Ordering;
use core::hash::{Hash, Hasher};

/// A Goldilocks element. Every 64-bit word is a valid representative.
#[derive(Clone, Copy, Default)]
#[repr(transparent)]
pub struct Goldilocks(u64);

impl Goldilocks {
    pub const fn from_raw(word: u64) -> Self {
        Self(word)
    }

    pub const fn to_raw(self) -> u64 {
        self.0
    }

    pub fn as_canonical_u64(self) -> u64 {
        crate::as_canonical_u64(self.0)
    }
}

impl PartialEq for Goldilocks {
    fn eq(&self, other: &Self) -> bool {
        self.as_canonical_u64() == other.as_canonical_u64()
    }
}

impl Eq for Goldilocks {}

impl Ord for Goldilocks {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_canonical_u64().cmp(&other.as_canonical_u64())
    }
}

impl PartialOrd for Goldilocks {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for Goldilocks {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_canonical_u64().hash(state);
    }
}

pub type Packing = Goldilocks;
pub const PACKING_WIDTH: usize = 1;
pub const BACKEND_ID: &str = "fallback";
