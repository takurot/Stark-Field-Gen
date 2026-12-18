use core::cmp::Ordering;
use core::hash::{Hash, Hasher};

/// A Mersenne31 element stored in a 31-bit word. Both 0 and the modulus represent zero.
#[derive(Clone, Copy, Debug, Default)]
#[repr(transparent)]
pub struct Mersenne31(u32);

impl Mersenne31 {
    pub const fn from_raw(word: u32) -> Option<Self> {
        if word <= crate::MODULUS {
            Some(Self(word))
        } else {
            None
        }
    }

    pub const fn to_raw(self) -> u32 {
        self.0
    }

    pub fn as_canonical_u32(self) -> u32 {
        crate::as_canonical_u32(self.0)
    }
}

impl PartialEq for Mersenne31 {
    fn eq(&self, other: &Self) -> bool {
        self.as_canonical_u32() == other.as_canonical_u32()
    }
}

impl Eq for Mersenne31 {}

impl Ord for Mersenne31 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_canonical_u32().cmp(&other.as_canonical_u32())
    }
}

impl PartialOrd for Mersenne31 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for Mersenne31 {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_canonical_u32().hash(state);
    }
}
