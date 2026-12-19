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

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct PackedAvx2([Goldilocks; 4]);

impl PackedAvx2 {
    pub const WIDTH: usize = 4;

    pub fn from_fn(f: impl FnMut(usize) -> Goldilocks) -> Self {
        Self(core::array::from_fn(f))
    }

    pub fn as_slice(&self) -> &[Goldilocks] {
        &self.0
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
impl PackedAvx2 {
    #[inline]
    pub fn to_register(self) -> core::arch::x86_64::__m256i {
        // SAFETY: The register and the transparent array contain the same four 64-bit words.
        unsafe { core::mem::transmute(self) }
    }

    #[inline]
    pub fn from_register(value: core::arch::x86_64::__m256i) -> Self {
        // SAFETY: All four 64-bit words are initialized and each bit pattern is valid.
        unsafe { core::mem::transmute(value) }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct PackedNeon([Goldilocks; 2]);

impl PackedNeon {
    pub const WIDTH: usize = 2;

    pub fn from_fn(f: impl FnMut(usize) -> Goldilocks) -> Self {
        Self(core::array::from_fn(f))
    }

    pub fn as_slice(&self) -> &[Goldilocks] {
        &self.0
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
impl PackedNeon {
    #[inline]
    pub fn to_register(self) -> core::arch::aarch64::uint64x2_t {
        // SAFETY: Both types contain two initialized 64-bit words.
        unsafe { core::mem::transmute(self) }
    }

    #[inline]
    pub fn from_register(value: core::arch::aarch64::uint64x2_t) -> Self {
        // SAFETY: Both types contain two 64-bit words. Every word is a valid field lane.
        unsafe { core::mem::transmute(value) }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct PackedAvx512([Goldilocks; 8]);

impl PackedAvx512 {
    pub const WIDTH: usize = 8;

    pub fn from_fn(f: impl FnMut(usize) -> Goldilocks) -> Self {
        Self(core::array::from_fn(f))
    }

    pub fn as_slice(&self) -> &[Goldilocks] {
        &self.0
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
impl PackedAvx512 {
    #[inline]
    pub fn to_register(self) -> core::arch::x86_64::__m512i {
        // SAFETY: The register and the transparent array contain the same eight 64-bit words.
        unsafe { core::mem::transmute(self) }
    }

    #[inline]
    pub fn from_register(value: core::arch::x86_64::__m512i) -> Self {
        // SAFETY: All eight 64-bit words are initialized and each bit pattern is valid.
        unsafe { core::mem::transmute(value) }
    }
}

include!("packing_backend.rs");
