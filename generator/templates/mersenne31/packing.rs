use core::cmp::Ordering;
use core::hash::{Hash, Hasher};

#[cfg(feature = "plonky3")]
use core::convert::TryInto;
#[cfg(feature = "plonky3")]
use p3_field::{Packable, PackedValue};

#[cfg(feature = "plonky3")]
#[path = "plonky3.rs"]
mod plonky3;
#[cfg(feature = "plonky3")]
#[path = "plonky3_extension.rs"]
mod plonky3_extension;
#[cfg(all(test, feature = "plonky3"))]
#[path = "plonky3_extension_tests.rs"]
mod plonky3_extension_tests;
#[cfg(all(test, feature = "plonky3"))]
#[path = "plonky3_tests.rs"]
mod plonky3_tests;
#[path = "traits.rs"]
mod traits;

/// A Mersenne31 element stored in a 31-bit word. Both 0 and the modulus represent zero.
#[derive(Clone, Copy, Default)]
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

#[cfg(feature = "plonky3")]
impl Packable for Mersenne31 {}

include!("packing_backend.rs");

#[cfg(feature = "plonky3")]
const _: () = assert!(<Packing as PackedValue>::WIDTH == PACKING_WIDTH);

macro_rules! packed_value {
    ($name:ident, $lanes:literal) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(transparent)]
        pub struct $name([Mersenne31; $lanes]);

        impl $name {
            pub const WIDTH: usize = $lanes;

            pub fn from_fn(f: impl FnMut(usize) -> Mersenne31) -> Self {
                Self(core::array::from_fn(f))
            }

            pub fn as_slice(&self) -> &[Mersenne31] {
                &self.0
            }
        }

        #[cfg(feature = "plonky3")]
        // SAFETY: The transparent wrapper has the size, alignment, and valid values of
        // its lane array. Reborrowing its lanes exposes only valid Mersenne31 elements.
        unsafe impl PackedValue for $name {
            type Value = Mersenne31;
            const WIDTH: usize = $lanes;

            fn from_fn<F: FnMut(usize) -> Mersenne31>(f: F) -> Self {
                Self(core::array::from_fn(f))
            }

            fn from_slice(slice: &[Mersenne31]) -> &Self {
                let lanes: &[Mersenne31; $lanes] =
                    slice.try_into().expect("incorrect slice length");
                // SAFETY: Self has the same size, alignment, and valid values as the array.
                unsafe { &*core::ptr::from_ref(lanes).cast::<Self>() }
            }

            fn from_slice_mut(slice: &mut [Mersenne31]) -> &mut Self {
                let lanes: &mut [Mersenne31; $lanes] =
                    slice.try_into().expect("incorrect slice length");
                // SAFETY: This reborrows the entire exclusive array with identical layout.
                unsafe { &mut *core::ptr::from_mut(lanes).cast::<Self>() }
            }

            fn as_slice(&self) -> &[Mersenne31] {
                &self.0
            }

            fn as_slice_mut(&mut self) -> &mut [Mersenne31] {
                &mut self.0
            }
        }
    };
}

packed_value!(PackedAvx512, 16);
packed_value!(PackedAvx2, 8);
packed_value!(PackedNeon, 4);

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
impl PackedAvx512 {
    #[inline]
    pub fn to_register(&self) -> core::arch::x86_64::__m512i {
        // SAFETY: Both values contain sixteen contiguous initialized u32 lanes.
        unsafe { core::mem::transmute::<Self, core::arch::x86_64::__m512i>(*self) }
    }

    pub fn try_from_register(value: core::arch::x86_64::__m512i) -> Option<Self> {
        let packed = Self::from_register(value);
        packed
            .0
            .iter()
            .all(|lane| lane.0 <= crate::MODULUS)
            .then_some(packed)
    }

    // Callers either check each lane or obtain the register from a certified operation.
    #[inline]
    fn from_register(value: core::arch::x86_64::__m512i) -> Self {
        // SAFETY: Both values contain sixteen contiguous u32 lanes, and every u32 bit pattern
        // is valid in memory. The caller checks or proves the field storage invariant.
        unsafe { core::mem::transmute::<core::arch::x86_64::__m512i, Self>(value) }
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
impl PackedAvx2 {
    #[inline]
    pub fn to_register(&self) -> core::arch::x86_64::__m256i {
        // SAFETY: Both values contain eight contiguous initialized u32 lanes.
        unsafe { core::mem::transmute::<Self, core::arch::x86_64::__m256i>(*self) }
    }

    pub fn try_from_register(value: core::arch::x86_64::__m256i) -> Option<Self> {
        let packed = Self::from_register(value);
        packed
            .0
            .iter()
            .all(|lane| lane.0 <= crate::MODULUS)
            .then_some(packed)
    }

    // Callers either check each lane or obtain the register from a certified operation.
    #[inline]
    fn from_register(value: core::arch::x86_64::__m256i) -> Self {
        // SAFETY: Both values contain eight contiguous u32 lanes, and every u32 bit pattern
        // is valid in memory. The caller checks or proves the field storage invariant.
        unsafe { core::mem::transmute::<core::arch::x86_64::__m256i, Self>(value) }
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
impl PackedNeon {
    #[inline]
    pub fn to_register(&self) -> core::arch::aarch64::uint32x4_t {
        use core::arch::aarch64::vld1q_u32;
        // SAFETY: The four transparent u32 lanes are initialized and readable with u32
        // alignment. This module is built with NEON enabled.
        unsafe { vld1q_u32(self.0.as_ptr().cast()) }
    }

    pub fn try_from_register(value: core::arch::aarch64::uint32x4_t) -> Option<Self> {
        let packed = Self::from_register(value);
        packed
            .0
            .iter()
            .all(|lane| lane.0 <= crate::MODULUS)
            .then_some(packed)
    }

    // Callers either check each lane or obtain the register from a certified operation.
    #[inline]
    fn from_register(value: core::arch::aarch64::uint32x4_t) -> Self {
        use core::arch::aarch64::vst1q_u32;
        let mut lanes = [0; 4];
        // SAFETY: The array contains four writable, u32-aligned lanes, and this module is
        // built with NEON enabled.
        unsafe { vst1q_u32(lanes.as_mut_ptr(), value) };
        Self(lanes.map(Mersenne31))
    }
}

#[cfg(test)]
pub(crate) fn assert_test_backend() {
    if let Some(expected) = option_env!("SFG_EXPECT_PACKING_WIDTH") {
        assert_eq!(PACKING_WIDTH, expected.parse::<usize>().unwrap());
    }
    if let Some(expected) = option_env!("SFG_EXPECT_BACKEND") {
        assert_eq!(BACKEND_ID, expected);
    }
}
