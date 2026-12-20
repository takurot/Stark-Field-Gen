use crate::MODULUS;

#[cfg(test)]
#[path = "differential_tests.rs"]
mod differential_tests;

#[path = "babybear_traits.rs"]
mod babybear_traits;
#[cfg(feature = "plonky3")]
#[path = "plonky3.rs"]
mod plonky3;
// __sfg_extension_begin
#[cfg(feature = "plonky3")]
#[path = "plonky3_extension.rs"]
mod plonky3_extension;
#[cfg(all(test, feature = "plonky3"))]
#[path = "plonky3_extension_tests.rs"]
mod plonky3_extension_tests;
// __sfg_extension_end

#[cfg(all(test, feature = "plonky3"))]
#[path = "plonky3_tests.rs"]
mod plonky3_tests;

#[cfg(feature = "plonky3")]
extern crate p3_field;
#[cfg(feature = "plonky3")]
use self::p3_field::{Packable, PackedValue};
#[cfg(feature = "plonky3")]
use core::convert::TryInto;

/// A BabyBear element stored in Montgomery form.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct BabyBear(u32);

impl BabyBear {
    /// Accepts a Montgomery word in the field's storage range.
    pub const fn from_montgomery(value: u32) -> Option<Self> {
        if value < MODULUS {
            Some(Self(value))
        } else {
            None
        }
    }

    pub const fn to_montgomery(self) -> u32 {
        self.0
    }
}

#[cfg(feature = "plonky3")]
impl Packable for BabyBear {}

include!("packing_backend.rs");

#[cfg(feature = "plonky3")]
const _: () = assert!(<Packing as PackedValue>::WIDTH == PACKING_WIDTH);

macro_rules! packed_value {
    ($name:ident, $lanes:literal) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(transparent)]
        pub struct $name([BabyBear; $lanes]);

        const _: () = {
            assert!(core::mem::align_of::<$name>() == core::mem::align_of::<BabyBear>());
            assert!(core::mem::size_of::<$name>() == $lanes * core::mem::size_of::<BabyBear>());
        };

        #[cfg(feature = "plonky3")]
        // SAFETY: The transparent wrapper has the size, alignment, and valid values of
        // its lane array. Reborrowing its lanes exposes only valid BabyBear elements.
        unsafe impl PackedValue for $name {
            type Value = BabyBear;
            const WIDTH: usize = $lanes;

            fn from_fn<F: FnMut(usize) -> BabyBear>(f: F) -> Self {
                Self(core::array::from_fn(f))
            }

            fn from_slice(slice: &[BabyBear]) -> &Self {
                let lanes: &[BabyBear; $lanes] = slice.try_into().expect("incorrect slice length");
                // SAFETY: Self has the same size, alignment, and valid values as the array.
                unsafe { &*core::ptr::from_ref(lanes).cast::<Self>() }
            }

            fn from_slice_mut(slice: &mut [BabyBear]) -> &mut Self {
                let lanes: &mut [BabyBear; $lanes] =
                    slice.try_into().expect("incorrect slice length");
                // SAFETY: This reborrows the entire exclusive array with identical layout.
                unsafe { &mut *core::ptr::from_mut(lanes).cast::<Self>() }
            }

            fn as_slice(&self) -> &[BabyBear] {
                &self.0
            }

            fn as_slice_mut(&mut self) -> &mut [BabyBear] {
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
            .all(|lane| lane.0 < MODULUS)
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
            .all(|lane| lane.0 < MODULUS)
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
            .all(|lane| lane.0 < MODULUS)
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
        Self(lanes.map(BabyBear))
    }
}

#[cfg(all(test, feature = "plonky3"))]
pub(crate) fn assert_test_backend() {
    assert_eq!(<Packing as PackedValue>::WIDTH, PACKING_WIDTH);
    if let Some(expected) = option_env!("SFG_EXPECT_PACKING_WIDTH") {
        assert_eq!(PACKING_WIDTH, expected.parse::<usize>().unwrap());
    }
    if let Some(expected) = option_env!("SFG_EXPECT_BACKEND") {
        assert_eq!(BACKEND_ID, expected);
    }
}

#[cfg(all(test, feature = "plonky3"))]
mod tests {
    use super::{BabyBear, PackedAvx2, PackedNeon, PackedValue, MODULUS};

    #[repr(align(32))]
    struct Aligned([BabyBear; 9]);

    fn values() -> Aligned {
        Aligned(core::array::from_fn(|i| {
            BabyBear::from_montgomery(i as u32).unwrap()
        }))
    }

    fn check_offset_slice<P: PackedValue<Value = BabyBear>>() {
        let mut data = values();
        let lanes = &mut data.0[1..1 + P::WIDTH];
        let ptr = lanes.as_ptr();
        assert!(!ptr.addr().is_multiple_of(16));
        assert_eq!(P::from_slice(lanes).as_slice().as_ptr(), ptr);
        assert_eq!(
            *P::from_slice(lanes).as_slice().last().unwrap(),
            lanes[P::WIDTH - 1]
        );

        P::from_slice_mut(lanes).as_slice_mut()[0] =
            BabyBear::from_montgomery(MODULUS - 1).unwrap();
        P::pack_slice_mut(lanes)[0].as_slice_mut()[P::WIDTH - 1] = BabyBear::default();
        assert_eq!(lanes[0].to_montgomery(), MODULUS - 1);
        assert_eq!(lanes[P::WIDTH - 1], BabyBear::default());
    }

    #[test]
    fn scalar_aligned_slices_can_be_reborrowed_and_mutated() {
        check_offset_slice::<PackedAvx2>();
        check_offset_slice::<PackedNeon>();
    }

    #[test]
    fn selected_width_and_montgomery_range() {
        super::assert_test_backend();
        assert_eq!(BabyBear::WIDTH, 1);
        assert!(BabyBear::from_montgomery(MODULUS - 1).is_some());
        assert!(BabyBear::from_montgomery(MODULUS).is_none());
    }

    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    #[test]
    fn avx2_register_conversion_preserves_lanes_and_checks_range() {
        use core::arch::x86_64::_mm256_loadu_si256;
        let data = values();
        let packed = PackedAvx2::from_slice(&data.0[1..]);
        assert_eq!(
            PackedAvx2::try_from_register(packed.to_register()),
            Some(*packed)
        );

        let words = [MODULUS; 8];
        // SAFETY: The array supplies 32 readable bytes and AVX2 is enabled.
        let invalid = unsafe { _mm256_loadu_si256(words.as_ptr().cast()) };
        assert!(PackedAvx2::try_from_register(invalid).is_none());
    }

    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    #[test]
    fn neon_register_conversion_preserves_lanes_and_checks_range() {
        use core::arch::aarch64::vld1q_u32;
        let data = values();
        let packed = PackedNeon::from_slice(&data.0[1..5]);
        assert_eq!(
            PackedNeon::try_from_register(packed.to_register()),
            Some(*packed)
        );

        let words = [MODULUS; 4];
        // SAFETY: The array supplies four readable u32 lanes and NEON is enabled.
        let invalid = unsafe { vld1q_u32(words.as_ptr()) };
        assert!(PackedNeon::try_from_register(invalid).is_none());
    }
}
