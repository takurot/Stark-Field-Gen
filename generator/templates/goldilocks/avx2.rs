use core::arch::x86_64::*;

use super::PackedAvx2 as Packed;
use crate::MODULUS;

mod intrinsics {
    include!("avx2_intrinsics.rs");
}
use self::intrinsics::{cmplt_epu64, mul_wide_epu64};

#[inline]
#[target_feature(enable = "avx2")]
fn add_impl(a: __m256i, b: __m256i) -> __m256i {
    let epsilon = _mm256_set1_epi64x(i64::from(u32::MAX));
    let sum = _mm256_add_epi64(a, b);
    let fix = _mm256_and_si256(cmplt_epu64(sum, a), epsilon);
    let corrected = _mm256_add_epi64(sum, fix);
    _mm256_add_epi64(
        corrected,
        _mm256_and_si256(cmplt_epu64(corrected, sum), epsilon),
    )
}

#[inline]
#[target_feature(enable = "avx2")]
fn sub_impl(a: __m256i, b: __m256i) -> __m256i {
    let epsilon = _mm256_set1_epi64x(i64::from(u32::MAX));
    let difference = _mm256_sub_epi64(a, b);
    let fix = _mm256_and_si256(cmplt_epu64(a, b), epsilon);
    let corrected = _mm256_sub_epi64(difference, fix);
    _mm256_sub_epi64(
        corrected,
        _mm256_and_si256(cmplt_epu64(difference, fix), epsilon),
    )
}

#[inline]
#[target_feature(enable = "avx2")]
fn neg_impl(a: __m256i) -> __m256i {
    sub_impl(_mm256_setzero_si256(), a)
}

#[inline]
#[target_feature(enable = "avx2")]
fn mul_impl(a: __m256i, b: __m256i) -> __m256i {
    let (lo, hi) = mul_wide_epu64(a, b);
    let high_limb = _mm256_srli_epi64::<32>(hi);
    let low_limb = _mm256_and_si256(hi, _mm256_set1_epi64x(i64::from(u32::MAX)));
    let folded = _mm256_sub_epi64(_mm256_slli_epi64::<32>(low_limb), low_limb);
    add_impl(sub_impl(lo, high_limb), folded)
}

#[inline]
#[target_feature(enable = "avx2")]
fn halve_impl(a: __m256i) -> __m256i {
    let parity = _mm256_and_si256(a, _mm256_set1_epi64x(1));
    let odd = _mm256_cmpgt_epi64(parity, _mm256_setzero_si256());
    let correction = _mm256_and_si256(odd, _mm256_set1_epi64x((MODULUS / 2 + 1) as i64));
    _mm256_add_epi64(_mm256_srli_epi64::<1>(a), correction)
}

#[target_feature(enable = "avx2")]
fn interleave_impl(a: __m256i, b: __m256i, block: usize) -> (__m256i, __m256i) {
    match block {
        1 => (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b)),
        2 => {
            let t = _mm256_permute2x128_si256::<0x21>(a, b);
            (
                _mm256_blend_epi32::<0xf0>(a, t),
                _mm256_blend_epi32::<0xf0>(t, b),
            )
        }
        4 => (a, b),
        _ => panic!("unsupported block length"),
    }
}

include!("packed_ops.rs");

#[cfg(test)]
include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed_extensions.rs");
