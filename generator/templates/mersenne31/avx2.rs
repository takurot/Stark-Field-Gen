use core::arch::x86_64::*;

use super::PackedAvx2 as Packed;
use crate::MODULUS;

#[inline]
#[target_feature(enable = "avx2")]
fn splat(value: u32) -> __m256i {
    // SAFETY: A lane array and __m256i both contain exactly 256 initialized bits.
    unsafe { core::mem::transmute([value; 8]) }
}

#[inline]
#[target_feature(enable = "avx2")]
fn add_impl(a: __m256i, b: __m256i) -> __m256i {
    let sum = _mm256_add_epi32(a, b);
    _mm256_min_epu32(sum, _mm256_sub_epi32(sum, splat(MODULUS)))
}

#[inline]
#[target_feature(enable = "avx2")]
fn canonicalize(t: __m256i) -> __m256i {
    _mm256_min_epu32(t, _mm256_add_epi32(t, splat(MODULUS)))
}

#[inline]
#[target_feature(enable = "avx2")]
fn sub_impl(a: __m256i, b: __m256i) -> __m256i {
    canonicalize(_mm256_sub_epi32(a, b))
}

#[inline]
#[target_feature(enable = "avx2")]
fn neg_impl(a: __m256i) -> __m256i {
    _mm256_sign_epi32(_mm256_sub_epi32(splat(MODULUS), a), a)
}

#[inline]
#[target_feature(enable = "avx2")]
fn halve_impl(a: __m256i) -> __m256i {
    let parity = _mm256_and_si256(a, splat(1));
    let correction = _mm256_sign_epi32(splat(MODULUS.div_ceil(2)), parity);
    _mm256_add_epi32(_mm256_srli_epi32::<1>(a), correction)
}

#[inline]
#[target_feature(enable = "avx2")]
fn duplicate_high_words(a: __m256i) -> __m256i {
    _mm256_castps_si256(_mm256_movehdup_ps(_mm256_castsi256_ps(a)))
}

#[inline]
#[target_feature(enable = "avx2")]
fn mul_impl(a: __m256i, b: __m256i) -> __m256i {
    let even = _mm256_mul_epu32(a, b);
    // Shifting the input by 31 leaves twice each odd lane in the active product words.
    let odd_twice = _mm256_mul_epu32(_mm256_srli_epi64::<31>(a), duplicate_high_words(b));
    let low = _mm256_blend_epi32::<0xaa>(even, _mm256_slli_epi64::<31>(odd_twice));
    let high = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<31>(even), odd_twice);
    add_impl(_mm256_and_si256(low, splat(MODULUS)), high)
}

#[inline]
#[target_feature(enable = "avx2")]
fn interleave_impl(a: __m256i, b: __m256i, block: usize) -> (__m256i, __m256i) {
    match block {
        1 => (
            _mm256_blend_epi32::<0xaa>(a, _mm256_slli_epi64::<32>(b)),
            _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(a), b),
        ),
        2 => (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b)),
        4 => {
            let t = _mm256_permute2x128_si256::<0x21>(a, b);
            (
                _mm256_blend_epi32::<0xf0>(a, t),
                _mm256_blend_epi32::<0xf0>(t, b),
            )
        }
        8 => (a, b),
        _ => panic!("unsupported block length"),
    }
}

include!("packed_ops.rs");

include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
