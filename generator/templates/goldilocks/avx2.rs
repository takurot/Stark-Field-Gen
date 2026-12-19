use core::arch::x86_64::*;

use super::PackedAvx2 as Packed;
use crate::MODULUS;

mod intrinsics {
    include!("avx2_intrinsics.rs");
}
use self::intrinsics::{cmplt_epu64, mul_wide_epu64};

#[inline]
#[target_feature(enable = "avx2")]
fn canonical_shifted(a: __m256i) -> __m256i {
    let sign = _mm256_set1_epi64x(i64::MIN);
    let threshold = _mm256_set1_epi64x((MODULUS - 1) as i64);
    let epsilon = _mm256_set1_epi64x(i64::from(u32::MAX));
    let shifted = _mm256_xor_si256(a, sign);
    _mm256_add_epi64(
        shifted,
        _mm256_and_si256(cmplt_epu64(threshold, a), epsilon),
    )
}

#[inline]
#[target_feature(enable = "avx2")]
fn add_impl(a: __m256i, b: __m256i) -> __m256i {
    let sign = _mm256_set1_epi64x(i64::MIN);
    let canonical = canonical_shifted(b);
    let sum = _mm256_add_epi64(a, canonical);
    let correction = _mm256_srli_epi64::<32>(_mm256_cmpgt_epi64(canonical, sum));
    _mm256_xor_si256(_mm256_add_epi64(sum, correction), sign)
}

#[inline]
#[target_feature(enable = "avx2")]
fn sub_impl(a: __m256i, b: __m256i) -> __m256i {
    let shifted_a = _mm256_xor_si256(a, _mm256_set1_epi64x(i64::MIN));
    let shifted_b = canonical_shifted(b);
    let difference = _mm256_sub_epi64(shifted_a, shifted_b);
    let correction = _mm256_srli_epi64::<32>(_mm256_cmpgt_epi64(shifted_b, shifted_a));
    _mm256_sub_epi64(difference, correction)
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
    reduce_product(lo, hi)
}

#[inline]
#[target_feature(enable = "avx2")]
fn square_impl(a: __m256i) -> __m256i {
    let upper = _mm256_srli_epi64::<32>(a);
    let ll = _mm256_mul_epu32(a, a);
    let cross = _mm256_mul_epu32(a, upper);
    let hh = _mm256_mul_epu32(upper, upper);
    let middle = _mm256_add_epi64(cross, _mm256_srli_epi64::<33>(ll));
    let lo = _mm256_add_epi64(ll, _mm256_slli_epi64::<33>(cross));
    let hi = _mm256_add_epi64(hh, _mm256_srli_epi64::<31>(middle));
    reduce_product(lo, hi)
}

#[inline]
#[target_feature(enable = "avx2")]
fn reduce_product(lo: __m256i, hi: __m256i) -> __m256i {
    let sign = _mm256_set1_epi64x(i64::MIN);
    let epsilon = _mm256_set1_epi64x(i64::from(u32::MAX));
    let shifted = _mm256_xor_si256(lo, sign);
    let high_limb = _mm256_srli_epi64::<32>(hi);
    let difference = _mm256_sub_epi64(shifted, high_limb);
    let correction = _mm256_srli_epi64::<32>(_mm256_cmpgt_epi64(difference, shifted));
    let reduced = _mm256_sub_epi64(difference, correction);
    let folded = _mm256_mul_epu32(hi, epsilon);
    let total = _mm256_add_epi64(reduced, folded);
    let correction = _mm256_srli_epi64::<32>(_mm256_cmpgt_epi64(reduced, total));
    _mm256_xor_si256(_mm256_add_epi64(total, correction), sign)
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
