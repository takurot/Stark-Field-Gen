use core::arch::x86_64::*;

use super::PackedAvx512 as Packed;
use crate::MODULUS;

#[inline]
#[target_feature(enable = "avx512f")]
fn canonicalize(a: __m512i, modulus: __m512i) -> __m512i {
    _mm512_mask_sub_epi64(a, _mm512_cmpge_epu64_mask(a, modulus), a, modulus)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn add_impl(a: __m512i, b: __m512i) -> __m512i {
    let modulus = _mm512_set1_epi64(MODULUS as i64);
    let canonical = canonicalize(b, modulus);
    let sum = _mm512_add_epi64(a, canonical);
    _mm512_mask_sub_epi64(sum, _mm512_cmplt_epu64_mask(sum, a), sum, modulus)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn add_once(a: __m512i, b: __m512i, epsilon: __m512i) -> __m512i {
    let sum = _mm512_add_epi64(a, b);
    _mm512_mask_add_epi64(sum, _mm512_cmplt_epu64_mask(sum, a), sum, epsilon)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn sub_impl(a: __m512i, b: __m512i) -> __m512i {
    let epsilon = _mm512_set1_epi64(i64::from(u32::MAX));
    let canonical = canonicalize(b, _mm512_set1_epi64(MODULUS as i64));
    let difference = _mm512_sub_epi64(a, canonical);
    _mm512_mask_sub_epi64(
        difference,
        _mm512_cmplt_epu64_mask(a, canonical),
        difference,
        epsilon,
    )
}

#[inline]
#[target_feature(enable = "avx512f")]
fn neg_impl(a: __m512i) -> __m512i {
    sub_impl(_mm512_setzero_si512(), a)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn wide_product(a: __m512i, b: __m512i) -> (__m512i, __m512i) {
    let low_mask = _mm512_set1_epi64(i64::from(u32::MAX));
    let ah = _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a)));
    let bh = _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(b)));
    let ll = _mm512_mul_epu32(a, b);
    let lh = _mm512_mul_epu32(a, bh);
    let hl = _mm512_mul_epu32(ah, b);
    let hh = _mm512_mul_epu32(ah, bh);
    let lower_cross = _mm512_add_epi64(hl, _mm512_srli_epi64::<32>(ll));
    let upper_cross = _mm512_add_epi64(lh, _mm512_and_epi64(lower_cross, low_mask));
    let low = _mm512_add_epi64(
        _mm512_and_epi64(ll, low_mask),
        _mm512_slli_epi64::<32>(upper_cross),
    );
    let high = _mm512_add_epi64(
        _mm512_add_epi64(hh, _mm512_srli_epi64::<32>(lower_cross)),
        _mm512_srli_epi64::<32>(upper_cross),
    );
    (low, high)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn mul_impl(a: __m512i, b: __m512i) -> __m512i {
    let (lo, hi) = wide_product(a, b);
    reduce_product(lo, hi)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn square_impl(a: __m512i) -> __m512i {
    let upper = _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a)));
    let ll = _mm512_mul_epu32(a, a);
    let cross = _mm512_mul_epu32(a, upper);
    let hh = _mm512_mul_epu32(upper, upper);
    let middle = _mm512_add_epi64(cross, _mm512_srli_epi64::<33>(ll));
    let lo = _mm512_add_epi64(ll, _mm512_slli_epi64::<33>(cross));
    let hi = _mm512_add_epi64(hh, _mm512_srli_epi64::<31>(middle));
    reduce_product(lo, hi)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn reduce_product(lo: __m512i, hi: __m512i) -> __m512i {
    let epsilon = _mm512_set1_epi64(i64::from(u32::MAX));
    let high_limb = _mm512_srli_epi64::<32>(hi);
    let difference = _mm512_sub_epi64(lo, high_limb);
    let borrow = _mm512_cmplt_epu64_mask(lo, high_limb);
    let reduced = _mm512_mask_sub_epi64(difference, borrow, difference, epsilon);
    let folded = _mm512_mul_epu32(hi, epsilon);
    add_once(reduced, folded, epsilon)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn halve_impl(a: __m512i) -> __m512i {
    let half = _mm512_srli_epi64::<1>(a);
    let odd = _mm512_test_epi64_mask(a, _mm512_set1_epi64(1));
    _mm512_mask_add_epi64(half, odd, half, _mm512_set1_epi64((MODULUS / 2 + 1) as i64))
}

const fn interleave_indices(block: usize, second: bool) -> [u64; 8] {
    let mut output = [0; 8];
    let mut lane = 0;
    while lane < output.len() {
        let block_index = lane / block;
        let source_lane = (2 * (block_index / 2) + second as usize) * block + lane % block;
        let input_offset = if block_index % 2 == 0 { 0 } else { 8 };
        output[lane] = (input_offset + source_lane) as u64;
        lane += 1;
    }
    output
}

#[inline]
#[target_feature(enable = "avx512f")]
fn interleave_block<const BLOCK: usize>(a: __m512i, b: __m512i) -> (__m512i, __m512i) {
    const { assert!(BLOCK == 1 || BLOCK == 2 || BLOCK == 4) }
    // SAFETY: Both index arrays and __m512i contain exactly 512 initialized bits.
    let first = unsafe { core::mem::transmute(const { interleave_indices(BLOCK, false) }) };
    let second = unsafe { core::mem::transmute(const { interleave_indices(BLOCK, true) }) };
    (
        _mm512_permutex2var_epi64(a, first, b),
        _mm512_permutex2var_epi64(a, second, b),
    )
}

#[target_feature(enable = "avx512f")]
fn interleave_impl(a: __m512i, b: __m512i, block: usize) -> (__m512i, __m512i) {
    match block {
        1 => interleave_block::<1>(a, b),
        2 => interleave_block::<2>(a, b),
        4 => interleave_block::<4>(a, b),
        8 => (a, b),
        _ => panic!("unsupported block length"),
    }
}

include!("packed_ops.rs");

#[cfg(test)]
include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
