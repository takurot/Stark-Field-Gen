use core::arch::x86_64::*;

use super::PackedAvx512 as Packed;
use crate::MODULUS;

#[inline]
#[target_feature(enable = "avx512f")]
fn splat(value: u32) -> __m512i {
    // SAFETY: A lane array and __m512i both contain exactly 512 initialized bits.
    unsafe { core::mem::transmute([value; 16]) }
}

#[inline]
#[target_feature(enable = "avx512f")]
fn add_impl(a: __m512i, b: __m512i) -> __m512i {
    let sum = _mm512_add_epi32(a, b);
    _mm512_min_epu32(sum, _mm512_sub_epi32(sum, splat(MODULUS)))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn canonicalize(t: __m512i) -> __m512i {
    _mm512_min_epu32(t, _mm512_add_epi32(t, splat(MODULUS)))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn sub_impl(a: __m512i, b: __m512i) -> __m512i {
    canonicalize(_mm512_sub_epi32(a, b))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn neg_impl(a: __m512i) -> __m512i {
    _mm512_mask_sub_epi32(splat(0), _mm512_test_epi32_mask(a, a), splat(MODULUS), a)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn halve_impl(a: __m512i) -> __m512i {
    let half = _mm512_srli_epi32::<1>(a);
    _mm512_mask_add_epi32(
        half,
        _mm512_test_epi32_mask(a, splat(1)),
        half,
        splat(MODULUS.div_ceil(2)),
    )
}

const fn interleave_indices(block: usize, second: bool) -> [u32; 16] {
    let mut output = [0; 16];
    let mut lane = 0;
    while lane < output.len() {
        let block_index = lane / block;
        let source_lane = (block_index / 2 * 2 + second as usize) * block + lane % block;
        let input_offset = if block_index % 2 == 0 { 0 } else { 16 };
        output[lane] = (input_offset + source_lane) as u32;
        lane += 1;
    }
    output
}

#[inline]
#[target_feature(enable = "avx512f")]
fn interleave_block<const BLOCK: usize>(a: __m512i, b: __m512i) -> (__m512i, __m512i) {
    const { assert!(BLOCK == 1 || BLOCK == 2 || BLOCK == 4 || BLOCK == 8) }
    // SAFETY: Each index array supplies exactly 512 initialized bits.
    let first = unsafe { core::mem::transmute(const { interleave_indices(BLOCK, false) }) };
    let second = unsafe { core::mem::transmute(const { interleave_indices(BLOCK, true) }) };
    (
        _mm512_permutex2var_epi32(a, first, b),
        _mm512_permutex2var_epi32(a, second, b),
    )
}

#[inline]
#[target_feature(enable = "avx512f")]
fn interleave_impl(a: __m512i, b: __m512i, block: usize) -> (__m512i, __m512i) {
    match block {
        1 => interleave_block::<1>(a, b),
        2 => interleave_block::<2>(a, b),
        4 => interleave_block::<4>(a, b),
        8 => interleave_block::<8>(a, b),
        16 => (a, b),
        _ => panic!("unsupported block length"),
    }
}
