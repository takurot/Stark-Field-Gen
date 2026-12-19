include!("avx512_common.rs");

#[inline]
#[target_feature(enable = "avx512f")]
fn duplicate_high_words(a: __m512i) -> __m512i {
    _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a)))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn mul_impl(a: __m512i, b: __m512i) -> __m512i {
    let even = _mm512_mul_epu32(a, b);
    // Shifting the input by 31 leaves twice each odd lane in the active product words.
    let odd_twice = _mm512_mul_epu32(_mm512_srli_epi64::<31>(a), duplicate_high_words(b));
    let low = _mm512_mask_blend_epi32(0xaaaa, even, _mm512_slli_epi64::<31>(odd_twice));
    let high = _mm512_mask_blend_epi32(0xaaaa, _mm512_srli_epi64::<31>(even), odd_twice);
    add_impl(_mm512_and_epi32(low, splat(MODULUS)), high)
}

include!("packed_ops.rs");

include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
