include!("avx512_common.rs");

#[inline]
#[target_feature(enable = "avx512f")]
fn duplicate_high_words(a: __m512i) -> __m512i {
    _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a)))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn mul_impl(a: __m512i, b: __m512i) -> __m512i {
    // Both sets of products are doubled, so bit 31 of each product becomes a word boundary.
    let even = _mm512_mul_epu32(_mm512_add_epi32(a, a), b);
    let odd = _mm512_mul_epu32(_mm512_srli_epi64::<31>(a), duplicate_high_words(b));
    let low = _mm512_castps_si512(_mm512_mask_moveldup_ps(
        _mm512_castsi512_ps(even),
        0xaaaa,
        _mm512_castsi512_ps(odd),
    ));
    let high = _mm512_castps_si512(_mm512_mask_movehdup_ps(
        _mm512_castsi512_ps(odd),
        0x5555,
        _mm512_castsi512_ps(even),
    ));
    add_impl(_mm512_srli_epi32::<1>(low), high)
}

include!("packed_ops.rs");

include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
