include!("avx512_common.rs");

#[inline]
#[target_feature(enable = "avx512f")]
fn even_product(a: __m512i, b: __m512i) -> __m512i {
    let product = _mm512_mul_epu32(a, b);
    let q = _mm512_mul_epu32(product, splat(MU));
    let qp = _mm512_mul_epu32(q, splat(MODULUS));
    _mm512_sub_epi32(product, qp)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn duplicate_high_words(a: __m512i) -> __m512i {
    _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a)))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn mul_impl(a: __m512i, b: __m512i) -> __m512i {
    let even = duplicate_high_words(even_product(a, b));
    let odd = even_product(duplicate_high_words(a), duplicate_high_words(b));
    canonicalize(_mm512_mask_blend_epi32(0xaaaa, even, odd))
}

include!("packed_ops.rs");
include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
