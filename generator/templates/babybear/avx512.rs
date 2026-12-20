include!("avx512_common.rs");

#[inline]
#[target_feature(enable = "avx512f")]
fn duplicate_high_words(a: __m512i) -> __m512i {
    _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a)))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn interleave_high_words(even: __m512i, mut odd: __m512i) -> __m512i {
    // Use a masked high-word duplicate instead of a two-source permutation.
    // SAFETY: AVX-512F provides vmovshdup. The initialized destination keeps
    // its odd lanes while the mask selects the even lanes to overwrite.
    unsafe {
        core::arch::asm!(
            "vmovshdup {odd}{{{even_lanes}}}, {even}",
            odd = inout(zmm_reg) odd,
            even_lanes = in(kreg) 0x5555u16,
            even = in(zmm_reg) even,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    odd
}

#[inline]
#[target_feature(enable = "avx512f")]
fn modulus_multiple(product: __m512i) -> __m512i {
    let mut quotient = _mm512_mul_epu32(product, splat(MU));
    // Keep the second multiply on the widening 32-bit instruction. Only the
    // low word of each quotient is used in forming its modulus multiple.
    // SAFETY: The empty assembly preserves the initialized vector and all flags.
    unsafe {
        core::arch::asm!(
            "/* {quotient} */",
            quotient = inout(zmm_reg) quotient,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    _mm512_mul_epu32(quotient, splat(MODULUS))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn mul_impl(a: __m512i, b: __m512i) -> __m512i {
    let even = _mm512_mul_epu32(a, b);
    let odd = _mm512_mul_epu32(duplicate_high_words(a), duplicate_high_words(b));
    let product = interleave_high_words(even, odd);
    let multiple = interleave_high_words(modulus_multiple(even), modulus_multiple(odd));
    let underflow = _mm512_cmplt_epu32_mask(product, multiple);
    let difference = _mm512_sub_epi32(product, multiple);
    let mut reduced = _mm512_mask_add_epi32(difference, underflow, difference, splat(MODULUS));
    // Keep the reduction independent of a caller's accumulator. Reassociating
    // its subtraction and correction into that accumulator lengthens each step.
    // SAFETY: The empty assembly preserves the initialized vector and all flags.
    unsafe {
        core::arch::asm!(
            "/* {reduced} */",
            reduced = inout(zmm_reg) reduced,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    reduced
}

include!("packed_ops.rs");
include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
