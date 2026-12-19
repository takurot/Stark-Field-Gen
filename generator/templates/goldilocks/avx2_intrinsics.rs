use core::arch::x86_64::*;

#[inline]
#[target_feature(enable = "avx2")]
pub(super) fn cmplt_epu64(a: __m256i, b: __m256i) -> __m256i {
    let sign = _mm256_set1_epi64x(i64::MIN);
    _mm256_cmpgt_epi64(_mm256_xor_si256(b, sign), _mm256_xor_si256(a, sign))
}

#[inline]
#[target_feature(enable = "avx2")]
pub(super) fn mul_wide_epu64(a: __m256i, b: __m256i) -> (__m256i, __m256i) {
    let upper_a = _mm256_srli_epi64::<32>(a);
    let upper_b = _mm256_srli_epi64::<32>(b);
    let ll = _mm256_mul_epu32(a, b);
    let lh = _mm256_mul_epu32(a, upper_b);
    let hl = _mm256_mul_epu32(upper_a, b);
    let hh = _mm256_mul_epu32(upper_a, upper_b);
    let mask = _mm256_set1_epi64x(0xffff_ffff);
    let middle = _mm256_add_epi64(
        _mm256_srli_epi64::<32>(ll),
        _mm256_add_epi64(_mm256_and_si256(lh, mask), _mm256_and_si256(hl, mask)),
    );
    let low = _mm256_add_epi64(_mm256_and_si256(ll, mask), _mm256_slli_epi64::<32>(middle));
    let high = _mm256_add_epi64(
        hh,
        _mm256_add_epi64(
            _mm256_srli_epi64::<32>(lh),
            _mm256_add_epi64(_mm256_srli_epi64::<32>(hl), _mm256_srli_epi64::<32>(middle)),
        ),
    );
    (low, high)
}
