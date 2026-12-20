use core::arch::aarch64::*;

use super::PackedNeon as Packed;
use crate::MODULUS;

#[inline]
#[target_feature(enable = "neon")]
fn add_impl(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    let epsilon = vdupq_n_u64(u64::from(u32::MAX));
    let sum = vaddq_u64(a, b);
    let fix = vandq_u64(vcltq_u64(sum, a), epsilon);
    let corrected = vaddq_u64(sum, fix);
    vaddq_u64(corrected, vandq_u64(vcltq_u64(corrected, sum), epsilon))
}

#[inline]
#[target_feature(enable = "neon")]
fn sub_impl(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    let epsilon = vdupq_n_u64(u64::from(u32::MAX));
    let diff = vsubq_u64(a, b);
    let fix = vandq_u64(vcltq_u64(a, b), epsilon);
    let corrected = vsubq_u64(diff, fix);
    vsubq_u64(corrected, vandq_u64(vcltq_u64(diff, fix), epsilon))
}

#[inline]
#[target_feature(enable = "neon")]
fn neg_impl(a: uint64x2_t) -> uint64x2_t {
    sub_impl(vdupq_n_u64(0), a)
}

#[inline]
#[target_feature(enable = "neon")]
fn wide_product(a: uint64x2_t, b: uint64x2_t) -> (uint64x2_t, uint64x2_t) {
    let low_mask = vdupq_n_u64(u64::from(u32::MAX));
    let al = vmovn_u64(a);
    let bl = vmovn_u64(b);
    let ah = vmovn_u64(vshrq_n_u64::<32>(a));
    let bh = vmovn_u64(vshrq_n_u64::<32>(b));
    let ll = vmull_u32(al, bl);
    let lh = vmull_u32(al, bh);
    let hl = vmull_u32(ah, bl);
    let hh = vmull_u32(ah, bh);
    let middle = vaddq_u64(
        vshrq_n_u64::<32>(ll),
        vaddq_u64(vandq_u64(lh, low_mask), vandq_u64(hl, low_mask)),
    );
    let low = vaddq_u64(vandq_u64(ll, low_mask), vshlq_n_u64::<32>(middle));
    let high = vaddq_u64(
        hh,
        vaddq_u64(
            vshrq_n_u64::<32>(lh),
            vaddq_u64(vshrq_n_u64::<32>(hl), vshrq_n_u64::<32>(middle)),
        ),
    );
    (low, high)
}

#[inline]
#[target_feature(enable = "neon")]
fn mul_impl(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    let (low, high) = wide_product(a, b);
    let high_limb = vshrq_n_u64::<32>(high);
    let low_limb = vandq_u64(high, vdupq_n_u64(u64::from(u32::MAX)));
    let folded = vsubq_u64(vshlq_n_u64::<32>(low_limb), low_limb);
    add_impl(sub_impl(low, high_limb), folded)
}

#[inline]
#[target_feature(enable = "neon")]
fn square_impl(a: uint64x2_t) -> uint64x2_t {
    mul_impl(a, a)
}

#[inline]
#[target_feature(enable = "neon")]
fn halve_impl(a: uint64x2_t) -> uint64x2_t {
    let odd = vtstq_u64(a, vdupq_n_u64(1));
    let fix = vandq_u64(odd, vdupq_n_u64(MODULUS / 2 + 1));
    vaddq_u64(vshrq_n_u64::<1>(a), fix)
}

#[target_feature(enable = "neon")]
fn interleave_impl(a: uint64x2_t, b: uint64x2_t, block: usize) -> (uint64x2_t, uint64x2_t) {
    match block {
        1 => (vtrn1q_u64(a, b), vtrn2q_u64(a, b)),
        2 => (a, b),
        _ => panic!("unsupported block length"),
    }
}

include!("packed_ops.rs");

#[cfg(test)]
include!("packed_tests.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
