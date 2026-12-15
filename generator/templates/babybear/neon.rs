use core::arch::aarch64::*;

use super::PackedNeon as Packed;
use crate::MODULUS;

#[inline]
#[target_feature(enable = "neon")]
fn add_impl(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
    let sum = vaddq_u32(a, b);
    vminq_u32(sum, vsubq_u32(sum, vdupq_n_u32(MODULUS)))
}

#[inline]
#[target_feature(enable = "neon")]
fn sub_impl(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
    let diff = vsubq_u32(a, b);
    vminq_u32(diff, vaddq_u32(diff, vdupq_n_u32(MODULUS)))
}

#[inline]
#[target_feature(enable = "neon")]
fn neg_impl(a: uint32x4_t) -> uint32x4_t {
    vbicq_u32(vsubq_u32(vdupq_n_u32(MODULUS), a), vceqzq_u32(a))
}

#[inline]
#[target_feature(enable = "neon")]
fn halve_impl(a: uint32x4_t) -> uint32x4_t {
    let correction = vandq_u32(vdupq_n_u32(MODULUS), vtstq_u32(a, vdupq_n_u32(1)));
    vhaddq_u32(a, correction)
}

#[inline]
#[target_feature(enable = "neon")]
fn mul_impl(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
    let (a, b) = (vreinterpretq_s32_u32(a), vreinterpretq_s32_u32(b));
    let prime = vdupq_n_u32(MODULUS);
    let q = vmulq_s32(a, vmulq_s32(b, vreinterpretq_s32_u32(vdupq_n_u32(MU))));
    let c_hi = vqdmulhq_s32(a, b);
    let qp_hi = vqdmulhq_s32(q, vreinterpretq_s32_u32(prime));
    let d = vreinterpretq_u32_s32(vhsubq_s32(c_hi, qp_hi));
    let mut correction = vcltq_s32(c_hi, qp_hi);
    // Keep the certified fused multiply-subtract from being split into AND and ADD.
    // SAFETY: This comment emits no instruction, so the tied register retains its value.
    unsafe {
        core::arch::asm!(
            "/* {correction:v} */",
            correction = inout(vreg) correction,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    vmlsq_u32(d, correction, prime)
}

#[inline]
#[target_feature(enable = "neon")]
fn interleave_impl(a: uint32x4_t, b: uint32x4_t, block: usize) -> (uint32x4_t, uint32x4_t) {
    match block {
        1 => (vtrn1q_u32(a, b), vtrn2q_u32(a, b)),
        2 => {
            let (a, b) = (vreinterpretq_u64_u32(a), vreinterpretq_u64_u32(b));
            (
                vreinterpretq_u32_u64(vtrn1q_u64(a, b)),
                vreinterpretq_u32_u64(vtrn2q_u64(a, b)),
            )
        }
        4 => (a, b),
        _ => panic!("unsupported block length"),
    }
}

include!("packed_ops.rs");

#[cfg(feature = "plonky3")]
include!("plonky3_packed.rs");
