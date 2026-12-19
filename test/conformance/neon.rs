#![deny(unsafe_op_in_unsafe_fn)]

mod interleave;

use std::arch::aarch64::*;
use std::collections::BTreeMap;
use std::io::{self, BufRead};

type Lanes = [u32; 4];

fn lanes<T: std::str::FromStr<Err: std::fmt::Debug>, const WIDTH: usize>(s: &str) -> [T; WIDTH] {
    let mut words = s.split(',');
    let a = std::array::from_fn(|_| words.next().unwrap().parse().unwrap());
    assert!(words.next().is_none(), "too many lanes in {s:?}");
    a
}

#[target_feature(enable = "neon")]
fn execute(op: &str, a: &str, b: &str, c: &str) -> Lanes {
    let a = if op == "vdupq_n_u32" {
        [a.parse().unwrap(); 4]
    } else {
        lanes(a)
    };
    let b = if b.is_empty() { [0; 4] } else { lanes(b) };
    let c = if c.is_empty() { [0; 4] } else { lanes(c) };

    execute_lanes(op, a, b, c)
}

#[target_feature(enable = "neon")]
fn execute_lanes(op: &str, a: Lanes, b: Lanes, c: Lanes) -> Lanes {
    // SAFETY: Each pointer addresses a live four-word array with enough space for a vector.
    unsafe {
        let x = vld1q_u32(a.as_ptr());
        let y = vld1q_u32(b.as_ptr());
        let xs = vreinterpretq_s32_u32(x);
        let ys = vreinterpretq_s32_u32(y);
        let result = match op {
            "vaddq_u32" => vaddq_u32(x, y),
            "vsubq_u32" => vsubq_u32(x, y),
            "vminq_u32" => vminq_u32(x, y),
            "vmulq_s32" => vreinterpretq_u32_s32(vmulq_s32(xs, ys)),
            "vqdmulhq_s32" => vreinterpretq_u32_s32(vqdmulhq_s32(xs, ys)),
            "vhsubq_s32" => vreinterpretq_u32_s32(vhsubq_s32(xs, ys)),
            "vcltq_s32" => vcltq_s32(xs, ys),
            "vmlsq_u32" => vmlsq_u32(x, y, vld1q_u32(c.as_ptr())),
            "vceqzq_u32" => vceqzq_u32(x),
            "vbicq_u32" => vbicq_u32(x, y),
            "vtstq_u32" => vtstq_u32(x, y),
            "vandq_u32" => vandq_u32(x, y),
            "vhaddq_u32" => vhaddq_u32(x, y),
            "vdupq_n_u32" => vdupq_n_u32(a[0]),
            "vtrn1q_u32" => vtrn1q_u32(x, y),
            "vtrn2q_u32" => vtrn2q_u32(x, y),
            "vtrn1q_u64" => vreinterpretq_u32_u64(vtrn1q_u64(
                vreinterpretq_u64_u32(x),
                vreinterpretq_u64_u32(y),
            )),
            "vtrn2q_u64" => vreinterpretq_u32_u64(vtrn2q_u64(
                vreinterpretq_u64_u32(x),
                vreinterpretq_u64_u32(y),
            )),
            _ => panic!("unknown instruction {op:?}"),
        };
        let mut actual = [0; 4];
        vst1q_u32(actual.as_mut_ptr(), result);
        actual
    }
}

#[target_feature(enable = "neon")]
fn interleave(a: Lanes, b: Lanes, block: usize) -> (Lanes, Lanes) {
    let apply = |op| execute_lanes(op, a, b, [0; 4]);
    match block {
        1 => (apply("vtrn1q_u32"), apply("vtrn2q_u32")),
        2 => (apply("vtrn1q_u64"), apply("vtrn2q_u64")),
        4 => (a, b),
        _ => panic!("unsupported block length"),
    }
}

#[target_feature(enable = "neon")]
fn execute_wide(op: &str, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
    // SAFETY: Each array supplies two writable or readable u64 words.
    unsafe {
        let a = vld1q_u64(a.as_ptr());
        let b = vld1q_u64(b.as_ptr());
        let result = match op {
            "vdupq_n_u64" => vdupq_n_u64(vgetq_lane_u64::<0>(a)),
            "vaddq_u64" => vaddq_u64(a, b),
            "vsubq_u64" => vsubq_u64(a, b),
            "vandq_u64" => vandq_u64(a, b),
            "vcltq_u64" => vcltq_u64(a, b),
            "vtstq_u64" => vtstq_u64(a, b),
            "vshrq_n_u64_1" => vshrq_n_u64::<1>(a),
            "vshrq_n_u64_32" => vshrq_n_u64::<32>(a),
            "vshlq_n_u64_32" => vshlq_n_u64::<32>(a),
            "vmovn_u64" => {
                let narrowed = vmovn_u64(a);
                return [
                    u64::from(vget_lane_u32::<0>(narrowed)),
                    u64::from(vget_lane_u32::<1>(narrowed)),
                ];
            }
            "vmull_u32" => vmull_u32(vmovn_u64(a), vmovn_u64(b)),
            "vtrn1q_words64" => vtrn1q_u64(a, b),
            "vtrn2q_words64" => vtrn2q_u64(a, b),
            _ => panic!("unknown wide instruction {op:?}"),
        };
        let mut words = [0; 2];
        vst1q_u64(words.as_mut_ptr(), result);
        words
    }
}

fn main() {
    assert!(
        std::arch::is_aarch64_feature_detected!("neon"),
        "NEON required"
    );
    interleave::check(|a, b, block| {
        // SAFETY: Runtime detection above confirmed NEON.
        unsafe { interleave(a, b, block) }
    });
    let mut coverage = BTreeMap::new();
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        let [op, a, b, c, expected] = fields.as_slice() else {
            panic!("wrong field count on row {}", i + 1);
        };
        let arity = match *op {
            "vceqzq_u32" | "vdupq_n_u32" | "vshrq_n_u64_1" | "vshrq_n_u64_32"
            | "vshlq_n_u64_32" | "vmovn_u64" | "vdupq_n_u64" => 1,
            "vmlsq_u32" => 3,
            _ => 2,
        };
        assert_eq!(!b.is_empty(), arity >= 2, "invalid rhs on row {}", i + 1);
        assert_eq!(
            !c.is_empty(),
            arity == 3,
            "invalid third operand on row {}",
            i + 1
        );

        let wide = matches!(
            *op,
            "vaddq_u64"
                | "vsubq_u64"
                | "vandq_u64"
                | "vcltq_u64"
                | "vtstq_u64"
                | "vshrq_n_u64_1"
                | "vshrq_n_u64_32"
                | "vshlq_n_u64_32"
                | "vmovn_u64"
                | "vdupq_n_u64"
                | "vmull_u32"
                | "vtrn1q_words64"
                | "vtrn2q_words64"
        );
        if wide {
            let rhs = if b.is_empty() { [0; 2] } else { lanes(b) };
            // SAFETY: Runtime feature detection confirmed NEON.
            let actual = unsafe { execute_wide(op, lanes(a), rhs) };
            assert_eq!(
                actual,
                lanes(expected),
                "NEON mismatch on row {} ({op})",
                i + 1
            );
        } else {
            // SAFETY: Runtime feature detection confirmed NEON.
            let actual = unsafe { execute(op, a, b, c) };
            assert_eq!(
                actual,
                lanes(expected),
                "NEON mismatch on row {} ({op})",
                i + 1
            );
        }
        *coverage.entry((*op).to_owned()).or_insert(0usize) += 1;
    }
    assert_eq!(coverage.len(), 31, "incomplete instruction coverage");
    assert!(
        coverage.values().all(|&count| count == 8 * 8 + 256),
        "incomplete vector coverage"
    );
    println!("{}", coverage.values().sum::<usize>());
}
