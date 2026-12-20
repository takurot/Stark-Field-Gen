#![deny(unsafe_op_in_unsafe_fn)]

use std::arch::x86_64::*;
use std::io::{self, BufRead};
use std::mem::transmute;

type Lanes = [u32; 16];

const OPS: &[&str] = &[
    "add_epi32",
    "sub_epi32",
    "and_epi32",
    "min_epu32",
    "srli_epi32_1",
    "add_epi64",
    "sub_epi64",
    "and_epi64",
    "mullo_epi64",
    "srli_epi64_1",
    "srli_epi64_31",
    "srli_epi64_32",
    "srli_epi64_33",
    "slli_epi64_31",
    "slli_epi64_32",
    "slli_epi64_33",
    "mul_epu32",
    "mul_epi32",
    "movehdup_ps",
    "mask_movehdup_ps",
    "mask_moveldup_ps",
    "mask_blend_epi32",
    "mask_add_epi32",
    "mask_sub_epi32",
    "mask_add_epi64",
    "mask_sub_epi64",
    "cmplt_epu32_mask",
    "cmplt_epu64_mask",
    "cmpge_epu64_mask",
    "test_epi32_mask",
    "test_epi64_mask",
    "permutex2var_epi32",
    "permutex2var_epi64",
];

#[target_feature(enable = "avx512f,avx512dq")]
fn execute(op: &str, a: Lanes, b: Lanes, c: Lanes, mask: u16) -> Lanes {
    // SAFETY: Each array and register consists of exactly 512 initialized bits.
    let (a, b, c) = unsafe {
        (
            transmute::<Lanes, __m512i>(a),
            transmute::<Lanes, __m512i>(b),
            transmute::<Lanes, __m512i>(c),
        )
    };
    let mask_words = |value| {
        let mut words = [0; 16];
        words[0] = value;
        words
    };
    let out = match op {
        "add_epi32" => _mm512_add_epi32(a, b),
        "sub_epi32" => _mm512_sub_epi32(a, b),
        "and_epi32" | "and_epi64" => _mm512_and_si512(a, b),
        "min_epu32" => _mm512_min_epu32(a, b),
        "srli_epi32_1" => _mm512_srli_epi32::<1>(a),
        "add_epi64" => _mm512_add_epi64(a, b),
        "sub_epi64" => _mm512_sub_epi64(a, b),
        "mullo_epi64" => _mm512_mullo_epi64(a, b),
        "srli_epi64_1" => _mm512_srli_epi64::<1>(a),
        "srli_epi64_31" => _mm512_srli_epi64::<31>(a),
        "srli_epi64_32" => _mm512_srli_epi64::<32>(a),
        "srli_epi64_33" => _mm512_srli_epi64::<33>(a),
        "slli_epi64_31" => _mm512_slli_epi64::<31>(a),
        "slli_epi64_32" => _mm512_slli_epi64::<32>(a),
        "slli_epi64_33" => _mm512_slli_epi64::<33>(a),
        "mul_epu32" => _mm512_mul_epu32(a, b),
        "mul_epi32" => _mm512_mul_epi32(a, b),
        "movehdup_ps" => _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a))),
        "mask_movehdup_ps" => _mm512_castps_si512(_mm512_mask_movehdup_ps(
            _mm512_castsi512_ps(a),
            mask,
            _mm512_castsi512_ps(b),
        )),
        "mask_moveldup_ps" => _mm512_castps_si512(_mm512_mask_moveldup_ps(
            _mm512_castsi512_ps(a),
            mask,
            _mm512_castsi512_ps(b),
        )),
        "mask_blend_epi32" => _mm512_mask_blend_epi32(mask, a, b),
        "mask_add_epi32" => _mm512_mask_add_epi32(c, mask, a, b),
        "mask_sub_epi32" => _mm512_mask_sub_epi32(c, mask, a, b),
        "mask_add_epi64" => _mm512_mask_add_epi64(c, mask as u8, a, b),
        "mask_sub_epi64" => _mm512_mask_sub_epi64(c, mask as u8, a, b),
        "cmplt_epu32_mask" => return mask_words(u32::from(_mm512_cmplt_epu32_mask(a, b))),
        "cmplt_epu64_mask" => return mask_words(u32::from(_mm512_cmplt_epu64_mask(a, b))),
        "cmpge_epu64_mask" => return mask_words(u32::from(_mm512_cmpge_epu64_mask(a, b))),
        "test_epi32_mask" => return mask_words(u32::from(_mm512_test_epi32_mask(a, b))),
        "test_epi64_mask" => return mask_words(u32::from(_mm512_test_epi64_mask(a, b))),
        "permutex2var_epi32" => _mm512_permutex2var_epi32(a, c, b),
        "permutex2var_epi64" => _mm512_permutex2var_epi64(a, c, b),
        _ => panic!("unknown operation {op}"),
    };
    // SAFETY: The result contains 512 initialized bits, all valid as u32 words.
    unsafe { transmute::<__m512i, Lanes>(out) }
}

fn lanes(csv: &str) -> Lanes {
    let words: Vec<u32> = csv.split(',').map(|word| word.parse().unwrap()).collect();
    words.try_into().expect("sixteen u32 lanes")
}

fn main() {
    assert!(
        is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512dq"),
        "AVX-512F and AVX-512DQ are required"
    );
    let mut cases = [0; OPS.len()];
    for line in io::stdin().lock().lines() {
        let line = line.expect("read Lean reference row");
        let columns: Vec<_> = line.split('\t').collect();
        let [op, a, b, c, mask, expected] = columns[..] else {
            panic!("malformed Lean reference row {line:?}");
        };
        let index = OPS
            .iter()
            .position(|&candidate| candidate == op)
            .expect("known operation");
        let mask = mask.parse().expect("a u16 mask");
        // SAFETY: Runtime feature detection above checked the required target features.
        let actual = unsafe { execute(op, lanes(a), lanes(b), lanes(c), mask) };
        assert_eq!(
            actual,
            lanes(expected),
            "{op} case {}: {line}",
            cases[index]
        );
        cases[index] += 1;
    }
    for (op, count) in OPS.iter().zip(cases) {
        assert_eq!(count, 2 * 25 + 256, "{op} case count");
    }
    println!("{}", cases.iter().sum::<usize>());
}
