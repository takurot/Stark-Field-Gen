#![deny(unsafe_op_in_unsafe_fn)]

use std::arch::x86_64::*;
use std::io::{self, BufRead};
use std::mem::transmute;

type Lanes = [u32; 8];

#[derive(Clone, Copy)]
enum Op {
    AddEpi32,
    SubEpi32,
    AndSi256,
    MinEpu32,
    SignEpi32,
    SrliEpi32,
    SrliEpi64,
    MulEpu32,
    MulEpi32,
    MovehdupPs,
    BlendEpi32,
}

const OPS: &[(&str, Op, bool)] = &[
    ("add_epi32", Op::AddEpi32, true),
    ("sub_epi32", Op::SubEpi32, true),
    ("and_si256", Op::AndSi256, true),
    ("min_epu32", Op::MinEpu32, true),
    ("sign_epi32", Op::SignEpi32, true),
    ("srli_epi32_1", Op::SrliEpi32, false),
    ("srli_epi64_32", Op::SrliEpi64, false),
    ("mul_epu32", Op::MulEpu32, true),
    ("mul_epi32", Op::MulEpi32, true),
    ("movehdup_ps", Op::MovehdupPs, false),
    ("blend_epi32_aa", Op::BlendEpi32, true),
];

#[target_feature(enable = "avx2")]
fn execute(op: Op, a: Lanes, b: Lanes) -> Lanes {
    // SAFETY: These vector and array representations both hold 256 initialized bits.
    let (a, b) = unsafe {
        (
            transmute::<Lanes, __m256i>(a),
            transmute::<Lanes, __m256i>(b),
        )
    };
    let result = match op {
        Op::AddEpi32 => _mm256_add_epi32(a, b),
        Op::SubEpi32 => _mm256_sub_epi32(a, b),
        Op::AndSi256 => _mm256_and_si256(a, b),
        Op::MinEpu32 => _mm256_min_epu32(a, b),
        Op::SignEpi32 => _mm256_sign_epi32(a, b),
        Op::SrliEpi32 => _mm256_srli_epi32::<1>(a),
        Op::SrliEpi64 => _mm256_srli_epi64::<32>(a),
        Op::MulEpu32 => _mm256_mul_epu32(a, b),
        Op::MulEpi32 => _mm256_mul_epi32(a, b),
        Op::MovehdupPs => _mm256_castps_si256(_mm256_movehdup_ps(_mm256_castsi256_ps(a))),
        Op::BlendEpi32 => _mm256_blend_epi32::<0xaa>(a, b),
    };
    // SAFETY: The result contains 256 initialized bits and u32 accepts all bit patterns.
    unsafe { transmute::<__m256i, Lanes>(result) }
}

fn lanes(csv: &str) -> Lanes {
    let words: Vec<u32> = csv.split(',').map(|word| word.parse().unwrap()).collect();
    words.try_into().expect("eight u32 lanes")
}

fn main() {
    assert!(is_x86_feature_detected!("avx2"), "AVX2 is required");
    let mut cases = [0; OPS.len()];
    for line in io::stdin().lock().lines() {
        let line = line.expect("read Lean reference row");
        let columns: Vec<_> = line.split('\t').collect();
        let [name, a, b, "", expected] = columns[..] else {
            panic!("malformed Lean reference row {line:?}");
        };
        let (index, &(_, op, binary)) = OPS
            .iter()
            .enumerate()
            .find(|(_, (candidate, _, _))| *candidate == name)
            .unwrap_or_else(|| panic!("unknown operation {name}"));
        let b = if binary {
            lanes(b)
        } else {
            assert!(b.is_empty(), "{name} takes one operand");
            [0; 8]
        };
        // SAFETY: CPUID and the OS support check passed before entering the loop.
        let actual = unsafe { execute(op, lanes(a), b) };
        assert_eq!(
            actual,
            lanes(expected),
            "{name} case {}: {line}",
            cases[index]
        );
        cases[index] += 1;
    }
    for ((name, _, _), count) in OPS.iter().zip(cases) {
        assert_eq!(count, 25 + 256, "{name} case count");
    }
    println!("{}", cases.iter().sum::<usize>());
}
