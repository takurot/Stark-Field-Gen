#![deny(unsafe_op_in_unsafe_fn)]

mod interleave;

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
    SrliEpi64By31,
    MulEpu32,
    MulEpi32,
    MovehdupPs,
    BlendEpi32Aa,
    BlendEpi32F0,
    SlliEpi64,
    SlliEpi64By31,
    UnpackloEpi64,
    UnpackhiEpi64,
    Permute2x128,
    AddEpi64,
    SubEpi64,
    XorEpi64,
    CmpgtEpi64,
    CmpltEpu64,
    CarryEpu64,
    BorrowEpu64,
    MulWideEpu64Lo,
    MulWideEpu64Hi,
}

const OPS: &[(&str, Op, bool)] = &[
    ("add_epi32", Op::AddEpi32, true),
    ("sub_epi32", Op::SubEpi32, true),
    ("and_si256", Op::AndSi256, true),
    ("min_epu32", Op::MinEpu32, true),
    ("sign_epi32", Op::SignEpi32, true),
    ("srli_epi32_1", Op::SrliEpi32, false),
    ("srli_epi64_31", Op::SrliEpi64By31, false),
    ("srli_epi64_32", Op::SrliEpi64, false),
    ("srli_epi64_32_lanes", Op::SrliEpi64, false),
    ("mul_epu32", Op::MulEpu32, true),
    ("mul_epi32", Op::MulEpi32, true),
    ("movehdup_ps", Op::MovehdupPs, false),
    ("blend_epi32_aa", Op::BlendEpi32Aa, true),
    ("blend_epi32_f0", Op::BlendEpi32F0, true),
    ("slli_epi64_31", Op::SlliEpi64By31, false),
    ("slli_epi64_32", Op::SlliEpi64, false),
    ("unpacklo_epi64", Op::UnpackloEpi64, true),
    ("unpackhi_epi64", Op::UnpackhiEpi64, true),
    ("permute2x128_21", Op::Permute2x128, true),
    ("add_epi64", Op::AddEpi64, true),
    ("sub_epi64", Op::SubEpi64, true),
    ("xor_epi64", Op::XorEpi64, true),
    ("cmpgt_epi64", Op::CmpgtEpi64, true),
    ("cmplt_epu64", Op::CmpltEpu64, true),
    ("carry_epu64", Op::CarryEpu64, true),
    ("borrow_epu64", Op::BorrowEpu64, true),
    ("mul_wide_epu64_lo", Op::MulWideEpu64Lo, true),
    ("mul_wide_epu64_hi", Op::MulWideEpu64Hi, true),
];

#[target_feature(enable = "avx2")]
fn cmplt_epu64(a: __m256i, b: __m256i) -> __m256i {
    let sign = _mm256_set1_epi64x(i64::MIN);
    _mm256_cmpgt_epi64(_mm256_xor_si256(b, sign), _mm256_xor_si256(a, sign))
}

#[target_feature(enable = "avx2")]
fn mul_wide_epu64(a: __m256i, b: __m256i) -> (__m256i, __m256i) {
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
        Op::SrliEpi64By31 => _mm256_srli_epi64::<31>(a),
        Op::SrliEpi64 => _mm256_srli_epi64::<32>(a),
        Op::MulEpu32 => _mm256_mul_epu32(a, b),
        Op::MulEpi32 => _mm256_mul_epi32(a, b),
        Op::MovehdupPs => _mm256_castps_si256(_mm256_movehdup_ps(_mm256_castsi256_ps(a))),
        Op::BlendEpi32Aa => _mm256_blend_epi32::<0xaa>(a, b),
        Op::BlendEpi32F0 => _mm256_blend_epi32::<0xf0>(a, b),
        Op::SlliEpi64By31 => _mm256_slli_epi64::<31>(a),
        Op::SlliEpi64 => _mm256_slli_epi64::<32>(a),
        Op::UnpackloEpi64 => _mm256_unpacklo_epi64(a, b),
        Op::UnpackhiEpi64 => _mm256_unpackhi_epi64(a, b),
        Op::Permute2x128 => _mm256_permute2x128_si256::<0x21>(a, b),
        Op::AddEpi64 => _mm256_add_epi64(a, b),
        Op::SubEpi64 => _mm256_sub_epi64(a, b),
        Op::XorEpi64 => _mm256_xor_si256(a, b),
        Op::CmpgtEpi64 => _mm256_cmpgt_epi64(a, b),
        Op::CmpltEpu64 => cmplt_epu64(a, b),
        Op::CarryEpu64 => cmplt_epu64(_mm256_add_epi64(a, b), a),
        Op::BorrowEpu64 => cmplt_epu64(a, b),
        Op::MulWideEpu64Lo => mul_wide_epu64(a, b).0,
        Op::MulWideEpu64Hi => mul_wide_epu64(a, b).1,
    };
    // SAFETY: The result contains 256 initialized bits and u32 accepts all bit patterns.
    unsafe { transmute::<__m256i, Lanes>(result) }
}

#[target_feature(enable = "avx2")]
fn interleave(a: Lanes, b: Lanes, block: usize) -> (Lanes, Lanes) {
    match block {
        1 => (
            execute(Op::BlendEpi32Aa, a, execute(Op::SlliEpi64, b, [0; 8])),
            execute(Op::BlendEpi32Aa, execute(Op::SrliEpi64, a, [0; 8]), b),
        ),
        2 => (
            execute(Op::UnpackloEpi64, a, b),
            execute(Op::UnpackhiEpi64, a, b),
        ),
        4 => {
            let t = execute(Op::Permute2x128, a, b);
            (
                execute(Op::BlendEpi32F0, a, t),
                execute(Op::BlendEpi32F0, t, b),
            )
        }
        8 => (a, b),
        _ => panic!("unsupported block length"),
    }
}

fn lanes(csv: &str) -> Lanes {
    let words: Vec<u32> = csv.split(',').map(|word| word.parse().unwrap()).collect();
    words.try_into().expect("eight u32 lanes")
}

fn main() {
    assert!(is_x86_feature_detected!("avx2"), "AVX2 is required");
    interleave::check(|a, b, block| {
        // SAFETY: Runtime detection above confirmed AVX2.
        unsafe { interleave(a, b, block) }
    });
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
