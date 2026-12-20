extern crate r#__sfg_package as generated;
extern crate criterion;
// __sfg_upstream_begin
extern crate p3_baby_bear;
// __sfg_upstream_end
// __sfg_ntt_extern
extern crate p3_field;

use std::{hint::black_box, time::Duration};

use criterion::{Criterion, Throughput};
use generated::packing::{BabyBear as Generated, BACKEND_ID};
// __sfg_upstream_begin
use p3_baby_bear::BabyBear as Upstream;
// __sfg_upstream_end
// __sfg_ntt_imports
use p3_field::{Field, PackedValue, PrimeCharacteristicRing};

const ARITHMETIC_ELEMENTS: usize = 1024;
const KERNEL_ELEMENTS: usize = 4096;
const SAMPLES: usize = 40;

#[repr(align(64))]
struct CacheAligned<T>(T);

fn inputs<F: PrimeCharacteristicRing>(seed: u32) -> [F; KERNEL_ELEMENTS] {
    let mut word = seed;
    std::array::from_fn(|_| {
        word ^= word << 13;
        word ^= word >> 17;
        word ^= word << 5;
        F::from_u32(word)
    })
}

fn dot<P: PrimeCharacteristicRing + Copy>(a: &[P], b: &[P]) -> P {
    a.iter().zip(b).fold(P::ZERO, |acc, (&a, &b)| acc + a * b)
}

fn elementwise<P: PrimeCharacteristicRing + Copy>(
    criterion: &mut Criterion,
    operation: &str,
    name: &str,
    a: &[P],
    b: &[P],
    output: &mut [P],
    f: impl Fn(P, P) -> P,
) {
    let mut group = criterion.benchmark_group(operation);
    group.throughput(Throughput::Elements(ARITHMETIC_ELEMENTS as u64));
    group.bench_function(name, |bencher| {
        bencher.iter(|| {
            for ((out, &x), &y) in output.iter_mut().zip(black_box(a)).zip(black_box(b)) {
                *out = f(x, y);
            }
            black_box(&output);
        });
    });
}

fn compare<F: Field>(criterion: &mut Criterion, name: &str) {
    let left = CacheAligned(inputs::<F>(17));
    let right = CacheAligned(inputs::<F>(23));
    let mut output = CacheAligned([F::ZERO; ARITHMETIC_ELEMENTS]);
    let a = F::Packing::pack_slice(&left.0);
    let b = F::Packing::pack_slice(&right.0);
    let output = F::Packing::pack_slice_mut(&mut output.0);
    let left_arithmetic = &a[..output.len()];
    let right_arithmetic = &b[..output.len()];
    elementwise(
        criterion,
        "add",
        name,
        left_arithmetic,
        right_arithmetic,
        output,
        |x, y| x + y,
    );
    elementwise(
        criterion,
        "mul",
        name,
        left_arithmetic,
        right_arithmetic,
        output,
        |x, y| x * y,
    );
    elementwise(
        criterion,
        "square",
        name,
        left_arithmetic,
        right_arithmetic,
        output,
        |x, _| x.square(),
    );

    let mut group = criterion.benchmark_group("dot");
    group.throughput(Throughput::Elements(KERNEL_ELEMENTS as u64));
    group.bench_function(name, |bencher| {
        bencher.iter(|| {
            dot(black_box(a), black_box(b))
                .as_slice()
                .iter()
                .copied()
                .sum::<F>()
        });
    });
    group.finish();

}

// __sfg_ntt_impl

fn main() {
    let generated_width = <Generated as Field>::Packing::WIDTH;
// __sfg_upstream_begin
    let upstream_width = <Upstream as Field>::Packing::WIDTH;
// __sfg_upstream_end
    let expected = std::env::var("SFG_BENCH_BACKEND").unwrap_or_else(|_| BACKEND_ID.to_owned());
// __sfg_upstream_begin
    let packed_bytes = upstream_width * std::mem::size_of::<Upstream>();
    let upstream_backend = if upstream_width == 1 {
        "fallback"
    } else {
        match (std::env::consts::ARCH, packed_bytes) {
            ("aarch64", 16) => "neon",
            ("x86_64", 32) => "avx2",
            ("x86_64", 64) => "avx512",
            (_, _) => panic!("unsupported upstream packing width {}", upstream_width),
        }
    };
// __sfg_upstream_end
    assert_eq!(BACKEND_ID, expected);
    let expected_bytes = match expected.as_str() {
        "fallback" => std::mem::size_of::<Generated>(),
        "neon" => 16,
        "avx2" => 32,
        "avx512" => 64,
        _ => panic!("unknown generated backend {expected}"),
    };
    assert_eq!(generated_width * std::mem::size_of::<Generated>(), expected_bytes);
    // __sfg_ntt_validate
// __sfg_upstream_begin
    println!("SFG_BENCH_METADATA generated={BACKEND_ID}/{generated_width} upstream={upstream_backend}/{upstream_width} arithmetic_elements={ARITHMETIC_ELEMENTS} kernel_elements={KERNEL_ELEMENTS} samples={SAMPLES}");
// __sfg_upstream_end
    // __sfg_custom_metadata
    // __sfg_ntt_metadata

    let mut criterion = Criterion::default()
        .sample_size(SAMPLES)
        .warm_up_time(Duration::from_secs(1))
        .measurement_time(Duration::from_secs(3))
        .without_plots()
        .configure_from_args();
    compare::<Generated>(&mut criterion, "generated");
    // __sfg_generated_ntt
// __sfg_upstream_begin
    compare::<Upstream>(&mut criterion, "upstream");
    // __sfg_upstream_ntt
// __sfg_upstream_end
    criterion.final_summary();
}
