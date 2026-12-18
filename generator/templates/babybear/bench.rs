extern crate r#__sfg_package as generated;
extern crate criterion;
extern crate p3_baby_bear;
extern crate p3_dft;
extern crate p3_field;

use std::{hint::black_box, time::Duration};

use criterion::{BatchSize, Criterion, Throughput};
use generated::packing::{BabyBear as Generated, BACKEND_ID};
use p3_baby_bear::BabyBear as Upstream;
use p3_dft::{Radix2Dit, TwoAdicSubgroupDft};
use p3_field::{Field, PackedValue, PrimeCharacteristicRing, PrimeField32, TwoAdicField};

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

fn compare<F: TwoAdicField>(criterion: &mut Criterion, name: &str) {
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

    let dft = Radix2Dit::<F>::default();
    let mut group = criterion.benchmark_group("ntt");
    group.throughput(Throughput::Elements(KERNEL_ELEMENTS as u64));
    group.bench_function(name, |bencher| {
        bencher.iter_batched(
            || left.0.to_vec(),
            |values| dft.dft(values),
            BatchSize::LargeInput,
        );
    });
}

fn main() {
    let generated_width = <Generated as Field>::Packing::WIDTH;
    let upstream_width = <Upstream as Field>::Packing::WIDTH;
    let expected = std::env::var("SFG_BENCH_BACKEND").unwrap_or_else(|_| BACKEND_ID.to_owned());
    let upstream_backend = if upstream_width == 1 {
        "fallback"
    } else if cfg!(target_arch = "aarch64") && upstream_width == 4 {
        "neon"
    } else if cfg!(target_arch = "x86_64") && upstream_width == 8 {
        "avx2"
    } else {
        panic!("unsupported upstream packing width {}", upstream_width);
    };
    assert_eq!(BACKEND_ID, expected);
    assert_eq!(upstream_backend, expected);
    assert_eq!(generated_width, upstream_width);
    assert_eq!(
        Radix2Dit::<Generated>::default()
            .dft(inputs::<Generated>(17).to_vec())
            .iter()
            .map(PrimeField32::as_canonical_u32)
            .collect::<Vec<_>>(),
        Radix2Dit::<Upstream>::default()
            .dft(inputs::<Upstream>(17).to_vec())
            .iter()
            .map(PrimeField32::as_canonical_u32)
            .collect::<Vec<_>>()
    );
    println!("SFG_BENCH_METADATA generated={BACKEND_ID}/{generated_width} upstream={upstream_backend}/{upstream_width} arithmetic_elements={ARITHMETIC_ELEMENTS} kernel_elements={KERNEL_ELEMENTS} samples={SAMPLES}");

    let mut criterion = Criterion::default()
        .sample_size(SAMPLES)
        .warm_up_time(Duration::from_secs(1))
        .measurement_time(Duration::from_secs(3))
        .without_plots()
        .configure_from_args();
    compare::<Generated>(&mut criterion, "generated");
    compare::<Upstream>(&mut criterion, "upstream");
    criterion.final_summary();
}
