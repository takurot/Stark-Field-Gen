fn ntt_elements<F: TwoAdicField>() -> usize {
    let max = 1 << F::TWO_ADICITY.min(KERNEL_ELEMENTS.ilog2() as usize);
    if let Ok(value) = std::env::var("SFG_BENCH_NTT_ELEMENTS") {
        let requested = value.parse::<usize>().expect("invalid SFG_BENCH_NTT_ELEMENTS");
        assert!(requested.is_power_of_two() && (2..=max).contains(&requested));
        requested
    } else {
        max
    }
}

fn compare_ntt<F: TwoAdicField>(criterion: &mut Criterion, name: &str) {
    let left = inputs::<F>(17);
    let left = &left[..ntt_elements::<F>()];
    let dft = Radix2Dit::<F>::default();
    let mut group = criterion.benchmark_group("ntt");
    group.throughput(Throughput::Elements(left.len() as u64));
    group.bench_function(name, |bencher| {
        bencher.iter_batched(
            || left.to_vec(),
            |values| dft.dft(values),
            BatchSize::LargeInput,
        );
    });
}

// __sfg_upstream_begin
fn validate_ntt() {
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
}
// __sfg_upstream_end
