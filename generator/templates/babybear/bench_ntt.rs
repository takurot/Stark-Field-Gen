fn compare_ntt<F: TwoAdicField>(criterion: &mut Criterion, name: &str) {
    let left = inputs::<F>(17);
    let dft = Radix2Dit::<F>::default();
    let mut group = criterion.benchmark_group("ntt");
    group.throughput(Throughput::Elements(KERNEL_ELEMENTS as u64));
    group.bench_function(name, |bencher| {
        bencher.iter_batched(
            || left.to_vec(),
            |values| dft.dft(values),
            BatchSize::LargeInput,
        );
    });
}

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
