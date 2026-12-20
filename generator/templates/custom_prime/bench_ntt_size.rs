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
