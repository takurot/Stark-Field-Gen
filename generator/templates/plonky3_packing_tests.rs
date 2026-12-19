#[test]
fn offset_slice_and_interleave_match_the_pinned_packing() {
    use p3_field::PackedValue;

    super::assert_test_backend();
    type UpstreamPacking = <Upstream as Field>::Packing;
    let width = Packing::WIDTH;
    #[repr(align(64))]
    struct Aligned([__sfg_field; 17]);
    let mut buffer = Aligned([__sfg_field::ZERO; 17]);
    let cells = &mut buffer.0[1..=width];
    let packed = <Packing as PackedValue>::from_slice_mut(cells);
    for (i, lane) in packed.as_slice_mut().iter_mut().enumerate() {
        *lane = __sfg_field::from_u32(i as u32);
    }
    let a = *<Packing as PackedValue>::from_slice(cells);
    for (i, lane) in a.as_slice().iter().enumerate() {
        assert_eq!(lane.as_canonical_u32(), i as u32);
    }

    if width == UpstreamPacking::WIDTH {
        let b = Packing::from_fn(|i| __sfg_field::from_u32((width + i) as u32));
        let x = UpstreamPacking::from_fn(|i| Upstream::from_u32(i as u32));
        let y = UpstreamPacking::from_fn(|i| Upstream::from_u32((width + i) as u32));
        for block in (1..=width).filter(|block| width % block == 0) {
            let (left, right) = a.interleave(b, block);
            let (upstream_left, upstream_right) = x.interleave(y, block);
            for i in 0..width {
                assert_eq!(
                    left.as_slice()[i].as_canonical_u32(),
                    upstream_left.as_slice()[i].as_canonical_u32()
                );
                assert_eq!(
                    right.as_slice()[i].as_canonical_u32(),
                    upstream_right.as_slice()[i].as_canonical_u32()
                );
            }
        }
    }
}
