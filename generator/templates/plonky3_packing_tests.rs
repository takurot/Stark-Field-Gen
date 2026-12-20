#[test]
fn offset_slice_and_interleave_match_the_pinned_packing() {
    use p3_field::PackedValue;

    super::assert_test_backend();
// __sfg_upstream_begin
    type UpstreamPacking = <Upstream as Field>::Packing;
// __sfg_upstream_end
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

    let b = Packing::from_fn(|i| __sfg_field::from_u32((width + i) as u32));
    for block in (1..=width).filter(|block| width % block == 0) {
        let (left, right) = a.interleave(b, block);
        for lane in 0..width {
            let base = lane / (2 * block) * 2 * block + lane % block;
            let input_offset = lane / block % 2 * width;
            let (expected_left, expected_right) = if block == width {
                (lane, width + lane)
            } else {
                (input_offset + base, input_offset + base + block)
            };
            assert_eq!(left.as_slice()[lane].as_canonical_u32(), expected_left as u32);
            assert_eq!(right.as_slice()[lane].as_canonical_u32(), expected_right as u32);
        }
// __sfg_upstream_begin
        if width == UpstreamPacking::WIDTH {
            let x = UpstreamPacking::from_fn(|i| Upstream::from_u32(i as u32));
            let y = UpstreamPacking::from_fn(|i| Upstream::from_u32((width + i) as u32));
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
// __sfg_upstream_end
    }
}
