use std::panic::{catch_unwind, RefUnwindSafe};

pub fn check<const N: usize>(
    interleave: impl Fn([u32; N], [u32; N], usize) -> ([u32; N], [u32; N]) + RefUnwindSafe,
) {
    let a = std::array::from_fn(|i| i as u32);
    let b = std::array::from_fn(|i| (N + i) as u32);

    for block in 0..=N + 1 {
        if block == N {
            assert_eq!(interleave(a, b, block), (a, b), "full-width identity");
        } else if block > 0 && N % block == 0 {
            let mut expected = ([0; N], [0; N]);
            let chunks = a.chunks_exact(block).zip(b.chunks_exact(block));
            for (i, (a_chunk, b_chunk)) in chunks.enumerate() {
                let dst = if i % 2 == 0 {
                    &mut expected.0
                } else {
                    &mut expected.1
                };
                let offset = (i / 2) * 2 * block;
                dst[offset..offset + block].copy_from_slice(a_chunk);
                dst[offset + block..offset + 2 * block].copy_from_slice(b_chunk);
            }
            assert_eq!(interleave(a, b, block), expected, "block length {block}");
        } else {
            assert!(
                catch_unwind(|| interleave(a, b, block)).is_err(),
                "accepted invalid block length {block}"
            );
        }
    }
    assert!(catch_unwind(|| interleave(a, b, usize::MAX)).is_err());
}
