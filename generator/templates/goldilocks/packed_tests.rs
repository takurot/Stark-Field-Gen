#[cfg(test)]
mod packed_tests {
    extern crate std;

    use super::*;
    use crate::{as_canonical_u64, packing::Goldilocks};

    fn words(value: Packed) -> [u64; Packed::WIDTH] {
        core::array::from_fn(|i| value.as_slice()[i].to_raw())
    }

    #[test]
    fn arithmetic_matches_scalar() {
        let edges = [
            0,
            1,
            MODULUS - 1,
            MODULUS,
            MODULUS + 1,
            u64::from(u32::MAX),
            1 << 32,
            1 << 63,
            u64::MAX,
        ];
        let pack =
            |words: [u64; Packed::WIDTH]| Packed::from_fn(|i| Goldilocks::from_raw(words[i]));
        let check = |left: [u64; Packed::WIDTH], right: [u64; Packed::WIDTH]| {
            let a = pack(left);
            let b = pack(right);
            for (packed, scalar) in [
                (add(a, b), crate::add as fn(u64, u64) -> u64),
                (sub(a, b), crate::sub),
                (mul(a, b), crate::mul),
            ] {
                let output = words(packed);
                for i in 0..Packed::WIDTH {
                    assert_eq!(
                        as_canonical_u64(output[i]),
                        as_canonical_u64(scalar(left[i], right[i]))
                    );
                }
            }
            for (packed, scalar) in [
                (neg(a), crate::neg as fn(u64) -> u64),
                (square(a), crate::square),
                (halve(a), crate::halve),
            ] {
                let output = words(packed);
                for i in 0..Packed::WIDTH {
                    assert_eq!(
                        as_canonical_u64(output[i]),
                        as_canonical_u64(scalar(left[i]))
                    );
                }
            }
        };
        for i in 0..edges.len() {
            for j in 0..edges.len() {
                check(
                    core::array::from_fn(|lane| edges[(i + lane) % edges.len()]),
                    core::array::from_fn(|lane| edges[(j + lane) % edges.len()]),
                );
            }
        }
        let mut word = 0xa13d_4550_a7cf_7e29u64;
        let mut random = |_| {
            word ^= word << 13;
            word ^= word >> 7;
            word ^= word << 17;
            word
        };
        for _ in 0..1024 {
            check(
                core::array::from_fn(&mut random),
                core::array::from_fn(&mut random),
            );
        }
    }

    #[test]
    fn interleave_matches_the_block_transpose() {
        let a = Packed::from_fn(|i| Goldilocks::from_raw(u64::MAX - i as u64));
        let b = Packed::from_fn(|i| Goldilocks::from_raw((i as u64) << 36));
        for block in (1..=Packed::WIDTH).filter(|block| Packed::WIDTH % block == 0) {
            let (first, second) = interleave(a, b, block);
            let left = words(a);
            let right = words(b);
            let mut expected = [left, right];
            if block < Packed::WIDTH {
                for (k, (ac, bc)) in left
                    .chunks_exact(block)
                    .zip(right.chunks_exact(block))
                    .enumerate()
                {
                    let offset = (k / 2) * 2 * block;
                    expected[k % 2][offset..offset + block].copy_from_slice(ac);
                    expected[k % 2][offset + block..offset + 2 * block].copy_from_slice(bc);
                }
            }
            assert_eq!([words(first), words(second)], expected);
        }
        for block in [0, 3, Packed::WIDTH + 1, usize::MAX] {
            assert!(std::panic::catch_unwind(|| interleave(a, b, block)).is_err());
        }
    }
}
