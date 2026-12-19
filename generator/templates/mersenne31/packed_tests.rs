#[cfg(test)]
mod tests {
    use super::*;
    use crate::{as_canonical_u32, packing::Mersenne31};

    #[test]
    fn generated_simd_arithmetic_matches_scalar() {
        crate::packing::assert_test_backend();
        let words = [
            0,
            1,
            2,
            MODULUS / 2,
            MODULUS / 2 + 1,
            MODULUS - 2,
            MODULUS - 1,
            MODULUS,
        ];
        for offset_a in 0..words.len() {
            for offset_b in 0..words.len() {
                let a = Packed::from_fn(|i| {
                    Mersenne31::from_raw(words[(offset_a + i) % words.len()]).unwrap()
                });
                let b = Packed::from_fn(|i| {
                    Mersenne31::from_raw(words[(offset_b + i) % words.len()]).unwrap()
                });
                let results = [add(a, b), sub(a, b), mul(a, b), neg(a), square(a), halve(a)];
                for i in 0..Packed::WIDTH {
                    let a = a.as_slice()[i].to_raw();
                    let b = b.as_slice()[i].to_raw();
                    let scalar = [
                        crate::add(a, b),
                        crate::sub(a, b),
                        crate::mul(a, b),
                        crate::neg(a),
                        crate::square(a),
                        crate::halve(a),
                    ];
                    for (packed, scalar) in results.iter().zip(scalar.iter().copied()) {
                        let r = packed.as_slice()[i].to_raw();
                        assert!(r <= MODULUS);
                        assert_eq!(as_canonical_u32(r), as_canonical_u32(scalar));
                    }
                }
            }
        }
    }

    #[test]
    fn generated_interleave_selects_each_block() {
        crate::packing::assert_test_backend();
        let width = Packed::WIDTH;
        let a = Packed::from_fn(|i| Mersenne31::from_raw(i as u32).unwrap());
        let b = Packed::from_fn(|i| Mersenne31::from_raw((width + i) as u32).unwrap());
        for k in (1..=width).filter(|k| width % k == 0) {
            let (x, y) = interleave(a, b, k);
            if k == width {
                assert_eq!((x, y), (a, b));
                continue;
            }
            for i in 0..width {
                let input_base = if i / k % 2 == 0 { 0 } else { width };
                let offset = (i / (2 * k)) * 2 * k + i % k;
                assert_eq!(x.as_slice()[i].to_raw(), (input_base + offset) as u32);
                assert_eq!(y.as_slice()[i].to_raw(), (input_base + offset + k) as u32);
            }
        }
    }

    #[test]
    fn generated_interleave_rejects_invalid_blocks() {
        extern crate std;
        let a = Packed::from_fn(|_| Mersenne31::default());
        for block in 0..=Packed::WIDTH + 1 {
            if block == 0 || Packed::WIDTH % block != 0 {
                assert!(std::panic::catch_unwind(|| interleave(a, a, block)).is_err());
            }
        }
    }
}

#[cfg(test)]
mod differential {
    use super::*;
    use crate::packing::Mersenne31;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn random_lanes_match_the_integer_reference(
            a in proptest::collection::vec(0..=MODULUS, Packed::WIDTH),
            b in proptest::collection::vec(0..=MODULUS, Packed::WIDTH),
        ) {
            crate::packing::assert_test_backend();
            let x = Packed::from_fn(|i| Mersenne31::from_raw(a[i]).unwrap());
            let y = Packed::from_fn(|i| Mersenne31::from_raw(b[i]).unwrap());
            let actual = [add(x, y), sub(x, y), mul(x, y), neg(x), square(x), halve(x)];
            let p = u128::from(MODULUS);
            for lane in 0..Packed::WIDTH {
                let x = u128::from(a[lane]) % p;
                let y = u128::from(b[lane]) % p;
                let expected = [(x+y)%p, (x+p-y)%p, x*y%p, (p-x)%p, x*x%p, (x+(x%2)*p)/2];
                for (packed, reference) in actual.iter().zip(expected.iter().copied()) {
                    let raw = packed.as_slice()[lane].to_raw();
                    prop_assert!(raw <= MODULUS);
                    prop_assert_eq!(u128::from(raw) % p, reference);
                }
            }
        }
    }
}
