#[cfg(all(test, feature = "plonky3"))]
mod tests {
    use super::*;
    use crate::packing::BabyBear;
    use p3_field::PackedValue;

    #[test]
    fn generated_simd_arithmetic_matches_scalar() {
        crate::packing::assert_test_backend();
        let words = [
            0,
            1,
            2,
            MODULUS / 2,
            MODULUS / 2 + 1,
            MODULUS - 3,
            MODULUS - 2,
            MODULUS - 1,
        ];
        for offset in 0..words.len() {
            let a = Packed::from_fn(|i| BabyBear::from_montgomery(words[(i + i / words.len()) % words.len()]).unwrap());
            let b = Packed::from_fn(|i| {
                BabyBear::from_montgomery(words[(i + i / words.len() + offset) % words.len()]).unwrap()
            });
            let add = add(a, b);
            let sub = sub(a, b);
            let mul = mul(a, b);
            let neg = neg(a);
            let square = square(a);
            let halve = halve(a);
            for i in 0..Packed::WIDTH {
                let x = a.as_slice()[i].to_montgomery();
                let y = b.as_slice()[i].to_montgomery();
                assert_eq!(add.as_slice()[i].to_montgomery(), crate::add(x, y));
                assert_eq!(sub.as_slice()[i].to_montgomery(), crate::sub(x, y));
                assert_eq!(mul.as_slice()[i].to_montgomery(), crate::mul(x, y));
                assert_eq!(neg.as_slice()[i].to_montgomery(), crate::neg(x));
                assert_eq!(square.as_slice()[i].to_montgomery(), crate::square(x));
                assert_eq!(halve.as_slice()[i].to_montgomery(), crate::halve(x));
            }
        }
    }

    #[test]
    fn generated_interleave_rejects_invalid_blocks() {
        extern crate std;

        crate::packing::assert_test_backend();
        let a = Packed::from_fn(|_| BabyBear::default());
        for block in 0..=Packed::WIDTH + 1 {
            if block == 0 || Packed::WIDTH % block != 0 {
                assert!(std::panic::catch_unwind(|| interleave(a, a, block)).is_err());
            }
        }
    }

    #[test]
    fn generated_interleave_selects_each_block() {
        crate::packing::assert_test_backend();
        let n = Packed::WIDTH;
        let a = Packed::from_fn(|i| BabyBear::from_montgomery(i as u32).unwrap());
        let b = Packed::from_fn(|i| BabyBear::from_montgomery((n + i) as u32).unwrap());
        for k in (1..=n).filter(|k| n % k == 0) {
            let (x, y) = interleave(a, b, k);
            if k == n {
                assert_eq!((x, y), (a, b));
                continue;
            }
            for i in 0..n {
                let input_base = if i / k % 2 == 0 { 0 } else { n };
                let offset = (i / (2 * k)) * 2 * k + i % k;
                assert_eq!(
                    x.as_slice()[i].to_montgomery(),
                    (input_base + offset) as u32
                );
                assert_eq!(
                    y.as_slice()[i].to_montgomery(),
                    (input_base + offset + k) as u32
                );
            }
        }
    }
}
