use p3_baby_bear::BabyBear as Upstream;
use p3_field::extension::{
    BinomialExtensionField, BinomiallyExtendable, HasTwoAdicBinomialExtension,
};
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PackedFieldExtension, PackedValue,
    PrimeCharacteristicRing, PrimeField32,
};

use super::BabyBear;

fn sample(seed: u32, lane: usize, coefficient: usize) -> u32 {
    let mut x = seed.wrapping_add((lane * 101 + coefficient * 29) as u32);
    x ^= x << 13;
    x ^= x >> 17;
    x ^ (x << 5)
}

macro_rules! compare_extension {
    ($test:ident, $d:literal) => {
        #[test]
        fn $test() {
            crate::packing::assert_test_backend();
            type E = BinomialExtensionField<BabyBear, $d>;
            type U = BinomialExtensionField<Upstream, $d>;
            type P = <E as ExtensionField<BabyBear>>::ExtensionPacking;
            type UP = <U as ExtensionField<Upstream>>::ExtensionPacking;
            type BP = <BabyBear as Field>::Packing;
            type UBP = <Upstream as Field>::Packing;

            let same = |a: BabyBear, b: Upstream| a.to_montgomery() == b.to_unique_u32();
            let same_coefficients = |a: E, b: U| {
                assert!(a
                    .as_basis_coefficients_slice()
                    .iter()
                    .copied()
                    .zip(b.as_basis_coefficients_slice().iter().copied())
                    .all(|(a, b)| same(a, b)));
            };

            assert!(same(
                <BabyBear as BinomiallyExtendable<$d>>::W,
                <Upstream as BinomiallyExtendable<$d>>::W
            ));
            assert!(same(
                <BabyBear as BinomiallyExtendable<$d>>::DTH_ROOT,
                <Upstream as BinomiallyExtendable<$d>>::DTH_ROOT
            ));
            assert_eq!(
                <BabyBear as BinomiallyExtendable<$d>>::binomial_algebra_id(),
                <Upstream as BinomiallyExtendable<$d>>::binomial_algebra_id()
            );
            assert!(<BabyBear as BinomiallyExtendable<$d>>::EXT_GENERATOR
                .iter()
                .copied()
                .zip(<Upstream as BinomiallyExtendable<$d>>::EXT_GENERATOR)
                .all(|(a, b)| same(a, b)));
            let adicity = <BabyBear as HasTwoAdicBinomialExtension<$d>>::EXT_TWO_ADICITY;
            assert_eq!(
                adicity,
                <Upstream as HasTwoAdicBinomialExtension<$d>>::EXT_TWO_ADICITY
            );
            for k in 0..=adicity {
                assert!(
                    <BabyBear as HasTwoAdicBinomialExtension<$d>>::ext_two_adic_generator(k)
                        .iter()
                        .copied()
                        .zip(
                            <Upstream as HasTwoAdicBinomialExtension<$d>>::ext_two_adic_generator(
                                k
                            )
                        )
                        .all(|(a, b)| same(a, b))
                );
            }

            for i in 0..$d {
                for j in 0..$d {
                    let a = E::from_basis_coefficients_fn(|k| BabyBear::from_bool(k == i));
                    let b = E::from_basis_coefficients_fn(|k| BabyBear::from_bool(k == j));
                    let ua = U::from_basis_coefficients_fn(|k| Upstream::from_bool(k == i));
                    let ub = U::from_basis_coefficients_fn(|k| Upstream::from_bool(k == j));
                    same_coefficients(a * b, ua * ub);
                    let packed = P::from_ext_fn(|_| a) * P::from_ext_fn(|_| b);
                    for lane in 0..BP::WIDTH {
                        same_coefficients(packed.extract(lane), ua * ub);
                    }
                }
            }

            for seed in 1..=32u32 {
                let a = |lane| {
                    E::from_basis_coefficients_fn(|k| BabyBear::from_u32(sample(seed, lane, k)))
                };
                let b = |lane| {
                    E::from_basis_coefficients_fn(|k| {
                        BabyBear::from_u32(sample(seed + 33, lane, k))
                    })
                };
                let ua = |lane| {
                    U::from_basis_coefficients_fn(|k| Upstream::from_u32(sample(seed, lane, k)))
                };
                let ub = |lane| {
                    U::from_basis_coefficients_fn(|k| {
                        Upstream::from_u32(sample(seed + 33, lane, k))
                    })
                };
                let packed_a = P::from_ext_fn(a);
                let product = packed_a * P::from_ext_fn(b);
                let square = packed_a.square();
                for lane in 0..BP::WIDTH {
                    same_coefficients(a(lane) * b(lane), ua(lane) * ub(lane));
                    same_coefficients(a(lane).square(), ua(lane).square());
                    same_coefficients(product.extract(lane), ua(lane) * ub(lane));
                    same_coefficients(square.extract(lane), ua(lane).square());
                }
                if BP::WIDTH == UBP::WIDTH {
                    let upstream_a = UP::from_ext_fn(ua);
                    let upstream_product = upstream_a * UP::from_ext_fn(ub);
                    let upstream_square = upstream_a.square();
                    for lane in 0..BP::WIDTH {
                        same_coefficients(product.extract(lane), upstream_product.extract(lane));
                        same_coefficients(square.extract(lane), upstream_square.extract(lane));
                    }
                }
            }
        }
    };
}

compare_extension!(degree_four_matches_upstream, 4);
compare_extension!(degree_five_matches_upstream, 5);
compare_extension!(degree_eight_matches_upstream, 8);
