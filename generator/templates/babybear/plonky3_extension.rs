extern crate alloc;

use self::alloc::vec::Vec;
use p3_field::extension::{
    binomial_mul, binomial_square, Binomial, BinomiallyExtendable, ExtensionAlgebra,
    HasTwoAdicBinomialExtension,
};
use p3_field::{PrimeCharacteristicRing, TwoAdicField};

use super::BabyBear;

macro_rules! extension_data {
    ($degree:expr, $w:expr, $root:expr, [$($generator:expr),*], $adicity:expr, $higher:expr, $id:literal) => {
        impl ExtensionAlgebra<BabyBear, $degree, Binomial<BabyBear>> for BabyBear {
            fn ext_mul(a: &[Self; $degree], b: &[Self; $degree], result: &mut [Self; $degree]) {
                binomial_mul(a, b, result, <Self as BinomiallyExtendable<$degree>>::W);
            }

            fn ext_square(a: &[Self; $degree], result: &mut [Self; $degree]) {
                binomial_square(a, result, <Self as BinomiallyExtendable<$degree>>::W);
            }
        }

        impl BinomiallyExtendable<$degree> for BabyBear {
            const W: Self = Self($w);
            const DTH_ROOT: Self = Self($root);
            const EXT_GENERATOR: [Self; $degree] = [$(Self($generator)),*];

            fn binomial_algebra_id() -> Vec<u8> {
                $id.as_bytes().to_vec()
            }
        }

        impl HasTwoAdicBinomialExtension<$degree> for BabyBear {
            const EXT_TWO_ADICITY: usize = $adicity;

            fn ext_two_adic_generator(bits: usize) -> [Self; $degree] {
                assert!(bits <= $adicity);
                let higher: &[[u32; $degree]] = &$higher;
                if bits <= Self::TWO_ADICITY {
                    let mut result = [Self::ZERO; $degree];
                    result[0] = Self::two_adic_generator(bits);
                    result
                } else {
                    higher[bits - Self::TWO_ADICITY - 1].map(Self)
                }
            }
        }
    };
}

include!("extension_data.rs");
