extern crate alloc;

use self::alloc::vec::Vec;
use p3_field::extension::{
    binomial_mul, binomial_square, Binomial, BinomiallyExtendable, ExtensionAlgebra,
};

use super::Mersenne31;

macro_rules! extension_data {
    ($degree:expr, $w:expr, $root:expr, [$($generator:expr),*], $adicity:expr, $higher:expr, $id:literal) => {
        impl ExtensionAlgebra<Mersenne31, $degree, Binomial<Mersenne31>> for Mersenne31 {
            fn ext_mul(a: &[Self; $degree], b: &[Self; $degree], result: &mut [Self; $degree]) {
                binomial_mul(a, b, result, <Self as BinomiallyExtendable<$degree>>::W);
            }

            fn ext_square(a: &[Self; $degree], result: &mut [Self; $degree]) {
                binomial_square(a, result, <Self as BinomiallyExtendable<$degree>>::W);
            }
        }

        impl BinomiallyExtendable<$degree> for Mersenne31 {
            const W: Self = Self($w);
            const DTH_ROOT: Self = Self($root);
            const EXT_GENERATOR: [Self; $degree] = [$(Self($generator)),*];

            fn binomial_algebra_id() -> Vec<u8> {
                $id.as_bytes().to_vec()
            }
        }

    };
}

include!("extension_data.rs");
