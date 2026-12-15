use p3_field::extension::{
    binomial_mul, binomial_square, Binomial, BinomiallyExtendable, ExtensionAlgebra,
};

impl<const D: usize> ExtensionAlgebra<BabyBear, D, Binomial<BabyBear>> for Packed
where
    BabyBear: BinomiallyExtendable<D>,
{
    fn ext_mul(a: &[Self; D], b: &[Self; D], result: &mut [Self; D]) {
        binomial_mul(a, b, result, <BabyBear as BinomiallyExtendable<D>>::W);
    }

    fn ext_square(a: &[Self; D], result: &mut [Self; D]) {
        binomial_square(a, result, <BabyBear as BinomiallyExtendable<D>>::W);
    }
}
