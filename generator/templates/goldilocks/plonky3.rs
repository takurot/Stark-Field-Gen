use core::array;
use core::iter::{self, Product, Sum};
use core::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use num_bigint::BigUint;
use p3_field::integers::QuotientMap;
use p3_field::{
    Field, PrimeCharacteristicRing, PrimeField, PrimeField64, RawDataSerializable, TwoAdicField,
};

use super::{Goldilocks, Packing};
use crate::MODULUS;

macro_rules! binary_operator {
    ($trait:ident::$method:ident, $assign:ident::$assign_method:ident, $body:expr) => {
        impl $trait for Goldilocks {
            type Output = Self;

            #[inline]
            fn $method(self, rhs: Self) -> Self {
                Self(($body)(self.0, rhs.0))
            }
        }

        impl $assign for Goldilocks {
            fn $assign_method(&mut self, rhs: Self) {
                *self = self.$method(rhs);
            }
        }
    };
}

binary_operator!(Add::add, AddAssign::add_assign, crate::add);
binary_operator!(Sub::sub, SubAssign::sub_assign, crate::sub);
binary_operator!(Mul::mul, MulAssign::mul_assign, crate::mul);
binary_operator!(Div::div, DivAssign::div_assign, |a, b| crate::mul(
    a,
    crate::inverse(b)
));

impl Neg for Goldilocks {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        Self(crate::neg(self.0))
    }
}

impl Sum for Goldilocks {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl Product for Goldilocks {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl PrimeCharacteristicRing for Goldilocks {
    type PrimeSubfield = Self;

    const ZERO: Self = Self(crate::ZERO);
    const ONE: Self = Self(crate::ONE);
    const TWO: Self = Self(crate::TWO);
    const NEG_ONE: Self = Self(crate::NEG_ONE);

    fn from_prime_subfield(value: Self) -> Self {
        value
    }

    #[inline]
    fn double(&self) -> Self {
        Self(crate::double(self.0))
    }

    #[inline]
    fn square(&self) -> Self {
        Self(crate::square(self.0))
    }

    #[inline]
    fn halve(&self) -> Self {
        Self(crate::halve(self.0))
    }

    fn exp_u64(&self, exponent: u64) -> Self {
        Self(crate::exp_u64(self.0, exponent))
    }
}

impl RawDataSerializable for Goldilocks {
    p3_field::impl_raw_serializable_primefield64!();
}

impl Field for Goldilocks {
    type Packing = Packing;

    const GENERATOR: Self = Self(crate::GENERATOR);

    fn try_inverse(&self) -> Option<Self> {
        crate::try_inverse(self.0).map(Self)
    }

    fn order() -> BigUint {
        MODULUS.into()
    }
}

macro_rules! delegated_quotient_map {
    ($wide:ty, $from:ident, $checked:ident, $unchecked:ident; $($int:ty),+) => {$(
        impl QuotientMap<$int> for Goldilocks {
            fn from_int(value: $int) -> Self {
                Self(crate::$from(value as $wide))
            }

            fn from_canonical_checked(value: $int) -> Option<Self> {
                crate::$checked(value as $wide).map(Self)
            }

            unsafe fn from_canonical_unchecked(value: $int) -> Self {
                // SAFETY: Widening preserves the input value and its permitted range.
                Self(unsafe { crate::$unchecked(value as $wide) })
            }
        }
    )+};
}

delegated_quotient_map!(i128, from_i128, from_i128_checked, from_i128_unchecked;
    i8, i16, i32, i64, i128);
delegated_quotient_map!(u128, from_u128, from_u128_checked, from_u128_unchecked;
    u8, u16, u32, u128);

impl QuotientMap<u64> for Goldilocks {
    fn from_int(value: u64) -> Self {
        Self::from_raw(value)
    }

    fn from_canonical_checked(value: u64) -> Option<Self> {
        (value < MODULUS).then_some(Self::from_raw(value))
    }

    // The pinned adapter accepts every stored word, including the second zero.
    unsafe fn from_canonical_unchecked(value: u64) -> Self {
        Self::from_raw(value)
    }
}

impl PrimeField for Goldilocks {
    fn as_canonical_biguint(&self) -> BigUint {
        crate::as_canonical_u64(self.0).into()
    }
}

impl PrimeField64 for Goldilocks {
    const ORDER_U64: u64 = MODULUS;

    fn as_canonical_u64(&self) -> u64 {
        crate::as_canonical_u64(self.0)
    }
}

impl TwoAdicField for Goldilocks {
    const TWO_ADICITY: usize = crate::TWO_ADICITY;

    fn two_adic_generator(bits: usize) -> Self {
        Self(crate::TWO_ADIC_GENERATORS[bits])
    }
}
