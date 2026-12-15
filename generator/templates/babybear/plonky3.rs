use core::array;
use core::iter::{self, Product, Sum};
use core::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use num_bigint::BigUint;
use p3_field::integers::QuotientMap;
use p3_field::{
    Field, PrimeCharacteristicRing, PrimeField, PrimeField32, PrimeField64, RawDataSerializable,
    TwoAdicField,
};

use super::{BabyBear, Packing};
use crate::MODULUS;

macro_rules! binary_operator {
    ($trait:ident::$method:ident, $assign:ident::$assign_method:ident, $body:expr) => {
        impl $trait for BabyBear {
            type Output = Self;

            #[inline]
            fn $method(self, rhs: Self) -> Self {
                Self(($body)(self.0, rhs.0))
            }
        }

        impl $assign for BabyBear {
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

impl Neg for BabyBear {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        Self(crate::neg(self.0))
    }
}

impl Sum for BabyBear {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl Product for BabyBear {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl PrimeCharacteristicRing for BabyBear {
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

impl RawDataSerializable for BabyBear {
    p3_field::impl_raw_serializable_primefield32!();
}

impl Field for BabyBear {
    type Packing = Packing;

    const GENERATOR: Self = Self(crate::GENERATOR);

    fn try_inverse(&self) -> Option<Self> {
        crate::try_inverse(self.0).map(Self)
    }

    fn order() -> BigUint {
        MODULUS.into()
    }
}

macro_rules! quotient_map {
    ($int:ty, $from:ident, $checked:ident, $unchecked:ident) => {
        impl QuotientMap<$int> for BabyBear {
            fn from_int(value: $int) -> Self {
                Self(crate::$from(value))
            }

            fn from_canonical_checked(value: $int) -> Option<Self> {
                crate::$checked(value).map(Self)
            }

            unsafe fn from_canonical_unchecked(value: $int) -> Self {
                // SAFETY: The generated conversion has the pinned QuotientMap input range.
                Self(unsafe { crate::$unchecked(value) })
            }
        }
    };
}

quotient_map!(u8, from_u8, from_u8_checked, from_u8_unchecked);
quotient_map!(u16, from_u16, from_u16_checked, from_u16_unchecked);
quotient_map!(u32, from_u32, from_u32_checked, from_u32_unchecked);
quotient_map!(u64, from_u64, from_u64_checked, from_u64_unchecked);
quotient_map!(u128, from_u128, from_u128_checked, from_u128_unchecked);
quotient_map!(i8, from_i8, from_i8_checked, from_i8_unchecked);
quotient_map!(i16, from_i16, from_i16_checked, from_i16_unchecked);
quotient_map!(i32, from_i32, from_i32_checked, from_i32_unchecked);
quotient_map!(i64, from_i64, from_i64_checked, from_i64_unchecked);
quotient_map!(i128, from_i128, from_i128_checked, from_i128_unchecked);

impl PrimeField for BabyBear {
    fn as_canonical_biguint(&self) -> BigUint {
        crate::as_canonical_u32(self.0).into()
    }
}

impl PrimeField64 for BabyBear {
    const ORDER_U64: u64 = MODULUS as u64;

    fn as_canonical_u64(&self) -> u64 {
        crate::as_canonical_u64(self.0)
    }

    fn to_unique_u64(&self) -> u64 {
        u64::from(self.0)
    }
}

impl PrimeField32 for BabyBear {
    const ORDER_U32: u32 = MODULUS;

    fn as_canonical_u32(&self) -> u32 {
        crate::as_canonical_u32(self.0)
    }

    fn to_unique_u32(&self) -> u32 {
        self.0
    }
}

impl TwoAdicField for BabyBear {
    const TWO_ADICITY: usize = crate::TWO_ADICITY;

    fn two_adic_generator(bits: usize) -> Self {
        Self(crate::TWO_ADIC_GENERATORS[bits])
    }
}
