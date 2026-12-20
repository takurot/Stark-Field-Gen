use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use p3_field::{Algebra, PackedField, PackedFieldPow2, PackedValue, PrimeCharacteristicRing};

use super::BabyBear;

impl Default for Packed {
    fn default() -> Self {
        Self::ZERO
    }
}

impl From<BabyBear> for Packed {
    fn from(value: BabyBear) -> Self {
        Self([value; Self::WIDTH])
    }
}

macro_rules! packed_operator {
    ($trait:ident::$method:ident, $assign:ident::$assign_method:ident) => {
        impl $trait for Packed {
            type Output = Self;

            #[inline]
            fn $method(self, rhs: Self) -> Self {
                $method(self, rhs)
            }
        }

        impl $assign for Packed {
            fn $assign_method(&mut self, rhs: Self) {
                *self = self.$method(rhs);
            }
        }

        impl $trait<BabyBear> for Packed {
            type Output = Self;

            #[inline]
            fn $method(self, rhs: BabyBear) -> Self {
                self.$method(Self::from(rhs))
            }
        }

        impl $assign<BabyBear> for Packed {
            fn $assign_method(&mut self, rhs: BabyBear) {
                *self = self.$method(rhs);
            }
        }

        impl $trait<Packed> for BabyBear {
            type Output = Packed;

            fn $method(self, rhs: Packed) -> Packed {
                Packed::from(self).$method(rhs)
            }
        }
    };
}

packed_operator!(Add::add, AddAssign::add_assign);
packed_operator!(Sub::sub, SubAssign::sub_assign);
packed_operator!(Mul::mul, MulAssign::mul_assign);

impl Div for Packed {
    type Output = Self;

    fn div(self, rhs: Self) -> Self {
        Self::from_fn(|i| self.as_slice()[i] / rhs.as_slice()[i])
    }
}

impl DivAssign for Packed {
    fn div_assign(&mut self, rhs: Self) {
        *self = self.div(rhs);
    }
}

impl Div<BabyBear> for Packed {
    type Output = Self;

    fn div(self, rhs: BabyBear) -> Self {
        Self::from_fn(|i| self.as_slice()[i] / rhs)
    }
}

impl DivAssign<BabyBear> for Packed {
    fn div_assign(&mut self, rhs: BabyBear) {
        *self = self.div(rhs);
    }
}

impl Neg for Packed {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        neg(self)
    }
}

impl Sum for Packed {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl Product for Packed {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl Sum<BabyBear> for Packed {
    fn sum<I: Iterator<Item = BabyBear>>(iter: I) -> Self {
        Self::from(iter.sum::<BabyBear>())
    }
}

impl Product<BabyBear> for Packed {
    fn product<I: Iterator<Item = BabyBear>>(iter: I) -> Self {
        Self::from(iter.product::<BabyBear>())
    }
}

impl PrimeCharacteristicRing for Packed {
    type PrimeSubfield = BabyBear;

    const ZERO: Self = Self([BabyBear::ZERO; Self::WIDTH]);
    const ONE: Self = Self([BabyBear::ONE; Self::WIDTH]);
    const TWO: Self = Self([BabyBear::TWO; Self::WIDTH]);
    const NEG_ONE: Self = Self([BabyBear::NEG_ONE; Self::WIDTH]);

    fn from_prime_subfield(value: BabyBear) -> Self {
        Self::from(value)
    }

    #[inline]
    fn square(&self) -> Self {
        square(*self)
    }

    fn halve(&self) -> Self {
        halve(*self)
    }
}

impl Algebra<BabyBear> for Packed {}

// SAFETY: The transparent lane array is layout-compatible with a scalar slice.
unsafe impl PackedField for Packed {
    type Scalar = BabyBear;
}

// SAFETY: The packed type has four or eight lanes, both powers of two.
unsafe impl PackedFieldPow2 for Packed {
    fn interleave(&self, other: Self, block_len: usize) -> (Self, Self) {
        interleave(*self, other, block_len)
    }
}

// __sfg_extension_begin
include!("plonky3_packed_extensions.rs");
// __sfg_extension_end
