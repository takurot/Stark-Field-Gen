use core::fmt;

use super::Mersenne31;

impl fmt::Display for Mersenne31 {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_canonical_u32().fmt(formatter)
    }
}

impl fmt::Debug for Mersenne31 {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

#[cfg(feature = "serde")]
impl serde::Serialize for Mersenne31 {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if serializer.is_human_readable() {
            serializer.serialize_u32(self.as_canonical_u32())
        } else {
            self.as_canonical_u32().to_le_bytes().serialize(serializer)
        }
    }
}

#[cfg(feature = "serde")]
impl<'de> serde::Deserialize<'de> for Mersenne31 {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = if deserializer.is_human_readable() {
            u32::deserialize(deserializer)?
        } else {
            u32::from_le_bytes(<[u8; 4]>::deserialize(deserializer)?)
        };
        if value < crate::MODULUS {
            Ok(Self(value))
        } else {
            Err(serde::de::Error::custom("Value is out of range"))
        }
    }
}

#[cfg(feature = "bytemuck")]
// SAFETY: The zero word represents the additive identity.
unsafe impl bytemuck::Zeroable for Mersenne31 {}

#[cfg(feature = "bytemuck")]
// SAFETY: Mersenne31 is transparent over an initialized u32 without padding.
unsafe impl bytemuck::NoUninit for Mersenne31 {}

#[cfg(any(feature = "rand", all(test, feature = "plonky3")))]
impl rand::distr::Distribution<Mersenne31> for rand::distr::StandardUniform {
    fn sample<R: rand::Rng + ?Sized>(&self, rng: &mut R) -> Mersenne31 {
        loop {
            let word = rng.next_u32() >> 1;
            if word < crate::MODULUS {
                return Mersenne31(word);
            }
        }
    }
}
