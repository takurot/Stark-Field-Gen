use core::fmt;

use super::Goldilocks;

impl fmt::Display for Goldilocks {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_canonical_u64().fmt(formatter)
    }
}

impl fmt::Debug for Goldilocks {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.as_canonical_u64(), formatter)
    }
}

#[cfg(feature = "serde")]
impl serde::Serialize for Goldilocks {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let canonical = self.as_canonical_u64();
        if serializer.is_human_readable() {
            serializer.serialize_u64(canonical)
        } else {
            canonical.to_le_bytes().serialize(serializer)
        }
    }
}

#[cfg(feature = "serde")]
impl<'de> serde::Deserialize<'de> for Goldilocks {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let word = if deserializer.is_human_readable() {
            u64::deserialize(deserializer)?
        } else {
            u64::from_le_bytes(<[u8; 8]>::deserialize(deserializer)?)
        };
        if word < crate::MODULUS {
            Ok(Self::from_raw(word))
        } else {
            Err(serde::de::Error::custom("Goldilocks value is out of range"))
        }
    }
}

#[cfg(feature = "bytemuck")]
// SAFETY: Every bit pattern is a valid Goldilocks value, including all zero bits.
unsafe impl bytemuck::Zeroable for Goldilocks {}

#[cfg(feature = "bytemuck")]
// SAFETY: Goldilocks is transparent over one u64 with no padding or invalid bit patterns.
unsafe impl bytemuck::Pod for Goldilocks {}

#[cfg(any(feature = "rand", all(test, feature = "plonky3")))]
impl rand::distr::Distribution<Goldilocks> for rand::distr::StandardUniform {
    fn sample<R: rand::Rng + ?Sized>(&self, rng: &mut R) -> Goldilocks {
        loop {
            let word = rng.next_u64();
            if word < crate::MODULUS {
                return Goldilocks::from_raw(word);
            }
        }
    }
}
