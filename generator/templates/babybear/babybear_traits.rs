use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};

use super::BabyBear;

impl Ord for BabyBear {
    fn cmp(&self, other: &Self) -> Ordering {
        crate::as_canonical_u32(self.0).cmp(&crate::as_canonical_u32(other.0))
    }
}

impl PartialOrd for BabyBear {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for BabyBear {
    fn hash<H: Hasher>(&self, state: &mut H) {
        crate::as_canonical_u32(self.0).hash(state);
    }
}

impl fmt::Display for BabyBear {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::as_canonical_u32(self.0).fmt(f)
    }
}

#[cfg(feature = "serde")]
impl serde::Serialize for BabyBear {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if serializer.is_human_readable() {
            serializer.serialize_u32(self.0)
        } else {
            self.0.to_le_bytes().serialize(serializer)
        }
    }
}

#[cfg(feature = "serde")]
impl<'de> serde::Deserialize<'de> for BabyBear {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = if deserializer.is_human_readable() {
            u32::deserialize(deserializer)?
        } else {
            u32::from_le_bytes(<[u8; 4]>::deserialize(deserializer)?)
        };
        Self::from_montgomery(value)
            .ok_or_else(|| serde::de::Error::custom("Value is out of range"))
    }
}

#[cfg(feature = "bytemuck")]
// SAFETY: The zero word represents the additive identity.
unsafe impl bytemuck::Zeroable for BabyBear {}

#[cfg(feature = "bytemuck")]
// SAFETY: BabyBear is transparent over an initialized u32 without padding.
unsafe impl bytemuck::NoUninit for BabyBear {}

#[cfg(any(feature = "rand", all(test, feature = "plonky3")))]
impl rand::distr::Distribution<BabyBear> for rand::distr::StandardUniform {
    fn sample<R: rand::Rng + ?Sized>(&self, rng: &mut R) -> BabyBear {
        loop {
            if let Some(value) = BabyBear::from_montgomery(rng.next_u32() >> 1) {
                return value;
            }
        }
    }
}
