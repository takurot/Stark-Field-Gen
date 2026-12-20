use serde::{de, Deserialize, Deserializer};

use crate::manifest::BABYBEAR_MUL;

const PRESETS: [(&str, u64); 4] = [
    ("BabyBear", BABYBEAR_MUL.modulus),
    ("KoalaBear", 0x7f00_0001),
    ("Mersenne31", 0x7fff_ffff),
    ("Goldilocks", 0xffff_ffff_0000_0001),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub package: Package,
    pub field: Field,
    pub targets: Targets,
    pub integrations: Integrations,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Package {
    pub name: String,
    pub version: String,
    pub edition: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Field {
    pub name: String,
    #[serde(deserialize_with = "parse_modulus")]
    pub modulus: u64,
    pub representation: Representation,
}

impl Field {
    /// Whether this field requires a custom certificate, after configuration validation.
    pub fn is_custom(&self) -> bool {
        !PRESETS.iter().any(|&(_, modulus)| modulus == self.modulus)
    }
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Representation {
    Montgomery,
    NonCanonical,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Targets {
    pub architectures: Vec<Architecture>,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Hash)]
#[serde(rename_all = "lowercase")]
pub enum Architecture {
    Avx2,
    Avx512,
    Neon,
    Fallback,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Integrations {
    pub plonky3_compat: bool,
    pub serde: bool,
    pub bytemuck: bool,
    pub rand: bool,
    pub generate_benches: bool,
}

fn parse_modulus<'de, D: Deserializer<'de>>(input: D) -> Result<u64, D::Error> {
    let value = String::deserialize(input)?;
    let (digits, radix) = value
        .strip_prefix("0x")
        .map_or((value.as_str(), 10), |digits| (digits, 16));
    u64::from_str_radix(digits, radix)
        .map_err(|_| de::Error::custom("field.modulus must be a decimal or 0x-prefixed u64 string"))
}

pub fn valid_package_name(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

impl Config {
    pub fn parse(input: &str) -> Result<Self, String> {
        let config: Self = toml::from_str(input).map_err(|error| error.to_string())?;
        config.validate()?;
        Ok(config)
    }

    fn validate(&self) -> Result<(), String> {
        let p = self.field.modulus;
        let preset = PRESETS.iter().find(|&&(_, modulus)| modulus == p);
        let representation = match preset.map(|&(name, _)| name) {
            Some("Mersenne31" | "Goldilocks") => Representation::NonCanonical,
            Some(_) => Representation::Montgomery,
            None if (1 << 30) < p && p < (1 << 31) => {
                if p.is_multiple_of(2)
                    || (3..)
                        .step_by(2)
                        .take_while(|d| d * d <= p)
                        .any(|d| p.is_multiple_of(d))
                {
                    return Err("field.modulus must be prime".into());
                }
                Representation::Montgomery
            }
            None => return Err("field.modulus must be a preset or a 31-bit prime".into()),
        };
        if let Some(&(_, expected)) = PRESETS.iter().find(|&&(name, _)| name == self.field.name) {
            if p != expected {
                return Err(format!(
                    "field.name {:?} requires field.modulus {expected:#x}",
                    self.field.name
                ));
            }
        }
        if self.field.representation != representation {
            let required = match representation {
                Representation::Montgomery => "montgomery",
                Representation::NonCanonical => "non_canonical",
            };
            return Err(format!(
                "field.representation must be {required} for field.modulus {p:#x}"
            ));
        }
        if self.integrations.plonky3_compat && !self.integrations.serde {
            return Err(
                "integrations.serde must be true when integrations.plonky3_compat is true".into(),
            );
        }

        if !valid_package_name(&self.package.name) {
            return Err("package.name must start with an ASCII letter and contain only ASCII letters, digits, hyphens or underscores".into());
        }
        semver::Version::parse(&self.package.version)
            .map_err(|error| format!("package.version: {error}"))?;
        if !matches!(
            self.package.edition.as_str(),
            "2015" | "2018" | "2021" | "2024"
        ) {
            return Err("package.edition must be 2015, 2018, 2021 or 2024".into());
        }

        let targets = &self.targets.architectures;
        if targets.is_empty()
            || targets
                .iter()
                .enumerate()
                .any(|(i, target)| targets[..i].contains(target))
        {
            return Err(
                "targets.architectures must contain at least one backend and no duplicates".into(),
            );
        }
        Ok(())
    }

    pub fn storage_bits(&self) -> u32 {
        if u32::try_from(self.field.modulus).is_ok() {
            32
        } else {
            64
        }
    }
}
