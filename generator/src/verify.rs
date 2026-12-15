use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;
use stark_field_gen::config::{Architecture, Config};
use stark_field_gen::manifest::{
    collate_configured, configured_inputs_digest, BabyBearConstants, Collated, BABYBEAR_MUL,
    P0_REQUIRED,
};

pub struct Error {
    pub code: u8,
    pub message: String,
}

impl Error {
    pub fn verification(error: impl ToString) -> Self {
        Self {
            code: 1,
            message: error.to_string(),
        }
    }

    pub fn config(error: impl ToString) -> Self {
        Self {
            code: 2,
            message: error.to_string(),
        }
    }

    pub fn environment(error: impl ToString) -> Self {
        Self {
            code: 4,
            message: error.to_string(),
        }
    }
}

pub struct Verified {
    pub revision: String,
    pub manifest: Value,
    pub ops: Vec<Collated>,
    pub constants: BabyBearConstants,
}

pub fn require_scalar_babybear(config: &Config) -> Result<(), Error> {
    require_babybear(config, false)
}

pub fn require_babybear(config: &Config, allow_native_packing: bool) -> Result<(), Error> {
    if config.field.modulus != BABYBEAR_MUL.modulus {
        return Err(Error::verification(
            "no certificates are available for field.modulus",
        ));
    }
    let architectures = &config.targets.architectures;
    let supports_packing = allow_native_packing
        && architectures.contains(&Architecture::Fallback)
        && !architectures.contains(&Architecture::Avx512);
    if architectures != &[Architecture::Fallback] && !supports_packing {
        return Err(Error::verification(
            "only fallback has certificates for targets.architectures",
        ));
    }
    let i = &config.integrations;
    if i.plonky3_compat || i.serde || i.bytemuck || i.rand || i.generate_benches {
        return Err(Error::verification(
            "the current scalar crate does not provide the requested integrations",
        ));
    }
    Ok(())
}

pub fn run(config: &[u8]) -> Result<Verified, Error> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let lake = |args: &[&str]| {
        let mut command = Command::new("lake");
        command
            .current_dir(&repo)
            .args(args)
            .env_remove("SFG_GENERATOR_REV");
        command
    };
    checked(lake(&["--version"]), 4)?;
    let revision = checked(
        {
            let mut git = Command::new("git");
            git.current_dir(&repo).args(["rev-parse", "HEAD"]);
            git
        },
        4,
    )?;
    let revision = String::from_utf8_lossy(&revision.stdout).trim().to_owned();

    let mut temp = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        temp.permissions(fs::Permissions::from_mode(0o700));
    }
    let temp = temp
        .prefix("stark-field-gen-verify-")
        .tempdir()
        .map_err(Error::environment)?;
    let config_file = temp.path().join("field_spec.toml");
    fs::write(&config_file, config).map_err(Error::environment)?;
    let output = temp.path().join("manifest");
    let before = configured_inputs_digest(&repo, config).map_err(Error::verification)?;

    checked(lake(&["-H", "build"]), 1)?;
    checked(lake(&["-H", "exe", "axiomcheck"]), 1)?;
    let mut manifest = lake(&["-H", "exe", "manifest"]);
    manifest
        .args([&output, &config_file])
        .env("SFG_GENERATOR_REV", &revision);
    checked(manifest, 1)?;
    let after = configured_inputs_digest(&repo, config).map_err(Error::verification)?;
    if before != after {
        return Err(Error::verification(
            "verification inputs changed while Lean was running",
        ));
    }

    let collated = collate_configured(&output, &repo, &revision, P0_REQUIRED, config)
        .map_err(Error::verification)?;
    let constants = collated
        .manifest
        .baby_bear_constants
        .ok_or_else(|| Error::verification("verified manifest is missing BabyBear constants"))?;
    constants.check().map_err(Error::verification)?;
    let manifest = serde_json::from_slice(&collated.bytes).map_err(Error::verification)?;

    Ok(Verified {
        revision,
        manifest,
        ops: collated.ops,
        constants,
    })
}

fn checked(mut command: Command, failure: u8) -> Result<Output, Error> {
    let command_line = format!("{command:?}");
    let output = command
        .output()
        .map_err(|error| Error::environment(format!("{command_line}: {error}")))?;
    if !output.status.success() {
        return Err(Error {
            code: failure,
            message: format!(
                "{command_line} failed ({})\n{}{}",
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            ),
        });
    }
    Ok(output)
}
