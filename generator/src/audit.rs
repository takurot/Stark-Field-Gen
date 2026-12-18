use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Read};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use rustix::fd::AsFd;
use rustix::fs::{self as unix, AtFlags, Dir, FileType, Mode, OFlags, Stat};

use crate::{read_config, verify, write_configured};
use verify::Error;

fn mismatch(error: impl ToString) -> Error {
    Error {
        code: 3,
        message: error.to_string(),
    }
}

pub fn run(args: &[&str]) -> Result<(), Error> {
    let mut crate_path = None;
    let mut config_path = None;
    let mut revision = None;
    let mut conformance = None;
    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        let slot = match flag {
            "--crate" => &mut crate_path,
            "--config" => &mut config_path,
            "--generator-rev" => &mut revision,
            "--conformance-dir" => &mut conformance,
            _ => return Err(Error::config(format!("unexpected audit flag {flag:?}"))),
        };
        let value = args
            .next()
            .filter(|value| !value.starts_with("--"))
            .ok_or_else(|| Error::config(format!("{flag} needs a value")))?;
        if slot.replace(value).is_some() {
            return Err(Error::config(format!("{flag} given twice")));
        }
    }
    let target = Path::new(crate_path.ok_or_else(|| Error::config("--crate is required"))?);
    let revision = revision.ok_or_else(|| Error::config("--generator-rev is required"))?;
    if !(revision.len() == 40 && revision.bytes().all(|b| b.is_ascii_hexdigit())) {
        return Err(Error::config(
            "--generator-rev must be a full Git commit ID",
        ));
    }
    let (input, config) =
        read_config(config_path.ok_or_else(|| Error::config("--config is required"))?)?;
    verify::require_supported_field(&config)?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let git = |args: &[&str]| {
        Command::new("git")
            .current_dir(&repo)
            .args(args)
            .output()
            .map_err(Error::environment)
    };
    let head = git(&["rev-parse", "HEAD"])?;
    if !head.status.success() {
        return Err(Error::environment("cannot identify the generator checkout"));
    }
    if String::from_utf8_lossy(&head.stdout).trim() != revision {
        return Err(Error::verification(
            "generator checkout differs from --generator-rev",
        ));
    }
    if !git(&["diff", "--quiet", "HEAD", "--"])?.status.success() {
        return Err(Error::verification(
            "generator checkout has tracked changes",
        ));
    }

    let verified = verify::run(input.as_bytes(), true)?;
    if verified.revision != revision {
        return Err(Error::verification(
            "generator revision changed during verification",
        ));
    }
    let home = std::env::home_dir().ok_or_else(|| Error::environment("HOME is unavailable"))?;
    let home = home.canonicalize().map_err(Error::environment)?;
    require_trusted_ancestry(&home)?;
    let temp = tempfile::Builder::new()
        .prefix(".stark-field-gen-audit-")
        .tempdir_in(&home)
        .map_err(Error::environment)?;
    let root = temp.path().canonicalize().map_err(Error::environment)?;
    let regenerated = root.join("regenerated");
    write_configured(
        &input,
        &config,
        conformance.map(Path::new),
        &regenerated,
        Ok(verified),
        false,
    )?;
    let expected =
        Snapshot::read(&regenerated, usize::MAX, usize::MAX).map_err(Error::environment)?;
    let actual = Snapshot::read(target, expected.entries.len(), expected.bytes)
        .map_err(|error| mismatch(format!("{}: {error}", target.display())))?;
    if let Some(path) = expected.difference(&actual) {
        return Err(mismatch(format!("crate differs at {}", path.display())));
    }
    let tested = root.join("tested");
    expected.write_copy(&tested).map_err(Error::environment)?;
    test_copy(&repo, &root, &tested)?;
    println!("audit passed for {}", target.display());
    Ok(())
}

#[derive(Default)]
struct Snapshot {
    entries: BTreeMap<PathBuf, Option<Vec<u8>>>,
    bytes: usize,
}

impl Snapshot {
    fn read(root: &Path, max_entries: usize, max_bytes: usize) -> io::Result<Self> {
        let root: PathBuf = root.components().collect();
        let directory = unix::open(root, dir_flags(), Mode::empty())?;
        let mut result = Self::default();
        result.scan(&directory, Path::new(""), max_entries, max_bytes)?;
        Ok(result)
    }

    fn scan(
        &mut self,
        directory: impl AsFd,
        relative: &Path,
        max_entries: usize,
        max_bytes: usize,
    ) -> io::Result<()> {
        let before = unix::fstat(&directory)?;
        for item in Dir::read_from(&directory)? {
            let item = item?;
            let name = item.file_name();
            if matches!(name.to_bytes(), b"." | b"..") {
                continue;
            }
            if self.entries.len() == max_entries {
                return Err(io::Error::other("directory has extra entries"));
            }
            let path = relative.join(OsStr::from_bytes(name.to_bytes()));
            let stat = unix::statat(&directory, name, AtFlags::SYMLINK_NOFOLLOW)?;
            match FileType::from_raw_mode(stat.st_mode) {
                FileType::Directory => {
                    let child = unix::openat(&directory, name, dir_flags(), Mode::empty())?;
                    same_object(&stat, &unix::fstat(&child)?)?;
                    self.entries.insert(path.clone(), None);
                    self.scan(child, &path, max_entries, max_bytes)?;
                }
                FileType::RegularFile if stat.st_nlink == 1 => {
                    let flags =
                        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
                    let file = unix::openat(&directory, name, flags, Mode::empty())?;
                    same_object(&stat, &unix::fstat(&file)?)?;
                    let remaining = max_bytes - self.bytes;
                    let mut contents = Vec::new();
                    let file = fs::File::from(file);
                    (&file)
                        .take((remaining as u64).saturating_add(1))
                        .read_to_end(&mut contents)?;
                    same_object(&stat, &unix::fstat(&file)?)?;
                    if contents.len() > remaining {
                        return Err(io::Error::other("crate exceeds regenerated size"));
                    }
                    self.bytes += contents.len();
                    self.entries.insert(path, Some(contents));
                }
                _ => {
                    return Err(io::Error::other(format!(
                        "unsupported entry {}",
                        path.display()
                    )))
                }
            }
        }
        same_object(&before, &unix::fstat(&directory)?)
    }

    fn difference(&self, actual: &Self) -> Option<PathBuf> {
        self.entries
            .keys()
            .chain(actual.entries.keys())
            .find(|&path| self.entries.get(path) != actual.entries.get(path))
            .cloned()
    }

    fn write_copy(&self, out: &Path) -> io::Result<()> {
        fs::create_dir(out)?;
        for (path, contents) in &self.entries {
            let path = out.join(path);
            if let Some(contents) = contents {
                fs::write(path, contents)?;
            } else {
                fs::create_dir(path)?;
            }
        }
        Ok(())
    }
}

fn dir_flags() -> OFlags {
    OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC
}

fn same_object(a: &Stat, b: &Stat) -> io::Result<()> {
    let identity = |s: &Stat| {
        (
            s.st_dev,
            s.st_ino,
            s.st_mode,
            s.st_nlink,
            s.st_size,
            s.st_mtime,
            s.st_mtime_nsec,
            s.st_ctime,
            s.st_ctime_nsec,
        )
    };
    if identity(a) == identity(b) {
        Ok(())
    } else {
        Err(io::Error::other("crate changed while being snapshotted"))
    }
}

fn require_trusted_ancestry(home: &Path) -> Result<(), Error> {
    let owner = rustix::process::geteuid().as_raw();
    for dir in home.ancestors() {
        let metadata = fs::metadata(dir).map_err(Error::environment)?;
        if metadata.mode() & 0o022 != 0 || (metadata.uid() != owner && metadata.uid() != 0) {
            return Err(Error::environment(format!(
                "audit isolation requires a protected ancestor at {}",
                dir.display()
            )));
        }
    }
    Ok(())
}

fn test_copy(repo: &Path, root: &Path, copy: &Path) -> Result<(), Error> {
    // Cargo discovers configuration from its working directory, independently of --manifest-path.
    // Use the filesystem root so neither the generated crate nor any ancestor can supply config.
    let cargo_config = Path::new("/.cargo");
    match fs::symlink_metadata(cargo_config) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(Error::environment(error)),
        Ok(metadata) if metadata.is_dir() => {
            require_trusted_ancestry(cargo_config)?;
            for filename in ["config", "config.toml"] {
                let path = cargo_config.join(filename);
                match fs::symlink_metadata(&path) {
                    Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                    Err(error) => return Err(Error::environment(error)),
                    Ok(_) => {
                        return Err(Error::environment(format!(
                            "unexpected Cargo configuration at {}",
                            path.display()
                        )))
                    }
                }
            }
        }
        Ok(_) => {
            return Err(Error::environment(
                "root Cargo configuration path is not a directory",
            ))
        }
    }
    let tool =
        |name: &str| crate::provenance::pinned_rust_tool(repo, name).map_err(Error::environment);
    let status = Command::new(tool("cargo")?)
        .current_dir("/")
        .env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap_or_default())
        .env("HOME", root)
        .env("CARGO_HOME", root.join("cargo-home"))
        .env("CARGO_TARGET_DIR", root.join("target"))
        .env("RUSTC", tool("rustc")?)
        .env("RUSTDOC", tool("rustdoc")?)
        .args([
            "test",
            "--locked",
            "--all-features",
            "-j",
            "1",
            "--manifest-path",
        ])
        .arg(copy.join("Cargo.toml"))
        .status()
        .map_err(Error::environment)?;
    if status.success() {
        Ok(())
    } else {
        Err(Error::verification(format!(
            "regenerated crate tests failed ({status})"
        )))
    }
}
