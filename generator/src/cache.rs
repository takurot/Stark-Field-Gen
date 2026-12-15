use std::fs;
use std::io;
use std::path::Path;

use serde::{Deserialize, Serialize};

#[derive(Debug, Deserialize, Serialize)]
pub struct Bundle {
    pub manifest: Vec<u8>,
    pub axioms: Vec<u8>,
    pub ir: Vec<(String, Vec<u8>)>,
}

impl Bundle {
    pub fn restore(self, output: &Path) -> io::Result<()> {
        fs::create_dir_all(output.join("ir"))?;
        for (name, bytes) in self.ir {
            if !name.ends_with(".json") || name.contains(['/', '\\', '\0']) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid cached IR path",
                ));
            }
            fs::write(output.join("ir").join(name), bytes)?;
        }
        fs::write(output.join("axioms.json"), self.axioms)?;
        fs::write(output.join("manifest.json"), self.manifest)
    }
}

#[cfg(unix)]
mod local {
    use std::fs::{DirBuilder, File};
    use std::io::{self, Read, Write};
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    use std::path::{Path, PathBuf};
    use std::process::Command;

    use hmac::{Hmac, KeyInit, Mac};
    use sha2::Sha256;

    use super::Bundle;

    const MAX_RECORD: usize = 16 * 1024 * 1024;
    const TAG_LEN: usize = 32;

    pub struct Cache {
        root: PathBuf,
        uid: u32,
        machine: String,
    }

    impl Cache {
        pub fn open() -> Option<Self> {
            let home = PathBuf::from(std::env::var_os("HOME")?)
                .canonicalize()
                .ok()?;
            let uid = Command::new("/usr/bin/id").arg("-u").output().ok()?;
            if !uid.status.success() {
                return None;
            }
            let uid = std::str::from_utf8(&uid.stdout).ok()?.trim().parse().ok()?;
            let meta = home.metadata().ok()?;
            if !meta.is_dir() || meta.uid() != uid || meta.mode() & 0o022 != 0 {
                return None;
            }
            let root = home.join(".stark-field-gen-cache-v1");
            let machine = machine_id()?;
            match DirBuilder::new().mode(0o700).create(&root) {
                Ok(()) => {}
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(_) => return None,
            }
            let meta = root.symlink_metadata().ok()?;
            (meta.is_dir() && meta.uid() == uid && meta.mode() & 0o077 == 0).then_some(Self {
                root,
                uid,
                machine,
            })
        }

        fn read(&self, path: &Path, limit: usize) -> Option<Vec<u8>> {
            let meta = path.symlink_metadata().ok()?;
            if !meta.is_file() || meta.uid() != self.uid || meta.mode() & 0o077 != 0 {
                return None;
            }
            let mut bytes = Vec::new();
            File::open(path)
                .ok()?
                .take(limit as u64 + 1)
                .read_to_end(&mut bytes)
                .ok()?;
            (bytes.len() <= limit).then_some(bytes)
        }

        fn tagger(&self, secret: &[u8], key: &str, body: &[u8]) -> Hmac<Sha256> {
            let mut mac =
                Hmac::<Sha256>::new_from_slice(secret).expect("HMAC accepts any key length");
            mac.update(b"stark-field-gen-cache-v1\0");
            mac.update(self.machine.as_bytes());
            mac.update(b"\0");
            mac.update(key.as_bytes());
            mac.update(b"\0");
            mac.update(body);
            mac
        }

        fn secret(&self, create: bool) -> Option<Vec<u8>> {
            let path = self.root.join("issuer");
            if let Some(secret) = self.read(&path, TAG_LEN).filter(|key| key.len() == TAG_LEN) {
                return Some(secret);
            }
            if !create {
                return None;
            }
            let mut secret = [0; TAG_LEN];
            getrandom::fill(&mut secret).ok()?;
            let mut tmp = tempfile::NamedTempFile::new_in(&self.root).ok()?;
            tmp.write_all(&secret).ok()?;
            let _ = tmp.persist_noclobber(&path);
            self.read(&path, TAG_LEN).filter(|key| key.len() == TAG_LEN)
        }

        pub fn load(&self, key: &str) -> Option<Bundle> {
            let secret = self.secret(false)?;
            let data = self.read(&self.root.join(key), MAX_RECORD)?;
            let (tag, body) = data.split_at_checked(TAG_LEN)?;
            self.tagger(&secret, key, body).verify_slice(tag).ok()?;
            serde_json::from_slice(body).ok()
        }

        pub fn store(&self, key: &str, bundle: &Bundle) -> Option<()> {
            let secret = self.secret(true)?;
            let body = serde_json::to_vec(bundle).ok()?;
            if body.len() > MAX_RECORD - TAG_LEN {
                return None;
            }
            let mut tmp = tempfile::NamedTempFile::new_in(&self.root).ok()?;
            tmp.write_all(&self.tagger(&secret, key, &body).finalize().into_bytes())
                .ok()?;
            tmp.write_all(&body).ok()?;
            tmp.persist(self.root.join(key)).ok()?;
            Some(())
        }
    }

    fn machine_id() -> Option<String> {
        #[cfg(target_os = "linux")]
        let identity = std::fs::read_to_string("/etc/machine-id")
            .ok()?
            .trim()
            .to_owned();
        #[cfg(target_os = "macos")]
        let identity = {
            let output = Command::new("/usr/sbin/ioreg")
                .args(["-rd1", "-c", "IOPlatformExpertDevice"])
                .output()
                .ok()?;
            if !output.status.success() {
                return None;
            }
            let text = String::from_utf8(output.stdout).ok()?;
            text.lines()
                .find_map(|line| {
                    line.trim()
                        .strip_prefix("\"IOPlatformUUID\" = \"")?
                        .strip_suffix('"')
                })?
                .to_owned()
        };
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let identity = String::new();
        let identity = identity.replace('-', "");
        (identity.len() == 32
            && identity.bytes().all(|c| c.is_ascii_hexdigit())
            && identity.bytes().any(|c| c != b'0'))
        .then_some(identity)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::fs;
        use std::os::unix::fs::PermissionsExt;

        #[test]
        fn only_intact_records_from_the_local_issuer_are_reused() {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().to_owned();
            let uid = root.metadata().unwrap().uid();
            let local = Cache {
                root: root.clone(),
                uid,
                machine: "1111".into(),
            };
            let foreign = Cache {
                root: root.clone(),
                uid,
                machine: "2222".into(),
            };
            let bundle = Bundle {
                axioms: br#"{"version":1,"declarations":[]}"#.to_vec(),
                manifest: b"manifest".to_vec(),
                ir: vec![],
            };
            assert!(local.load("key").is_none());
            local.store("key", &bundle).unwrap();
            assert_eq!(local.load("key").unwrap().manifest, bundle.manifest);
            assert!(foreign.load("key").is_none());
            fs::copy(root.join("key"), root.join("other")).unwrap();
            assert!(local.load("other").is_none());
            fs::set_permissions(root.join("key"), fs::Permissions::from_mode(0o644)).unwrap();
            assert!(local.load("key").is_none());
            fs::set_permissions(root.join("key"), fs::Permissions::from_mode(0o600)).unwrap();
            let mut data = fs::read(root.join("key")).unwrap();
            *data.last_mut().unwrap() ^= 1;
            fs::write(root.join("key"), data).unwrap();
            assert!(local.load("key").is_none());
        }
    }
}

#[cfg(unix)]
pub use local::Cache;
