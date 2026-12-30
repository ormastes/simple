//! Verified core-C archive for the uncached single-file native executable path.
//! The caller chooses a trusted capsule directory. Its manifest binds the archive
//! checksum, build status and host target. This is an integrity check, not a
//! signature or certification of the archive producer. Admission does not
//! enable typed closure lowering or select this runtime in the JIT.
use std::{
    collections::HashSet,
    fs,
    path::{Path, PathBuf},
};

use object::{Object, ObjectSection, ObjectSymbol};
use ring::digest::{digest, SHA256};

const FAMILY: &[&str] = &[
    "rt_seed_closure_abi_v1",
    "rt_closure_new",
    "rt_closure_new_text_borrow",
    "rt_closure_borrows_text",
    "rt_closure_get_capture",
    "rt_closure_set_capture",
    "rt_closure_func_ptr",
    "rt_closure_unscoped",
    "rt_closure_release_fresh",
    "rt_string_new",
    "rt_string_new_literal",
    "rt_string_concat",
    "rt_string_len",
    "rt_string_char_count",
    "rt_slice_text_bytes",
    "rt_string_slice_fresh",
    "rt_string_free",
    "rt_string_unscoped",
    "rt_string_release_fresh",
    "rt_rc_share",
    "rt_rc_retain",
    "rt_rc_release",
    "rt_rc_count",
    "rt_num_box_rc_share_fresh",
    "rt_num_box_rc_retain",
    "rt_num_box_rc_release",
    "rt_transient_array_scope_begin",
    "rt_transient_array_scope_end",
    "rt_session_heap_begin",
    "rt_session_heap_end",
    "rt_heap_registry_count",
    "spl_init_args",
    "rt_set_args",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PinnedClosureLayout {
    pub(crate) heap_tag_mask: u64,
    pub(crate) heap_tag_value: u64,
    pub(crate) kind_offset: i32,
    pub(crate) count_offset: i32,
    pub(crate) captures_offset: i32,
    pub(crate) closure_kind: u8,
}

fn parse_closure_layout(obj: &object::File<'_>, symbol: &object::Symbol<'_, '_>) -> Option<PinnedClosureLayout> {
    let section_index = symbol.section_index()?;
    let section = obj.section_by_index(section_index).ok()?;
    let sec_data = section.data().ok()?;
    let start = usize::try_from(symbol.address().checked_sub(section.address())?).ok()?;
    let size = usize::try_from(symbol.size()).ok()?;
    if size < 40 {
        return None;
    }
    let bytes = sec_data.get(start..start + 40)?;
    let abi_version = u32::from_le_bytes(bytes[0..4].try_into().ok()?);
    let struct_size = u32::from_le_bytes(bytes[4..8].try_into().ok()?);
    if abi_version != 1 || struct_size < 40 {
        return None;
    }
    let heap_tag_mask = u64::from_le_bytes(bytes[8..16].try_into().ok()?);
    let heap_tag_value = u64::from_le_bytes(bytes[16..24].try_into().ok()?);
    let kind_offset = i32::try_from(u32::from_le_bytes(bytes[24..28].try_into().ok()?)).ok()?;
    let count_offset = i32::try_from(u32::from_le_bytes(bytes[28..32].try_into().ok()?)).ok()?;
    let captures_offset = i32::try_from(u32::from_le_bytes(bytes[32..36].try_into().ok()?)).ok()?;
    let closure_kind = bytes[36];
    let count_is_64bit = bytes[37];
    let st_recent_len = bytes[38];
    let has_single_threaded = bytes[39];
    if heap_tag_mask == 0 || count_is_64bit != 1 || st_recent_len != 4 || has_single_threaded != 1 {
        return None;
    }
    Some(PinnedClosureLayout {
        heap_tag_mask,
        heap_tag_value,
        kind_offset,
        count_offset,
        captures_offset,
        closure_kind,
    })
}

pub(crate) struct NativeCapsule {
    dir: PathBuf,
    manifest: String,
    archive_hash: String,
    archive: Vec<u8>,
    float_add_family: bool,
    pub(crate) float_fold_family: bool,
    pub(crate) closure_fast_layout: Option<PinnedClosureLayout>,
}

impl std::fmt::Debug for NativeCapsule {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NativeCapsule")
            .field("dir", &self.dir)
            .field("sha256", &self.archive_hash)
            .finish()
    }
}

fn sha256(bytes: &[u8]) -> String {
    digest(&SHA256, bytes)
        .as_ref()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

impl NativeCapsule {
    pub(crate) const FLOAT_ADD_FAMILY: &[&str] = &[
        "rt_any_add", "rt_value_float", "rt_value_is_float", "rt_value_as_float",
        "rt_float_unscoped_token", "rt_float_release_fresh", "rt_float_release_fresh_unless_returned",
        "rt_closure_func_ptr", "rt_seed_closure_abi_v1",
    ];

    pub(crate) const FOLD_QUERY: &str = "rt_seed_can_wrap_float_fold_v1";
    pub(crate) const FLOAT_FOLD_FAMILY: &[&str] = &[
        Self::FOLD_QUERY, "rt_array_reduce", "rt_array_len", "rt_closure_boundary_facts", "rt_closure_new", "rt_closure_get_capture",
        "rt_closure_set_capture", "rt_closure_set_boundary_facts", "rt_closure_release_fresh",
    ];

    pub(crate) fn owns_float_add(&self) -> bool { self.float_add_family }

    pub(crate) fn check_float_owners(emitted: &[u8], fold: bool) -> Result<(), String> {
        let object = object::File::parse(emitted).map_err(|e| e.to_string())?;
        for sym in object.symbols().filter(|s| s.is_global() && !s.is_undefined()) {
            let name = sym.name().map_err(|e| e.to_string())?;
            if Self::FLOAT_ADD_FAMILY.contains(&name) || (fold && Self::FLOAT_FOLD_FAMILY.contains(&name)) {
                return Err(format!("emitted object replaces an admitted float provider: {name}"));
            }
        }
        Ok(())
    }

    pub(crate) fn open(dir: &Path) -> Result<Self, String> {
        let dir = dir.canonicalize().map_err(|e| format!("{}: {e}", dir.display()))?;
        let manifest = fs::read_to_string(dir.join("capsule.manifest")).map_err(|e| e.to_string())?;
        let field = |key: &str| -> Result<&str, String> {
            let mut vals = manifest
                .lines()
                .filter_map(|l| l.split_once('='))
                .filter(|(k, _)| *k == key);
            match (vals.next(), vals.next()) {
                (Some((_, v)), None) => Ok(v),
                _ => Err(format!("missing or duplicate capsule manifest field {key}")),
            }
        };
        if field("schema")? != "core-c-bootstrap-runtime-capsule-v1"
            || field("status")? != "pass"
            || field("platform")? != "Linux"
            || field("arch")? != std::env::consts::ARCH
        {
            return Err("capsule is not a passing host Linux core-C archive".into());
        }
        let bytes = fs::read(dir.join("libsimple_runtime.a")).map_err(|e| e.to_string())?;
        let archive_hash = sha256(&bytes);
        if field("archive_sha256")? != archive_hash || field("repeat_archive_sha256")? != archive_hash {
            return Err("core-C capsule archive checksum mismatch".into());
        }
        let host_arch = match std::env::consts::ARCH {
            "x86_64" => object::Architecture::X86_64,
            "aarch64" => object::Architecture::Aarch64,
            other => return Err(format!("unsupported core-C capsule architecture {other}")),
        };
        let archive = object::read::archive::ArchiveFile::parse(&*bytes).map_err(|e| e.to_string())?;
        let mut found = HashSet::new();
        let mut float_providers = HashSet::new();
        let mut float_family_valid = true;
        let mut fold_family_valid = true;
        let mut fold_providers = HashSet::new();
        let mut closure_fast_recent = false;
        let mut closure_fast_layout = None;
        let mut native_members = 0;
        for member in archive.members() {
            let member = member.map_err(|e| e.to_string())?;
            if member.name() == b"runtime_native.o" { native_members += 1; }
            let data = member.data(&*bytes).map_err(|e| e.to_string())?;
            let obj = object::File::parse(data).map_err(|e| e.to_string())?;
            if obj.format() != object::BinaryFormat::Elf
                || obj.architecture() != host_arch
                || obj.kind() != object::ObjectKind::Relocatable
            {
                return Err("core-C capsule contains a member for a different target or object format".into());
            }
            for symbol in obj.symbols().filter(|s| s.is_definition() && s.is_global()) {
                let name = symbol.name().map_err(|e| e.to_string())?;
                if Self::FLOAT_ADD_FAMILY.contains(&name) {
                    float_family_valid &= member.name() == b"runtime_native.o" && !symbol.is_weak()
                        && symbol.kind() == object::SymbolKind::Text && float_providers.insert(name);
                }
                if Self::FLOAT_FOLD_FAMILY.contains(&name) {
                    fold_family_valid &= member.name() == b"runtime_native.o" && !symbol.is_weak()
                        && symbol.kind() == object::SymbolKind::Text && fold_providers.insert(name);
                }
                if name == "rt_seed_closure_st_recent_v1"
                    && member.name() == b"runtime_native.o"
                    && !symbol.is_weak()
                    && symbol.kind() == object::SymbolKind::Data
                {
                    closure_fast_recent = true;
                }
                if name == "rt_seed_closure_layout_v1"
                    && member.name() == b"runtime_native.o"
                    && !symbol.is_weak()
                    && symbol.kind() == object::SymbolKind::Data
                {
                    closure_fast_layout = parse_closure_layout(&obj, &symbol);
                }
                if FAMILY.contains(&name)
                    && (member.name() != b"runtime_native.o"
                        || symbol.kind() != object::SymbolKind::Text
                        || !found.insert(name))
                {
                    return Err(format!("ambiguous or unexpected capsule provider for {name}"));
                }
            }
        }
        for name in FAMILY {
            if !found.contains(name) {
                return Err(format!("missing capsule provider for {name}"));
            }
        }
        Ok(Self {
            dir,
            manifest,
            archive_hash,
            float_fold_family: native_members == 1 && fold_family_valid && fold_providers.len() == Self::FLOAT_FOLD_FAMILY.len(),
            float_add_family: native_members == 1 && float_family_valid && float_providers.len() == Self::FLOAT_ADD_FAMILY.len(),
            closure_fast_layout: if native_members == 1 && closure_fast_recent { closure_fast_layout } else { None },
            archive: bytes,
        })
    }

    pub(crate) fn fold_compares_entries(&self, emitted: &[u8]) -> Result<bool, String> {
        if !self.float_fold_family {
            return Ok(false);
        }
        let object = object::File::parse(emitted).map_err(|e| e.to_string())?;
        let Some(query) = object.symbols().find(|s| s.is_undefined() && s.name().ok() == Some(Self::FOLD_QUERY)) else {
            return Ok(false);
        };
        let target = object::RelocationTarget::Symbol(query.index());
        Ok(object.sections().any(|section| section.relocations().any(|(_, relocation)| relocation.target() == target)))
    }

    pub(crate) fn link_input(&self, temp_dir: &Path, emitted: &[u8]) -> Result<PathBuf, String> {
        let object = object::File::parse(emitted).map_err(|e| e.to_string())?;
        for symbol in object.symbols().filter(|s| s.is_definition() && s.is_global()) {
            let name = symbol.name().map_err(|e| e.to_string())?;
            if FAMILY.contains(&name) {
                return Err(format!("module defines a capsule-owned function {name}"));
            }
        }
        self.write_verified_snapshot(temp_dir)
    }

    fn write_verified_snapshot(&self, temp_dir: &Path) -> Result<PathBuf, String> {
        let manifest = fs::read_to_string(self.dir.join("capsule.manifest")).map_err(|e| e.to_string())?;
        let bytes = fs::read(self.dir.join("libsimple_runtime.a")).map_err(|e| e.to_string())?;
        if manifest != self.manifest || sha256(&bytes) != self.archive_hash {
            return Err("core-C capsule changed after admission".into());
        }
        // Only the verified bytes enter the private link directory. Changing
        // the requested file after the final comparison cannot change the link.
        let snapshot = temp_dir.join("verified-core-c.a");
        fs::write(&snapshot, &self.archive).map_err(|e| e.to_string())?;
        Ok(snapshot)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn link_rejects_changes_to_the_admitted_archive_and_manifest() {
        let requested = tempfile::tempdir().unwrap();
        let link_dir = tempfile::tempdir().unwrap();
        let archive = b"original bytes".to_vec();
        let manifest = "original manifest".to_owned();
        let manifest_path = requested.path().join("capsule.manifest");
        let archive_path = requested.path().join("libsimple_runtime.a");
        fs::write(&manifest_path, &manifest).unwrap();
        fs::write(&archive_path, &archive).unwrap();
        let capsule = NativeCapsule {
            dir: requested.path().to_owned(),
            manifest,
            archive_hash: sha256(&archive),
            archive,
            float_add_family: false,
            float_fold_family: false,
            closure_fast_layout: None,
        };
        let snapshot = capsule.write_verified_snapshot(link_dir.path()).unwrap();
        fs::write(&archive_path, b"replacement").unwrap();
        assert!(capsule.write_verified_snapshot(link_dir.path()).is_err());
        assert_eq!(fs::read(&snapshot).unwrap(), capsule.archive);
        fs::write(&archive_path, &capsule.archive).unwrap();
        fs::write(&manifest_path, "changed manifest").unwrap();
        assert!(capsule.write_verified_snapshot(link_dir.path()).is_err());
        fs::remove_file(&archive_path).unwrap();
        assert!(capsule.write_verified_snapshot(link_dir.path()).is_err());
    }
}
