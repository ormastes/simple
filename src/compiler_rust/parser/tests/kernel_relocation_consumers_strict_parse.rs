use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

const CONSUMERS: [&str; 15] = [
    "src/compiler/35.semantics/layer_call_wiring.spl",
    "src/compiler/35.semantics/interface/compile_interface.spl",
    "src/compiler/35.semantics/interface/module_identity.spl",
    "src/compiler/70.backend/backend/static_backend_registry.spl",
    "src/compiler/80.driver/action_graph/artifact_service_bridge.spl",
    "src/compiler/80.driver/action_graph/demand_compile_integration.spl",
    "src/compiler/80.driver/action_graph/scc_publication_ownership.spl",
    "src/compiler/80.driver/cache/package_index_route.spl",
    "src/compiler/80.driver/cache/package_archive_cache.spl",
    "src/compiler/80.driver/demand_mir_evidence_builder.spl",
    "src/compiler/80.driver/demand_mir_integration.spl",
    "src/compiler/80.driver/driver_api_project_build.spl",
    "src/compiler/80.driver/driver_source_pipeline_loading.spl",
    "src/compiler/80.driver/perf/demand_compile_counters.spl",
    "src/compositions/kernel_llvm_cranelift/compiler/driver/bootstrap_k1_selected.spl",
];

fn probe_owner_candidates(repository: &Path, relative_base: &str) -> Option<String> {
    for suffix in [".spl", "/__init__.spl", "/mod.spl"] {
        let candidate = format!("{relative_base}{suffix}");
        if repository.join(&candidate).is_file() {
            return Some(candidate);
        }
    }
    None
}

fn resolve_repo_module(repository: &Path, imported_module: &str) -> Option<String> {
    if imported_module == "compiler.backend.codegen_types" {
        let path = "src/compiler/70.backend/backend/codegen_types.spl";
        return repository.join(path).is_file().then(|| path.to_string());
    }
    if let Some(rest) = imported_module.strip_prefix("std.common.") {
        return probe_owner_candidates(repository, &format!("src/lib/common/{}", rest.replace('.', "/")));
    }
    if imported_module == "std.file_system" {
        return probe_owner_candidates(repository, "src/lib/nogc_sync_mut/file_system");
    }
    if imported_module == "std.io_runtime" {
        return probe_owner_candidates(repository, "src/lib/nogc_sync_mut/io_runtime");
    }
    if let Some(rest) = imported_module
        .strip_prefix("std.")
        .or_else(|| imported_module.strip_prefix("lib."))
    {
        let tail = rest.replace('.', "/");
        for prefix in [
            "src/lib/",
            "src/lib/nogc_sync_mut/",
            "src/lib/nogc_async_mut/",
            "src/lib/common/",
        ] {
            if let Some(found) = probe_owner_candidates(repository, &format!("{prefix}{tail}")) {
                return Some(found);
            }
        }
        return None;
    }
    if let Some(rest) = imported_module.strip_prefix("common.") {
        return probe_owner_candidates(repository, &format!("src/lib/common/{}", rest.replace('.', "/")));
    }
    if let Some(rest) = imported_module.strip_prefix("compiler.") {
        let (layer, tail) = match rest.split_once('.') {
            Some((l, t)) => (l, Some(t.replace('.', "/"))),
            None => (rest, None),
        };
        let compiler_dir = repository.join("src/compiler");
        let mut layer_dir: Option<String> = None;
        if let Ok(entries) = fs::read_dir(&compiler_dir) {
            let mut dirs: Vec<String> = entries
                .filter_map(|e| e.ok())
                .filter(|e| e.path().is_dir())
                .filter_map(|e| e.file_name().into_string().ok())
                .filter(|name| {
                    name == layer
                        || (name.len() > 3
                            && name.as_bytes()[0].is_ascii_digit()
                            && name.as_bytes()[1].is_ascii_digit()
                            && name.as_bytes()[2] == b'.'
                            && &name[3..] == layer)
                })
                .collect();
            dirs.sort();
            layer_dir = dirs.into_iter().next();
        }
        let layer_dir = layer_dir?;
        let base = match tail {
            Some(t) if !t.is_empty() => format!("src/compiler/{layer_dir}/{t}"),
            _ => format!("src/compiler/{layer_dir}"),
        };
        return probe_owner_candidates(repository, &base);
    }
    None
}

fn collect_consumer_canonical_owners(repository: &Path) -> BTreeSet<String> {
    let mut owners = BTreeSet::new();
    for consumer in CONSUMERS {
        let path = repository.join(consumer);
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("failed to read {}: {error}", path.display()));
        for line in source.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let raw = match parts.as_slice() {
                ["use", "lazy", target, ..] => *target,
                ["use", target, ..] => *target,
                ["export", "use", "lazy", target, ..] => *target,
                ["export", "use", target, ..] => *target,
                _ => continue,
            };
            let trimmed = raw
                .split(".{")
                .next()
                .unwrap_or(raw)
                .trim_end_matches('.')
                .trim_end_matches(".*");
            let resolved = resolve_repo_module(repository, trimmed).or_else(|| {
                trimmed
                    .rsplit_once('.')
                    .and_then(|(parent, _)| resolve_repo_module(repository, parent))
            });
            let owner = resolved.unwrap_or_else(|| {
                panic!("unresolved consumer import `{trimmed}` in {consumer}")
            });
            owners.insert(owner);
        }
    }
    owners
}

#[test]
fn stage2_failure_consumers_parse_strictly() {
    let repository = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    for relative in CONSUMERS {
        let path = repository.join(relative);
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("failed to read {}: {error}", path.display()));
        simple_parser::Parser::new(&source)
            .parse()
            .unwrap_or_else(|error| panic!("{relative} must parse strictly: {error:?}"));
    }

    let canonical_owners: BTreeSet<String> = match std::env::var("KERNEL_RELOCATION_OWNER_MANIFEST") {
        Ok(owner_manifest) => {
            let owner_paths = fs::read_to_string(&owner_manifest)
                .unwrap_or_else(|error| panic!("failed to read {owner_manifest}: {error}"));
            let lines: Vec<String> = owner_paths
                .lines()
                .filter(|line| !line.is_empty())
                .map(str::to_string)
                .collect();
            let set: BTreeSet<String> = lines.iter().cloned().collect();
            assert_eq!(set.len(), lines.len(), "owner manifest must not contain duplicate entries");
            assert!(
                set.len() >= 65,
                "owner manifest must cover at least the 65 relocated canonical owners, got {}",
                set.len()
            );
            set
        }
        Err(_) => {
            let set = collect_consumer_canonical_owners(&repository);
            assert!(
                set.len() >= 65,
                "resolved canonical owners must cover at least 65 modules, got {}",
                set.len()
            );
            set
        }
    };

    for relative in canonical_owners {
        let path = repository.join(&relative);
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("failed to read {}: {error}", path.display()));
        simple_parser::Parser::new(&source)
            .parse()
            .unwrap_or_else(|error| panic!("{relative} canonical owner must parse strictly: {error:?}"));
    }
}
