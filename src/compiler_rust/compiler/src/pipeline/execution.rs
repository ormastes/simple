//! Interpreter fallback, runtime setup, and execution management.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use simple_common::gc::GcAllocator;
use simple_common::target::{Target, TargetArch};
use simple_parser::ast::{Expr, ImportTarget, Module, Node, Type};
use simple_type::check as type_check;
use tracing::instrument;

use super::core::CompilerPipeline;
use crate::compilability::{analyze_module, boxed_return_functions, CompilabilityMode, CompilabilityStatus};
use crate::error::{codes, CompileError, ErrorContext};
use crate::import_loader::{has_script_statements, load_module_with_imports, load_module_with_imports_for_target};
use crate::interpreter::evaluate_module_with_di_and_aop;
use crate::mir;
use crate::value::FUNC_MAIN;

// Re-export SMF generation functions for backward compatibility
pub use crate::smf_builder::{generate_smf_bytes, generate_smf_bytes_for_target, generate_smf_from_object_for_target};

// Provide the old generate_smf_from_object function for compatibility
pub fn generate_smf_from_object(object_code: &[u8], gc: Option<&Arc<dyn GcAllocator>>) -> Vec<u8> {
    crate::smf_builder::generate_smf_from_object(object_code, gc)
}

/// Detect a top-level `main = <expr>` assignment: the legacy script exit-code
/// idiom exercised throughout `compiler/tests/compile_and_run.rs`. The
/// interpreter runs the whole script and the final value bound to `main`
/// becomes the process exit code.
///
/// Kept as an explicit, narrow carve-out from the script-to-native-`main`
/// synthesis in `compile_module_to_memory_native_with_context` so that
/// historical contract keeps working via the interpreter fallback, while
/// general script statements (e.g. a bare `print(...)` with no `main =`
/// binding) get real codegen instead of a silent no-op stub SMF (bug
/// seed_compile_smf_stub_fail_open_2026-07-17).
fn assigns_to_main(items: &[Node]) -> bool {
    items.iter().any(|item| match item {
        Node::Assignment(assign) => matches!(&assign.target, Expr::Identifier(name) if name == "main"),
        _ => false,
    })
}

/// Section name of the interpreter fallback snapshot a standalone SMF carries
/// when its hybrid transform routed functions to `rt_interp_call`.
pub const INTERP_SNAPSHOT_SECTION_NAME: &str = ".interp_snapshot";

/// Wire version of the `.interp_snapshot` payload record.
const INTERP_SNAPSHOT_VERSION: u64 = 1;

/// Build the `.interp_snapshot` payload for an SMF compiled from `source_path`.
///
/// The record pins the ENTRY source the artifact was compiled from (path +
/// verbatim text). It is the minimum the interpreter needs: at run time the
/// driver re-flattens that entry through the ordinary module loader (the same
/// `load_module_with_imports` the JIT lane seeds from), so `use` imports and
/// the stdlib resolve exactly as they did for the compile. The text travels
/// with the artifact so a moved or edited source cannot silently seed
/// different bodies than the ones the native half was compiled against.
fn interp_snapshot_payload(source_path: &Path) -> Result<Vec<u8>, CompileError> {
    interp_snapshot_payload_with_layouts(source_path, &[])
}

fn interp_snapshot_payload_with_layouts(
    source_path: &Path,
    struct_layouts: &[crate::runtime_bridge::CompiledStructLayout],
) -> Result<Vec<u8>, CompileError> {
    let source = fs::read_to_string(source_path)
        .map_err(|e| CompileError::Io(format!("interp snapshot: cannot read {}: {e}", source_path.display())))?;
    let record = serde_json::json!({
        "version": INTERP_SNAPSHOT_VERSION,
        "path": source_path.display().to_string(),
        "source": source,
        "struct_layouts": struct_layouts,
    });
    Ok(record.to_string().into_bytes())
}

fn collect_compiled_struct_layouts(
    mir_module: &crate::mir::MirModule,
) -> Vec<crate::runtime_bridge::CompiledStructLayout> {
    use crate::hir::{HirType, TypeId, TypeRegistry};
    use crate::runtime_bridge::{CompiledFieldKind, CompiledFieldLayout, CompiledStructLayout};

    fn classify_field_kind(registry: &TypeRegistry, ty: TypeId) -> CompiledFieldKind {
        match ty {
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 => CompiledFieldKind::I64,
            TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => CompiledFieldKind::U64,
            TypeId::F64 => CompiledFieldKind::F64,
            TypeId::F32 => CompiledFieldKind::F32,
            TypeId::BOOL => CompiledFieldKind::Bool,
            TypeId::CHAR => CompiledFieldKind::Char,
            _ => match registry.get(ty) {
                Some(HirType::Int { signedness, .. }) if signedness.is_signed() => CompiledFieldKind::I64,
                Some(HirType::Int { .. }) => CompiledFieldKind::U64,
                Some(HirType::Float { bits: 32 }) => CompiledFieldKind::F32,
                Some(HirType::Float { .. }) => CompiledFieldKind::F64,
                Some(HirType::Bool) => CompiledFieldKind::Bool,
                Some(HirType::Char) => CompiledFieldKind::Char,
                Some(HirType::UnitType { repr, .. }) => classify_field_kind(registry, *repr),
                _ => CompiledFieldKind::Tagged,
            },
        }
    }

    // First-wins vtable symbol per struct name, matching `emit_vtable_data_objects`
    // in `codegen/common_backend.rs`.
    let mut vtable_by_struct: HashMap<&str, &str> = HashMap::new();
    for (_, struct_name, vtable_sym, _, _) in &mir_module.vtable_impls {
        vtable_by_struct
            .entry(struct_name.as_str())
            .or_insert(vtable_sym.as_str());
    }

    let mut layouts = Vec::new();
    for (_, hir_ty) in mir_module.type_registry.iter() {
        let HirType::Struct {
            name,
            fields,
            is_generic_template,
            ..
        } = hir_ty
        else {
            continue;
        };
        if *is_generic_template {
            continue;
        }
        let type_id = crate::codegen::shared::struct_runtime_type_id(name);
        let vtable_symbol = vtable_by_struct.get(name.as_str()).map(|s| (*s).to_string());
        let has_vtable = vtable_symbol.is_some();
        let vtable_shift = if has_vtable { 8u32 } else { 0u32 };
        let field_layouts: Vec<CompiledFieldLayout> = fields
            .iter()
            .enumerate()
            .map(|(index, (fname, fty))| CompiledFieldLayout {
                name: fname.clone(),
                byte_offset: vtable_shift + (index as u32) * 8,
                kind: classify_field_kind(&mir_module.type_registry, *fty),
            })
            .collect();
        let byte_size = (vtable_shift + (fields.len() as u32) * 8).max(8);
        let is_class = mir_module.type_value_kinds.get(name).copied() == Some(false);
        let display_name = crate::interpreter::flatten_owner_source_name(name).to_string();
        layouts.push(CompiledStructLayout {
            canonical_name: name.clone(),
            display_name,
            type_id,
            is_class,
            byte_size,
            has_vtable,
            vtable_symbol,
            vtable_ptr: 0,
            fields: field_layouts,
        });
    }
    layouts
}

/// Re-seed the interpreter definitions from an SMF's `.interp_snapshot`
/// payload so its `rt_interp_call`-routed functions resolve.
///
/// When the pinned entry source still exists on disk with the exact text the
/// snapshot carries, it is flattened in place (relative imports resolve as at
/// compile time). Otherwise the embedded text is materialised in a private
/// temporary directory and flattened from there: stdlib imports still resolve,
/// and a relative import that no longer exists surfaces as the loader's own
/// error rather than a silent `function not found` at the first routed call.
pub fn seed_interpreter_from_smf_snapshot(payload: &[u8]) -> Result<(), CompileError> {
    seed_interpreter_from_smf_snapshot_with_symbols(payload, |_| None)
}

/// Variant of [`seed_interpreter_from_smf_snapshot`] that also resolves
/// exported SMF data symbols (such as struct vtables) via `resolve_symbol`.
pub fn seed_interpreter_from_smf_snapshot_with_symbols<F>(
    payload: &[u8],
    resolve_symbol: F,
) -> Result<(), CompileError>
where
    F: Fn(&str) -> Option<usize>,
{
    let record: serde_json::Value = serde_json::from_slice(payload)
        .map_err(|e| CompileError::Io(format!("interp snapshot: malformed payload: {e}")))?;
    let version = record.get("version").and_then(serde_json::Value::as_u64);
    if version != Some(INTERP_SNAPSHOT_VERSION) {
        return Err(CompileError::Io(format!(
            "interp snapshot: unsupported payload version {version:?} (expected {INTERP_SNAPSHOT_VERSION})"
        )));
    }
    let path = record
        .get("path")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| CompileError::Io("interp snapshot: payload has no entry path".to_string()))?;
    let source = record
        .get("source")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| CompileError::Io("interp snapshot: payload has no entry source".to_string()))?;
    let pinned = PathBuf::from(path);
    let on_disk_matches = fs::read_to_string(&pinned).ok().as_deref() == Some(source);
    // Kept alive until the flattened AST has been taken over by the
    // interpreter state below; dropped (and deleted) on every exit path.
    let mut materialised: Option<tempfile::TempDir> = None;
    let entry = if on_disk_matches {
        pinned
    } else {
        let dir = tempfile::tempdir()
            .map_err(|e| CompileError::Io(format!("interp snapshot: cannot create temp dir: {e}")))?;
        let file_name = pinned
            .file_name()
            .map(|n| n.to_os_string())
            .unwrap_or_else(|| std::ffi::OsString::from("entry.spl"));
        let entry = dir.path().join(file_name);
        fs::write(&entry, source)
            .map_err(|e| CompileError::Io(format!("interp snapshot: cannot materialise entry: {e}")))?;
        materialised = Some(dir);
        entry
    };
    let mut module = load_module_with_imports(&entry, &mut HashSet::new()).map_err(|e| {
        CompileError::Io(format!(
            "interp snapshot: cannot flatten pinned entry {} ({}): {e}",
            entry.display(),
            if on_disk_matches { "on disk" } else { "materialised from the artifact" }
        ))
    })?;
    crate::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut module);
    // The same registry pass `evaluate_module` runs before executing anything:
    // without it the routed body cannot resolve prelude externs (`print`,
    // `rt_*`) and the bridge answers NIL for an error it never printed.
    crate::interpreter::initialize_extern_functions();
    crate::interpreter_sffi::init_interpreter_state(&module.items);
    let mut struct_layouts: Vec<crate::runtime_bridge::CompiledStructLayout> = record
        .get("struct_layouts")
        .cloned()
        .map(serde_json::from_value)
        .transpose()
        .map_err(|e| CompileError::Io(format!("interp snapshot: malformed struct_layouts: {e}")))?
        .unwrap_or_default();
    for layout in &mut struct_layouts {
        layout
            .validate()
            .map_err(|err| CompileError::Io(format!("interp snapshot: invalid struct layout: {err}")))?;
        if let Some(sym) = layout.vtable_symbol.as_deref() {
            layout.vtable_ptr = resolve_symbol(sym)
                .or_else(|| resolve_symbol(&format!("_{sym}")))
                .unwrap_or(0);
        }
    }
    crate::runtime_bridge::replace_compiled_struct_layouts(struct_layouts);
    drop(materialised);
    Ok(())
}

fn generate_linked_smf_from_object(
    object_code: &[u8],
    mir_module: &crate::mir::MirModule,
    interp_snapshot: Option<Vec<u8>>,
) -> Result<Vec<u8>, CompileError> {
    let mut writer = crate::linker::SmfWriter::from_object_code(object_code, mir_module).map_err(|e| {
        CompileError::Codegen(format!(
            "Failed to preserve SMF imports/relocations from object code: {}",
            e
        ))
    })?;
    if let Some(payload) = interp_snapshot {
        writer.add_custom_section(
            INTERP_SNAPSHOT_SECTION_NAME,
            simple_common::smf::SectionType::InterpSnapshot,
            simple_common::smf::SECTION_FLAG_READ,
            payload,
            1,
        );
    }
    let mut buf = Vec::new();
    writer
        .write(&mut buf)
        .map_err(|e| CompileError::Codegen(format!("Failed to write linked SMF: {}", e)))?;
    Ok(buf)
}

fn strip_flattened_import_nodes(module: Module) -> Module {
    let items = module
        .items
        .into_iter()
        .filter(|item| {
            !matches!(
                item,
                Node::UseStmt(_)
                    | Node::MultiUse(_)
                    | Node::CommonUseStmt(_)
                    | Node::ExportUseStmt(_)
                    | Node::StructuredExportStmt(_)
                    | Node::AutoImportStmt(_)
                    | Node::FriendDecl(_)
                    | Node::InternalExportDecl(_)
                    | Node::LayerDecl(_)
            )
        })
        .collect();
    Module {
        name: module.name,
        items,
    }
}

fn find_project_root_hint(path: &Path) -> Option<PathBuf> {
    let normalized = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().ok()?.join(path)
    };
    let mut current = if normalized.is_dir() {
        normalized
    } else {
        normalized.parent()?.to_path_buf()
    };
    loop {
        if current.join("src").is_dir() || current.join("Cargo.toml").is_file() {
            return Some(current);
        }
        if !current.pop() {
            return None;
        }
    }
}

pub fn native_single_file_project_hint(source_path: &Path) -> Option<PathBuf> {
    single_file_hint_with_lookup(source_path, find_project_root_hint)
}

fn single_file_hint_with_lookup(source_path: &Path, lookup: impl Fn(&Path) -> Option<PathBuf>) -> Option<PathBuf> {
    // Compare resolved paths so parent traversal cannot escape TEMP and a
    // Windows verbatim source path matches a conventional TEMP spelling.
    // Generated sources may not yet exist, but their directory must.
    let temp = std::env::temp_dir().canonicalize().ok()?;
    let normalized = match source_path.canonicalize() {
        Ok(path) => path,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            let parent = std::env::current_dir().ok()?.join(source_path.parent()?);
            parent.canonicalize().ok()?.join(source_path.file_name()?)
        }
        Err(_) => return None,
    };
    if !normalized.starts_with(temp) {
        return None;
    }
    if lookup(source_path).is_some() {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    lookup(&cwd)
}

fn runtime_bundle_env_requests_removed_hosted() -> bool {
    std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
        .ok()
        .as_deref()
        .is_some_and(|value| {
            matches!(
                value,
                "all" | "hosted" | "rust-hosted" | "rust_hosted" | "hosted-runtime" | "rust-runtime"
            )
        })
}

#[cfg(test)]
pub(crate) fn runtime_bundle_env_lock_for_tests() -> &'static std::sync::Mutex<()> {
    static LOCK: std::sync::OnceLock<std::sync::Mutex<()>> = std::sync::OnceLock::new();
    LOCK.get_or_init(|| std::sync::Mutex::new(()))
}

fn runtime_bundle_env_requests_core_c() -> bool {
    std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
        .ok()
        .as_deref()
        .is_some_and(|value| {
            matches!(
                value,
                "simple-core"
                    | "simple_core"
                    | "core-c-bootstrap"
                    | "core_c_bootstrap"
                    | "runtime"
                    | "core"
                    | "core-c"
                    | "core_c"
            )
        })
}

fn single_file_prefers_runtime_only(source_path: Option<&Path>, options: &crate::linker::NativeBinaryOptions) -> bool {
    if options.target != Target::host() {
        return false;
    }
    if runtime_bundle_env_requests_removed_hosted() {
        return true;
    }
    if runtime_bundle_env_requests_core_c() {
        return true;
    }
    source_path.is_some()
}

/// A capsule root is a runtime selection, not a search hint. Resolve it
/// before the legacy filter can prepend a locally built archive. Ordinary
/// library directories without a capsule keep the search-path behavior.
fn bind_single_file_runtime_capsule(options: &mut crate::linker::NativeBinaryOptions) -> Result<(), CompileError> {
    if options.capsule.is_some() || options.shared || options.target != Target::host() || !cfg!(target_os = "linux") {
        return Ok(());
    }
    let Some(root) = std::env::var_os("SIMPLE_RUNTIME_PATH").filter(|path| !path.is_empty()) else {
        return Ok(());
    };
    let root = PathBuf::from(root);
    let nested = root.join("core-c-bootstrap");
    let present = |path: &Path| match std::fs::symlink_metadata(path) {
        Ok(_) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(CompileError::Io(format!("SIMPLE_RUNTIME_PATH {}: {e}", path.display()))),
    };
    let dir = if root.ends_with("core-c-bootstrap") || present(&root.join("capsule.manifest"))? {
        root
    } else if present(&nested)? {
        nested
    } else {
        return Ok(());
    };
    options.select_core_c_capsule(&dir).map_err(|error| {
        CompileError::Codegen(format!("SIMPLE_RUNTIME_PATH {}: {error}", dir.display()))
    })
}

fn filter_single_file_runtime_bundle(
    source_path: Option<&Path>,
    mut options: crate::linker::NativeBinaryOptions,
) -> crate::linker::NativeBinaryOptions {
    fn push_front_unique(paths: &mut Vec<PathBuf>, path: PathBuf) {
        if let Some(index) = paths.iter().position(|existing| existing == &path) {
            paths.remove(index);
        }
        paths.insert(0, path);
    }

    fn prefer_abi_complete_core_runtime(options: &mut crate::linker::NativeBinaryOptions) {
        if options.target != Target::host() || !options.libraries.iter().any(|lib| lib == "simple_runtime") {
            return;
        }

        let archive = crate::pipeline::native_project::find_abi_complete_simple_core_runtime_library().or_else(|| {
            let built = crate::pipeline::native_project::build_core_c_runtime_library(Path::new("build/simple-core"))?;
            crate::pipeline::native_project::runtime_archive_has_core_required_symbols(&built).then_some(built)
        });

        if let Some(runtime_dir) = archive.and_then(|path| path.parent().map(Path::to_path_buf)) {
            push_front_unique(&mut options.library_paths, runtime_dir);
        }
    }

    fn ensure_runtime_root(options: &mut crate::linker::NativeBinaryOptions, selected: &str, removed: &str) {
        options.libraries.retain(|lib| lib != removed);
        if !options.libraries.iter().any(|lib| lib == selected) {
            options.libraries.push(selected.to_string());
        }
    }

    if single_file_prefers_runtime_only(source_path, &options) {
        ensure_runtime_root(&mut options, "simple_runtime", "simple_native_all");
    }
    prefer_abi_complete_core_runtime(&mut options);
    options
}

/// Link a WASM object file into a complete WASM module using wasm-ld.
///
/// LLVM emits WASM object files (.o) which are relocatable format.
/// We need to link them into a complete WASM module that wasmer can execute.
fn link_wasm_object(object_code: &[u8]) -> Result<Vec<u8>, CompileError> {
    use std::process::Command;
    use tempfile::TempDir;

    // Create temp directory for linking
    let tmp = TempDir::new().map_err(|e| CompileError::Codegen(format!("Failed to create temp dir: {}", e)))?;

    let obj_path = tmp.path().join("module.o");
    let wasm_path = tmp.path().join("module.wasm");

    // Write object file
    fs::write(&obj_path, object_code)
        .map_err(|e| CompileError::Codegen(format!("Failed to write object file: {}", e)))?;

    // Run wasm-ld to link into a complete WASM module
    // --no-entry: No _start entry point (we'll call main directly)
    // --export-all: Export all symbols so we can call main
    // --allow-undefined: Allow undefined symbols (for WASI imports)
    let output = Command::new("wasm-ld")
        .args([
            "--no-entry",
            "--export-all",
            "--allow-undefined",
            "-o",
            wasm_path.to_str().unwrap(),
            obj_path.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| CompileError::Codegen(format!("Failed to run wasm-ld: {}", e)))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(CompileError::Codegen(format!("wasm-ld failed: {}", stderr)));
    }

    // Read the linked WASM module
    fs::read(&wasm_path).map_err(|e| CompileError::Codegen(format!("Failed to read linked WASM: {}", e)))
}

fn wasm_target_fallback_error(reason: &str) -> CompileError {
    CompileError::Semantic(format!(
        "WebAssembly target cannot fall back to SMF/interpreter output: {}. \
Make the entrypoint native-compilable for wasm, or remove imported module-scope script state such as top-level `var`/`let`/`const` declarations.",
        reason
    ))
}

fn standalone_smf_fallback_error(
    compilability: &HashMap<String, CompilabilityStatus>,
    non_compilable: &HashSet<String>,
) -> CompileError {
    let mut flagged: Vec<String> = non_compilable
        .iter()
        .map(|name| {
            let reasons = compilability
                .get(name)
                .map(|status| format!("{:?}", status.reasons()))
                .unwrap_or_else(|| "[unknown]".to_string());
            format!("  - {name}: {reasons}")
        })
        .collect();
    flagged.sort();
    let ctx = ErrorContext::new()
        .with_code(codes::UNSUPPORTED_FEATURE)
        .with_help(
            "Rewrite the flagged constructs, or compile from a source FILE: a file-backed SMF embeds an \
             `.interp_snapshot` the driver re-seeds the interpreter from, but an in-memory or WASM module \
             has no entry source to pin.",
        );
    CompileError::semantic_with_context(
        format!(
            "cannot compile to standalone SMF: {} function(s) contain constructs that require the interpreter:\n{}",
            non_compilable.len(),
            flagged.join("\n")
        ),
        ctx,
    )
}

/// Names through which a library built from `source_path` is entered: what the
/// file declares and what it re-exports. `None` when they cannot be listed.
fn library_entry_names(source_path: &Path) -> Option<HashSet<String>> {
    fn add_target(target: &ImportTarget, names: &mut HashSet<String>) -> bool {
        match target {
            ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } => {
                names.insert(name.clone());
                true
            }
            ImportTarget::Group(targets) => targets.iter().all(|target| add_target(target, names)),
            ImportTarget::Glob => false,
        }
    }
    let source = fs::read_to_string(source_path).ok()?;
    let module = simple_parser::Parser::new(&source).parse().ok()?;
    let mut names = HashSet::new();
    for item in &module.items {
        match item {
            Node::Function(def) => {
                names.insert(def.name.clone());
            }
            Node::Class(def) => {
                names.insert(def.name.clone());
            }
            Node::Struct(def) => {
                names.insert(def.name.clone());
            }
            Node::Enum(def) => {
                names.insert(def.name.clone());
            }
            Node::Impl(block) => match &block.target_type {
                Type::Simple(name) | Type::Generic { name, .. } => {
                    names.insert(name.clone());
                }
                _ => return None,
            },
            Node::ExportUseStmt(stmt) if !add_target(&stmt.target, &mut names) => return None,
            Node::StructuredExportStmt(_) => return None,
            _ => {}
        }
    }
    Some(names)
}

fn crossing_error(
    compilability: &HashMap<String, CompilabilityStatus>,
    crossing: &mir::BridgeCrossing,
) -> CompileError {
    let mir::BridgeCrossing {
        caller,
        callee,
        type_name,
        bug,
    } = crossing;
    let reasons = compilability
        .get(callee)
        .map_or_else(|| "[unknown]".to_string(), |status| format!("{:?}", status.reasons()));
    let ctx = ErrorContext::new()
        .with_code(codes::UNSUPPORTED_FEATURE)
        .with_help("Rewrite the constructs that need the interpreter, or run the source file instead of an .smf file.");
    CompileError::semantic_with_context(
        format!(
            "cannot compile to standalone SMF: compiled function `{caller}` calls `{callee}`, which needs the \
             interpreter ({reasons}), and its signature holds the type `{type_name}`; such a value cannot cross \
             this boundary yet (bug {bug})"
        ),
        ctx,
    )
}

impl CompilerPipeline {
    pub(super) fn evaluate_module_with_project(&self, items: &[Node]) -> Result<i32, CompileError> {
        let di_config = self.project.as_ref().and_then(|p| p.di_config.as_ref());
        let aop_config = self.project.as_ref().and_then(|p| p.aop_config.as_ref());
        evaluate_module_with_di_and_aop(items, di_config, aop_config)
    }

    /// Compile a Simple source file to an SMF at `out`.
    ///
    /// Currently supports `main = <integer>` which returns the integer value.
    #[instrument(skip(self, source_path, out))]
    pub fn compile(&mut self, source_path: &Path, out: &Path) -> Result<(), CompileError> {
        let module = load_module_with_imports(source_path, &mut HashSet::new())?;
        let smf_bytes = match self.compile_module_to_memory_with_context(module, Some(source_path)) {
            Ok(bytes) => bytes,
            Err(e) => {
                // Attach source path to semantic errors for easier debugging during bootstrap
                match e {
                    CompileError::Semantic(msg) => {
                        return Err(CompileError::Semantic(format!("{}: {}", source_path.display(), msg)))
                    }
                    CompileError::SemanticWithContext(payload) => {
                        return Err(CompileError::SemanticWithContext(Box::new(
                            crate::error::ContextualError {
                                message: format!("{}: {}", source_path.display(), payload.message),
                                context: payload.context,
                            },
                        )))
                    }
                    other => return Err(other),
                }
            }
        };
        fs::write(out, smf_bytes).map_err(|e| CompileError::Io(format!("{e}")))
    }

    /// Compile a Simple source file with automatic project detection.
    ///
    /// This method searches parent directories for simple.toml and
    /// sets up the project context for module resolution.
    #[instrument(skip(self, source_path, out))]
    pub fn compile_with_project_detection(&mut self, source_path: &Path, out: &Path) -> Result<(), CompileError> {
        // Detect project context if not already set
        if self.project.is_none() {
            let project = crate::project::ProjectContext::detect(source_path)?;
            self.project = Some(project);
        }

        self.compile(source_path, out)
    }

    /// Compile source string to SMF bytes in memory (no disk I/O).
    ///
    /// This prefers the native pure-Simple pipeline and falls back to the
    /// interpreter only when the module cannot be compiled to native code.
    /// Lint diagnostics are stored and can be retrieved via `lint_diagnostics()`.
    #[instrument(skip(self, source))]
    pub fn compile_source_to_memory(&mut self, source: &str) -> Result<Vec<u8>, CompileError> {
        let module = crate::pipeline::cfg_strip::parse_cfg_filtered_module(source, TargetArch::host())
            .map_err(CompileError::Parse)?;

        // Emit AST if requested (LLM-friendly #885)
        if let Some(path) = &self.emit_ast {
            crate::ir_export::export_ast(&module, path.as_deref()).map_err(|e| {
                let ctx = ErrorContext::new()
                    .with_code(codes::UNSUPPORTED_FEATURE)
                    .with_help("Failed to export AST to file");
                CompileError::semantic_with_context(e, ctx)
            })?;
        }

        self.compile_module_to_memory(module)
    }

    pub(super) fn compile_module_to_memory(
        &mut self,
        module: simple_parser::ast::Module,
    ) -> Result<Vec<u8>, CompileError> {
        self.compile_module_to_memory_with_context(module, None)
    }

    pub(super) fn compile_module_to_memory_with_context(
        &mut self,
        module: simple_parser::ast::Module,
        source_file: Option<&Path>,
    ) -> Result<Vec<u8>, CompileError> {
        // Clear previous lint diagnostics
        self.lint_diagnostics.clear();

        // Validate release mode configuration (#1034-1035)
        self.validate_release_config()?;

        // Hoist nested type definitions to module scope so type-check, lint,
        // and HIR lowering all see them as if authored at the top level.
        // Allows `class Foo:` inside an `it` block etc. (R1).
        let module = crate::hir::module_with_hoisted_defs(&module).unwrap_or(module);

        // Run lint checks
        self.run_lint_checks(&module.items, source_file)?;

        // Validate function effects against module capabilities
        self.validate_capabilities(&module.items)?;

        // Check trait coherence (orphan rule, overlap, associated types, blanket conflicts)
        self.check_trait_coherence(&module.items)?;

        // Validate sync functions don't contain suspension operators (async-by-default #44)
        self.validate_sync_constraints(&module.items)?;

        // If HIR or MIR export is requested, generate them even in interpreter mode (#886-887)
        if self.emit_hir.is_some() || self.emit_mir.is_some() {
            // Type check is required for HIR/MIR lowering
            type_check(&module.items).map_err(|e| crate::error::factory::type_check_failed(&e))?;

            // Lower to HIR (with module resolution support if source file is available)
            let hir_module = if let Some(source_path) = source_file {
                let project_hint = native_single_file_project_hint(source_path);
                crate::hir::lower_with_context_and_project_hint(&module, source_path, project_hint.as_deref())
            } else {
                crate::hir::lower(&module)
            }
            .map_err(|e| crate::error::factory::hir_lowering_failed(&e))?;

            // Emit HIR if requested
            if let Some(path) = &self.emit_hir {
                crate::ir_export::export_hir(&hir_module, path.as_deref()).map_err(|e| {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNSUPPORTED_FEATURE)
                        .with_help("Failed to export HIR to file");
                    CompileError::semantic_with_context(e, ctx)
                })?;
            }

            // Lower to MIR if requested
            if self.emit_mir.is_some() {
                let di_config = self.project.as_ref().and_then(|p| p.di_config.clone());
                let coverage_enabled = self.coverage_enabled || crate::coverage::is_coverage_enabled();
                let file_for_coverage = source_file.map(|p| p.display().to_string());
                let mir_module = crate::mir::lower_to_mir_full_with_file(
                    &hir_module,
                    self.contract_mode,
                    di_config,
                    coverage_enabled,
                    file_for_coverage,
                )
                .map_err(|e| crate::error::factory::mir_lowering_failed(&e))?;

                // Emit MIR if requested
                if let Some(path) = &self.emit_mir {
                    crate::ir_export::export_mir(&mir_module, path.as_deref()).map_err(|e| {
                        let ctx = ErrorContext::new()
                            .with_code(codes::UNSUPPORTED_FEATURE)
                            .with_help("Failed to export MIR to file");
                        CompileError::semantic_with_context(e, ctx)
                    })?;
                }
            }
        } else {
            // If the module has script-style statements and no IR export needed, skip type_check
            if !has_script_statements(&module.items) {
                // Type inference/checking (features #13/#14 scaffolding)
                type_check(&module.items).map_err(|e| crate::error::factory::type_check_failed(&e))?;
            }
        }

        // Prefer the native pure-Simple compilation path for ordinary SMF output.
        // The native path already falls back to interpreter execution for
        // script-style modules and modules without a compilable `main`.
        self.compile_module_to_memory_native_with_context(module, source_file)
    }

    /// Compile a Simple source file to an SMF at `out` using native codegen.
    ///
    /// This uses the native compilation pipeline: HIR → MIR → native backend.
    /// Faster execution but supports fewer language features than interpreter mode.
    #[instrument(skip(self, source_path, out))]
    pub fn compile_native(&mut self, source_path: &Path, out: &Path) -> Result<(), CompileError> {
        let module = load_module_with_imports(source_path, &mut HashSet::new())?;
        let smf_bytes = self.compile_module_to_memory_native_with_context(module, Some(source_path))?;
        fs::write(out, smf_bytes).map_err(|e| CompileError::Io(format!("{e}")))
    }

    /// Compile source string to SMF bytes using native codegen (HIR → MIR → backend).
    ///
    /// This generates actual machine code rather than using the interpreter.
    /// The resulting SMF can be executed directly.
    /// Lint diagnostics are stored and can be retrieved via `lint_diagnostics()`.
    #[instrument(skip(self, source))]
    pub fn compile_source_to_memory_native(&mut self, source: &str) -> Result<Vec<u8>, CompileError> {
        let ast_module = crate::pipeline::cfg_strip::parse_cfg_filtered_module(source, TargetArch::host())
            .map_err(CompileError::Parse)?;

        // Emit AST if requested (LLM-friendly #885)
        if let Some(path) = &self.emit_ast {
            crate::ir_export::export_ast(&ast_module, path.as_deref()).map_err(|e| {
                let ctx = ErrorContext::new()
                    .with_code(codes::UNSUPPORTED_FEATURE)
                    .with_help("Failed to export AST to file");
                CompileError::semantic_with_context(e, ctx)
            })?;
        }

        self.compile_module_to_memory_native(ast_module)
    }

    pub(super) fn compile_module_to_memory_native(
        &mut self,
        ast_module: simple_parser::ast::Module,
    ) -> Result<Vec<u8>, CompileError> {
        self.compile_module_to_memory_native_with_context(ast_module, None)
    }

    pub(super) fn compile_module_to_memory_native_with_context(
        &mut self,
        ast_module: simple_parser::ast::Module,
        source_file: Option<&Path>,
    ) -> Result<Vec<u8>, CompileError> {
        // Clear previous lint diagnostics
        self.lint_diagnostics.clear();

        // Validate release mode configuration (#1034-1035)
        self.validate_release_config()?;

        // Auto-import `Set` for in-memory sources that use `s{...}` / `Set` without an explicit import.
        let mut ast_module = ast_module;
        if source_file.is_none() {
            let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
            crate::pipeline::module_loader::flatten_auto_set_import_if_needed(
                &mut ast_module,
                &cwd,
                simple_common::target::TargetArch::host(),
            )?;
        }

        // 2.5. Hoist nested type definitions to module scope (R1).
        let ast_module = crate::hir::module_with_hoisted_defs(&ast_module).unwrap_or(ast_module);

        // 3. Run lint checks
        self.run_lint_checks(&ast_module.items, None)?;

        // 4. Validate capabilities
        self.validate_capabilities(&ast_module.items)?;

        // 5. Check trait coherence
        self.check_trait_coherence(&ast_module.items)?;

        // 6. Validate sync constraints (async-by-default #44)
        self.validate_sync_constraints(&ast_module.items)?;

        // Source-file compilation uses a flattened module graph for import resolution.
        // Imported top-level statements must not force compile-time interpretation
        // of the entry module.
        if has_script_statements(&ast_module.items) && source_file.is_none() {
            let main_value = self.evaluate_module_with_project(&ast_module.items)?;
            return Ok(generate_smf_bytes(main_value, self.gc.as_ref()));
        }

        // Real (non-interpreted) compilation of bare script entries: a module
        // with no explicit `fn main` and no `main = <expr>` result binding
        // gets a synthesized `main` wrapping its top-level statements -- the
        // same transform the native-build/native-binary pipeline already
        // applies (`native_project::wrap_entry_script_as_main`) -- so
        // `compile -o *.smf` emits real code instead of interpreting the
        // script for side effects at compile time and discarding them into a
        // constant-return stub (bug seed_compile_smf_stub_fail_open_2026-07-17).
        // The legacy `main = <expr>` idiom, and modules with no top-level
        // script statements at all (pure declaration/library files), are left
        // untouched: they fall through to the interpreter fallback below
        // exactly as before.
        let wraps_script_entry = has_script_statements(&ast_module.items) && !assigns_to_main(&ast_module.items);
        let ast_module = if wraps_script_entry {
            crate::pipeline::native_project::wrap_entry_script_as_main(ast_module, false)
        } else {
            ast_module
        };

        // Standalone SMF artifacts have no embedded interpreter bridge.
        let compilability = analyze_module(&ast_module.items, CompilabilityMode::AotNative);
        let non_compilable: HashSet<String> = compilability
            .iter()
            .filter(|(_, status)| !status.is_compilable())
            .map(|(name, _)| name.clone())
            .collect();

        // 5-7. Type check and lower to MIR (with module resolution if source file available)
        let mut mir_module = if let Some(source_path) = source_file {
            let project_hint = native_single_file_project_hint(source_path);
            self.type_check_and_lower_with_context_and_project_hint(&ast_module, source_path, project_hint.as_deref())?
        } else {
            self.type_check_and_lower(&ast_module)?
        };

        // Check if we have a main function. If not, fall back to interpreter mode.
        // This handles file-backed script entry modules like `main = 42`, which
        // remain valid even though they do not lower to a native `fn main`.
        // Imported items have already been flattened. Keep root import nodes for
        // HIR registration, but do not evaluate them again in this fallback.
        let has_main_function = mir_module.functions.iter().any(|f| f.name == FUNC_MAIN);

        // A file-backed library module (no `fn main`, no legacy `main = <expr>`,
        // and no script body for `wrap_entry_script_as_main` to wrap) is
        // compiled to real code like the target lane above already does.
        // Evaluating it instead produced the 219-byte constant stub with no
        // exported functions -- exactly the hollow artifact dynSMF's export
        // witness rejects -- and a library carrying a liftable module global
        // was refused outright by the branch below.
        let is_library_module = source_file.is_some()
            && !assigns_to_main(&ast_module.items)
            && !ast_module
                .items
                .iter()
                .any(|item| matches!(item, Node::Function(f) if f.name == FUNC_MAIN));

        if !has_main_function && !is_library_module {
            if wraps_script_entry {
                // We already synthesized a `main` from the script body above
                // (bug seed_compile_smf_stub_fail_open_2026-07-17) and it
                // still did not reach MIR: a genuine lowering/codegen gap,
                // not a case for a silent fail-open stub.
                let where_ = source_file
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|| "<in-memory source>".to_string());
                return Err(CompileError::Semantic(format!(
                    "SMF emission failed for {}: the entry script could not be lowered to a real `main` entry point",
                    where_
                )));
            }
            // Fallback: evaluate via interpreter and wrap result
            let evaluation_module = if source_file.is_some() {
                strip_flattened_import_nodes(ast_module)
            } else {
                ast_module
            };
            let main_value = self.evaluate_module_with_project(&evaluation_module.items)?;
            return Ok(generate_smf_bytes(main_value, self.gc.as_ref()));
        }

        let interp_snapshot = self.prepare_smf_interp_fallback(
            &mut mir_module,
            &ast_module.items,
            &compilability,
            &non_compilable,
            source_file,
        )?;

        // 9. Generate machine code via selected backend
        let object_code = self.compile_mir_to_object(
            &mir_module,
            Target::host(),
            crate::optimizations::NativeOptimizationLevel::Standard,
            None,
            simple_common::target::TargetCpu::portable_artifact_default_for_arch(Target::host().arch),
            None,
        )?;

        // 10. Wrap object code in SMF format. Generic functions are lowered
        // type-erased (type params resolve to ANY), so no template sections.
        generate_linked_smf_from_object(&object_code, &mir_module, interp_snapshot)
    }

    /// Compile source code to SMF bytes for a specific target architecture.
    ///
    /// This enables cross-compilation to different architectures (x86_64, aarch64, etc.).
    /// Uses native codegen (HIR → MIR → backend) with the specified target.
    #[instrument(skip(self, source))]
    pub fn compile_source_to_memory_for_target(
        &mut self,
        source: &str,
        target: Target,
    ) -> Result<Vec<u8>, CompileError> {
        let ast_module =
            crate::pipeline::cfg_strip::parse_cfg_filtered_module(source, target.arch).map_err(CompileError::Parse)?;
        self.compile_module_to_memory_for_target_with_context(ast_module, target, None)
    }

    /// Compile a source file to target-specific bytes with import resolution.
    ///
    /// Unlike the source-string entrypoint, this preserves the module/file
    /// context so `use` imports and type checking across modules still work.
    #[instrument(skip(self, source_path))]
    pub fn compile_file_to_memory_for_target(
        &mut self,
        source_path: &Path,
        target: Target,
    ) -> Result<Vec<u8>, CompileError> {
        let ast_module = load_module_with_imports_for_target(source_path, &mut HashSet::new(), target.arch)?;
        self.compile_module_to_memory_for_target_with_context(ast_module, target, Some(source_path))
    }

    fn compile_module_to_memory_for_target_with_context(
        &mut self,
        ast_module: simple_parser::ast::Module,
        target: Target,
        source_path: Option<&Path>,
    ) -> Result<Vec<u8>, CompileError> {
        self.with_target_lowering_abi(target, |pipeline| {
            pipeline.compile_module_to_memory_for_target_inner(ast_module, target, source_path)
        })
    }

    /// Run `f` with MIR lowering set to `target`'s runtime ABI
    /// (`mir::target_lowering_abi`), then restore it.
    fn with_target_lowering_abi<R>(&mut self, target: Target, f: impl FnOnce(&mut Self) -> R) -> R {
        let previous_lane = self.signed_word_lane;
        let previous_push = self.array_push_returns_header;
        (self.signed_word_lane, self.array_push_returns_header) = crate::mir::target_lowering_abi(&target);
        let result = f(self);
        self.signed_word_lane = previous_lane;
        self.array_push_returns_header = previous_push;
        result
    }

    fn compile_module_to_memory_for_target_inner(
        &mut self,
        ast_module: simple_parser::ast::Module,
        target: Target,
        source_path: Option<&Path>,
    ) -> Result<Vec<u8>, CompileError> {
        // Fail closed with a diagnostic that NAMES the cause. Without the
        // `llvm` cargo feature, `BackendKind::select_for_target` has no 32-bit
        // arm and falls through to Cranelift, which has no ISA for those
        // targets and reports the opaque "Support for this target has not been
        // implemented yet" — from which a caller cannot tell that the fix is to
        // build with the `llvm` feature. Nothing that used to compile stops
        // compiling: this is exactly the set Cranelift already rejected.
        //
        // The wording is the one `web_compiler.rs:176` already matches on, and
        // which nothing in the tree ever emitted. WASM is deliberately NOT
        // handled here: it has its own, more specific fail-closed message in
        // `pipeline/codegen.rs:2826`, which this must not pre-empt.
        #[cfg(not(feature = "llvm"))]
        {
            use simple_common::target::TargetArch;
            let is_wasm = matches!(target.arch, TargetArch::Wasm32 | TargetArch::Wasm64);
            if target.arch.is_32bit() && !is_wasm {
                return Err(CompileError::Codegen(format!(
                    "32-bit targets require the LLVM backend; rebuild the compiler with the \
                     'llvm' cargo feature enabled (target arch: {:?})",
                    target.arch
                )));
            }
        }
        // Clear previous lint diagnostics
        self.lint_diagnostics.clear();

        // Validate release mode configuration (#1034-1035)
        self.validate_release_config()?;

        // 2.5. Hoist nested type definitions to module scope (R1).
        let ast_module = crate::hir::module_with_hoisted_defs(&ast_module).unwrap_or(ast_module);

        // 3. Run lint checks
        self.run_lint_checks(&ast_module.items, source_path)?;

        // 4. Validate capabilities
        self.validate_capabilities(&ast_module.items)?;

        // 5. Check trait coherence
        self.check_trait_coherence(&ast_module.items)?;

        // 6. Validate sync constraints (async-by-default #44)
        self.validate_sync_constraints(&ast_module.items)?;

        // File-based target compilation should not interpret imported top-level
        // statements from the flattened module graph.
        if has_script_statements(&ast_module.items) && source_path.is_none() {
            if target.is_wasm() {
                return Err(wasm_target_fallback_error(
                    "script-style top-level statements were detected in the entry module or its flattened imports",
                ));
            }
            let main_value = self.evaluate_module_with_project(&ast_module.items)?;
            return Ok(generate_smf_bytes_for_target(main_value, self.gc.as_ref(), target));
        }

        // Standalone target SMF artifacts have no embedded interpreter bridge.
        let compilability = analyze_module(&ast_module.items, CompilabilityMode::AotNative);
        let non_compilable: HashSet<String> = compilability
            .iter()
            .filter(|(_, status)| !status.is_compilable())
            .map(|(name, _)| name.clone())
            .collect();

        // 5-7. Type check and lower to MIR
        let mut mir_module = if let Some(path) = source_path {
            let project_hint = native_single_file_project_hint(path);
            self.type_check_and_lower_with_context_and_project_hint(&ast_module, path, project_hint.as_deref())?
        } else {
            self.type_check_and_lower(&ast_module)?
        };

        // Check if we have a main function. If not, fall back to interpreter mode.
        let has_main_function = mir_module.functions.iter().any(|f| f.name == FUNC_MAIN);

        if !has_main_function && source_path.is_none() && !target.is_wasm() {
            // Fallback: evaluate via interpreter and wrap result
            // Note: Interpreter result is architecture-neutral (just an i32)
            // Export-only wasm modules are valid for browser hydration and do
            // not require a native/server-style `main` entrypoint. Keep the
            // earlier script-statement fallback guard, then continue into wasm
            // code generation for function-only modules.
            let main_value = self.evaluate_module_with_project(&ast_module.items)?;
            return Ok(generate_smf_bytes_for_target(main_value, self.gc.as_ref(), target));
        }

        if target.arch.is_wasm() && !non_compilable.is_empty() {
            // A WASM module has no host interpreter to seed.
            return Err(standalone_smf_fallback_error(&compilability, &non_compilable));
        }
        let interp_snapshot = self.prepare_smf_interp_fallback(
            &mut mir_module,
            &ast_module.items,
            &compilability,
            &non_compilable,
            source_path,
        )?;

        // 9. Generate machine code via selected backend for the target architecture
        let object_code = self.compile_mir_to_object(
            &mir_module,
            target,
            crate::optimizations::NativeOptimizationLevel::Standard,
            None,
            simple_common::target::TargetCpu::portable_artifact_default_for_arch(target.arch),
            None,
        )?;

        // 10. For WASM targets, link into a complete module; otherwise wrap in SMF
        if target.arch.is_wasm() {
            // Link WASM object file into a complete WASM module
            link_wasm_object(&object_code)
        } else {
            // Wrap object code in SMF format for native targets.
            generate_linked_smf_from_object(&object_code, &mir_module, interp_snapshot)
        }
    }

    /// Route the interpreter-only functions of a standalone SMF through the
    /// hybrid transform and build the `.interp_snapshot` payload that lets the
    /// driver resolve them at run time.
    ///
    /// `None` when every function compiled natively (no section is emitted).
    /// An in-memory module (no source path) has no entry the snapshot could
    /// pin, so it keeps the fail-closed diagnostic instead of shipping an SMF
    /// whose routed calls would resolve to NIL.
    fn prepare_smf_interp_fallback(
        &self,
        mir_module: &mut crate::mir::MirModule,
        items: &[Node],
        compilability: &HashMap<String, CompilabilityStatus>,
        non_compilable: &HashSet<String>,
        source_path: Option<&Path>,
    ) -> Result<Option<Vec<u8>>, CompileError> {
        if non_compilable.is_empty() {
            return Ok(None);
        }
        let Some(source_path) = source_path else {
            return Err(standalone_smf_fallback_error(compilability, non_compilable));
        };
        // Export vtable data symbols in SMF hybrid artifacts so the loader can
        // resolve them when marshaling struct/class/trait values returned from
        // interpreted functions back into compiled code.
        for vtable in &mut mir_module.vtable_impls {
            vtable.4 = true;
        }
        let struct_layouts = collect_compiled_struct_layouts(mir_module);
        let payload = interp_snapshot_payload_with_layouts(source_path, &struct_layouts)?;
        let boxed_returns = boxed_return_functions(items);
        mir::apply_hybrid_transform(mir_module, non_compilable, &boxed_returns);
        if let Some(crossing) =
            mir::first_unconvertible_crossing(mir_module, items, library_entry_names(source_path).as_ref())
        {
            return Err(crossing_error(compilability, &crossing));
        }
        tracing::debug!(
            "Hybrid execution (standalone SMF): {} function(s) routed to the embedded interp snapshot",
            non_compilable.len()
        );
        Ok(Some(payload))
    }

    /// Compile source to a standalone native binary.
    ///
    /// This produces a native executable (ELF on Linux, PE on Windows) that
    /// can run without the Simple runtime.
    ///
    /// # Arguments
    ///
    /// * `source` - Simple source code
    /// * `output` - Output file path
    /// * `options` - Native binary options (linker, layout, etc.)
    #[instrument(skip(self, source, output))]
    pub fn compile_to_native_binary(
        &mut self,
        source: &str,
        output: &Path,
        options: Option<crate::linker::NativeBinaryOptions>,
    ) -> Result<crate::linker::NativeBinaryResult, CompileError> {
        use crate::linker::{LayoutOptimizer, NativeBinaryBuilder, NativeBinaryOptions};

        // Clear previous diagnostics
        self.lint_diagnostics.clear();

        // Validate release mode configuration
        self.validate_release_config()?;

        // Parse source
        let ast_module = crate::pipeline::cfg_strip::parse_cfg_filtered_module(source, TargetArch::host())
            .map_err(CompileError::Parse)?;

        // Emit AST if requested
        if let Some(path) = &self.emit_ast {
            crate::ir_export::export_ast(&ast_module, path.as_deref()).map_err(|e| {
                let ctx = ErrorContext::new()
                    .with_code(codes::UNSUPPORTED_FEATURE)
                    .with_help("Failed to export AST to file");
                CompileError::semantic_with_context(e, ctx)
            })?;
        }

        // Hoist nested type definitions to module scope (R1).
        let ast_module = crate::hir::module_with_hoisted_defs(&ast_module).unwrap_or(ast_module);

        // Run lint checks
        self.run_lint_checks(&ast_module.items, None)?;

        // Validate capabilities
        self.validate_capabilities(&ast_module.items)?;

        // Check trait coherence
        self.check_trait_coherence(&ast_module.items)?;

        // Validate sync constraints (async-by-default #44)
        self.validate_sync_constraints(&ast_module.items)?;

        // Get options
        let options = options.unwrap_or_else(|| NativeBinaryOptions::for_native_executable().output(output));

        // Type check and lower to MIR for the target the object is built for
        let mir_module = self.with_target_lowering_abi(options.target, |pipeline| pipeline.type_check_and_lower(&ast_module))?;

        // Check for main function (not required for shared libraries)
        if !options.shared {
            let has_main_function = mir_module.functions.iter().any(|f| f.name == FUNC_MAIN);
            if !has_main_function {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_OPERATION)
                    .with_help("Define a 'main() -> i32' function in your source code");
                return Err(CompileError::semantic_with_context(
                    "native binary requires a main function".to_string(),
                    ctx,
                ));
            }
        }

        // Generate object code
        let object_code = self.compile_mir_to_object(
            &mir_module,
            options.target,
            options.opt_level,
            options.backend,
            options.cpu.clone(),
            None,
        )?;

        // Build native binary
        let options = options.output(output);
        let mut builder = NativeBinaryBuilder::new(object_code).options(options);

        // Set up layout optimizer if requested
        if builder.options.layout_optimize {
            let optimizer = LayoutOptimizer::new();
            builder = builder.with_layout_optimizer(optimizer);
        }

        // Build
        builder.build().map_err(|e| CompileError::Codegen(format!("{e}")))
    }

    /// Compile a source file to a standalone native binary.
    ///
    /// This method properly resolves imports using `load_module_with_imports`,
    /// which is necessary for compiling multi-module projects.
    #[instrument(skip(self, source_path, output))]
    pub fn compile_file_to_native_binary(
        &mut self,
        source_path: &Path,
        output: &Path,
        options: Option<crate::linker::NativeBinaryOptions>,
    ) -> Result<crate::linker::NativeBinaryResult, CompileError> {
        // Load module with imports resolved (flattened into the module)
        let ast_module = load_module_with_imports(source_path, &mut HashSet::new())?;
        self.compile_module_to_native_binary_with_context(ast_module, output, options, Some(source_path))
    }

    /// Compile an already-parsed module to a standalone native binary.
    ///
    /// This is the internal implementation shared by both source string and file path methods.
    #[instrument(skip(self, ast_module, output))]
    pub fn compile_module_to_native_binary(
        &mut self,
        ast_module: simple_parser::ast::Module,
        output: &Path,
        options: Option<crate::linker::NativeBinaryOptions>,
    ) -> Result<crate::linker::NativeBinaryResult, CompileError> {
        self.compile_module_to_native_binary_with_context(ast_module, output, options, None)
    }

    /// Compile an already-parsed module to a standalone native binary with source context.
    ///
    /// When source_path is provided, enables compile-time type checking for imports
    /// by loading type definitions from imported modules.
    #[instrument(skip(self, ast_module, output, source_path))]
    pub fn compile_module_to_native_binary_with_context(
        &mut self,
        ast_module: simple_parser::ast::Module,
        output: &Path,
        options: Option<crate::linker::NativeBinaryOptions>,
        source_path: Option<&Path>,
    ) -> Result<crate::linker::NativeBinaryResult, CompileError> {
        use crate::linker::{LayoutOptimizer, NativeBinaryBuilder, NativeBinaryOptions};

        // Clear previous diagnostics
        self.lint_diagnostics.clear();

        // Validate release mode configuration
        self.validate_release_config()?;

        // Emit AST if requested
        if let Some(path) = &self.emit_ast {
            crate::ir_export::export_ast(&ast_module, path.as_deref()).map_err(|e| {
                let ctx = ErrorContext::new()
                    .with_code(codes::UNSUPPORTED_FEATURE)
                    .with_help("Failed to export AST to file");
                CompileError::semantic_with_context(e, ctx)
            })?;
        }

        // Hoist nested type definitions to module scope (R1).
        let ast_module = crate::hir::module_with_hoisted_defs(&ast_module).unwrap_or(ast_module);

        // Bootstrap leniency: when building the first native compiler with a newer
        // Rust toolchain, allow compiling without the full type system so older
        // sources using `text?`, missing `panic`, etc. can still self-host.
        let bootstrap_mode = std::env::var("SIMPLE_BOOTSTRAP").as_deref() == Ok("1");

        // Standalone native binaries have NO embedded interpreter (see
        // doc/08_tracking/bug/native_aot_missing_program_body_exit3_2026-07-19.md):
        // `InterpCall` silently resolves to NIL here, so use the permissive
        // AotNative classification, which only flags constructs with no real
        // native codegen (unlike the HybridJit lane used by SMF/native-memory
        // compilation, where InterpCall safely resolves through the embedded
        // interpreter bridge).
        let compilability = analyze_module(&ast_module.items, CompilabilityMode::AotNative);
        let boxed_returns = boxed_return_functions(&ast_module.items);
        let non_compilable: HashSet<String> = compilability
            .iter()
            .filter(|(_, status)| !status.is_compilable())
            .map(|(name, _)| name.clone())
            .collect();

        // Run lint + validation only when not in bootstrap to keep output clean.
        if !bootstrap_mode {
            self.run_lint_checks(&ast_module.items, None)?;
            self.validate_capabilities(&ast_module.items)?;
            self.check_trait_coherence(&ast_module.items)?;
            self.validate_sync_constraints(&ast_module.items)?;
        }

        // Get options: the target decides the lowering ABI (todo 901).
        let mut options = options.unwrap_or_else(|| NativeBinaryOptions::for_native_executable().output(output));
        if source_path.is_some() {
            bind_single_file_runtime_capsule(&mut options)?;
        }
        let options = if options.capsule.is_some() {
            options
        } else {
            filter_single_file_runtime_bundle(source_path, options)
        };
        let target = options.target;

        // Produce MIR.
        let native_project_hint = source_path.and_then(native_single_file_project_hint);
        let mut mir_module = if bootstrap_mode {
            // Lenient lowering path (mirrors native_project bootstrap flow)
            use crate::hir::Lowerer;
            let dummy_path = source_path.unwrap_or_else(|| Path::new("bootstrap.spl"));
            let resolver = crate::module_resolver::ModuleResolver::single_file_with_project_hint(
                dummy_path,
                native_project_hint.as_deref(),
            );
            let mut lowerer = Lowerer::with_module_resolver(resolver, dummy_path.to_path_buf());
            lowerer.set_strict_mode(false);
            lowerer.set_lenient_types(true);
            let hir = lowerer
                .lower_module(&ast_module)
                .map_err(|e| crate::error::factory::hir_lowering_failed(&e))?;
            let (signed_word_lane, array_push_returns_header) = crate::mir::target_lowering_abi(&target);
            crate::mir::MirLowerer::new()
                .with_native_array_abi(signed_word_lane, array_push_returns_header)
                .with_refined_types(&hir.refined_types)
                .with_type_registry(&hir.types)
                .with_trait_infos(&hir.trait_infos)
                .lower_module(&hir)
                .map_err(|e| crate::error::factory::mir_lowering_failed(&e))?
        } else if let Some(path) = source_path {
            self.with_target_lowering_abi(target, |pipeline| {
                pipeline.type_check_and_lower_with_context_and_project_hint(&ast_module, path, native_project_hint.as_deref())
            })?
        } else {
            self.with_target_lowering_abi(target, |pipeline| pipeline.type_check_and_lower(&ast_module))?
        };

        // Check for main function (not required for shared libraries)
        if !options.shared {
            let has_main_function = mir_module.functions.iter().any(|f| f.name == FUNC_MAIN);
            if !has_main_function {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_OPERATION)
                    .with_help("Define a 'main() -> i32' function in your source code");
                return Err(CompileError::semantic_with_context(
                    "native binary requires a main function".to_string(),
                    ctx,
                ));
            }
        }

        // Drop unreachable dead functions (e.g. unreferenced stdlib helpers)
        // before checking standalone native compilability so an unused imported
        // helper with `.?` never blocks a native executable that never reaches it.
        let non_compilable: HashSet<String> = if !options.shared && !bootstrap_mode {
            let reachable_names = crate::mir::reachable_function_names(&mir_module);
            let referenced_names = crate::mir::referenced_function_names(&mir_module);
            let active_tails: HashSet<String> = reachable_names
                .iter()
                .chain(referenced_names.iter())
                .flat_map(|name| {
                    let tail_dot = name.rsplit('.').next().unwrap_or(name);
                    let tail_dunder = tail_dot.rsplit("__").next().unwrap_or(tail_dot);
                    let base = tail_dunder.split('$').next().unwrap_or(tail_dunder);
                    [
                        name.clone(),
                        tail_dot.to_string(),
                        tail_dunder.to_string(),
                        base.to_string(),
                    ]
                })
                .collect();
            non_compilable
                .into_iter()
                .filter(|name| active_tails.contains(name.as_str()))
                .collect()
        } else {
            non_compilable
        };

        if !non_compilable.is_empty() {
            // A standalone native binary has NO embedded interpreter: rewriting
            // calls into `rt_interp_call` (the hybrid-execution fallback) makes
            // every such call silently resolve to NIL at runtime (exit code 3),
            // because no interpreter handler is ever registered in the linked
            // binary (interpreter_bridge.rs `default_interp_call`). The callee
            // bodies are then never emitted at all. Fail loudly instead of
            // shipping a binary with missing program bodies.
            // See doc/08_tracking/bug/native_aot_missing_program_body_exit3_2026-07-19.md.
            //
            // Escape hatches (warning + old behavior):
            //   - SIMPLE_NATIVE_ALLOW_INTERP_CALLS=1 (explicit debugging opt-in)
            //   - bootstrap mode (SIMPLE_BOOTSTRAP=1), which already tolerates an
            //     incomplete native surface via weak stubs and must not brick.
            let allow_interp_calls =
                bootstrap_mode || std::env::var("SIMPLE_NATIVE_ALLOW_INTERP_CALLS").as_deref() == Ok("1");
            let mut flagged: Vec<String> = non_compilable
                .iter()
                .map(|name| {
                    let reasons = compilability
                        .get(name)
                        .map(|status| format!("{:?}", status.reasons()))
                        .unwrap_or_else(|| "[unknown]".to_string());
                    format!("  - {name}: {reasons}")
                })
                .collect();
            flagged.sort();
            if allow_interp_calls {
                eprintln!(
                    "warning: {} function(s) require interpreter fallback; calls to them will \
                     silently return nil in this standalone native binary:\n{}",
                    non_compilable.len(),
                    flagged.join("\n")
                );
                mir::apply_hybrid_transform(&mut mir_module, &non_compilable, &boxed_returns);
                tracing::debug!(
                    "Hybrid execution (standalone native): {} functions require interpreter fallback",
                    non_compilable.len()
                );
            } else {
                let ctx = ErrorContext::new().with_code(codes::UNSUPPORTED_FEATURE).with_help(
                    "These constructs have no native codegen yet; in a standalone binary, calls \
                         to the flagged functions would silently return nil (exit 3) instead of \
                         running. Rewrite the flagged constructs, or set \
                         SIMPLE_NATIVE_ALLOW_INTERP_CALLS=1 to build anyway with the old behavior.",
                );
                return Err(CompileError::semantic_with_context(
                    format!(
                        "cannot compile to standalone native binary: {} function(s) contain \
                         constructs that require the interpreter:\n{}",
                        non_compilable.len(),
                        flagged.join("\n")
                    ),
                    ctx,
                ));
            }
        }

        // Generate object code
        let object_code = self.compile_mir_to_object(
            &mir_module,
            options.target,
            options.opt_level,
            options.backend,
            options.cpu.clone(),
            options.capsule.as_deref(),
        )?;

        // Build native binary
        let mut builder = NativeBinaryBuilder::new(object_code)
            .output(output)
            .target(options.target)
            .strip(options.strip)
            .pie(options.pie)
            .shared(options.shared)
            .map(options.generate_map)
            .verbose(options.verbose);

        builder.options.capsule = options.capsule.clone();

        // Add libraries
        for lib in &options.libraries {
            builder = builder.library(lib);
        }

        // Add library paths
        for path in &options.library_paths {
            builder = builder.library_path(path);
        }

        // Set linker
        if let Some(linker) = options.linker {
            builder = builder.linker(linker);
        }

        // Set up layout optimizer if requested
        if options.layout_optimize {
            let optimizer = LayoutOptimizer::new();
            builder = builder.with_layout_optimizer(optimizer);
        }

        // Build
        builder.build().map_err(|e| CompileError::Codegen(format!("{e}")))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        filter_single_file_runtime_bundle, find_project_root_hint, native_single_file_project_hint,
        runtime_bundle_env_lock_for_tests as runtime_bundle_env_lock, single_file_prefers_runtime_only,
    };
    use crate::linker::NativeBinaryOptions;
    use simple_common::target::{LinkerFlavor, Target, TargetArch, TargetOS};

    #[test]
    fn single_file_hint_rejects_parent_escape_from_temp() {
        let temp = std::env::temp_dir().canonicalize().unwrap();
        if temp.parent().is_none() {
            return; // The filesystem root contains every absolute path on this volume.
        }
        let escaped = std::env::temp_dir().join("..").join("outside-temp-probe.spl");
        let hint = super::single_file_hint_with_lookup(&escaped, |path| (path != escaped).then(|| path.to_path_buf()));
        assert!(hint.is_none(), "an external file cannot borrow the cwd project");
    }

    #[test]
    fn single_file_hint_accepts_canonical_temp_parent_for_unwritten_source() {
        let source = std::env::temp_dir().canonicalize().unwrap().join("unwritten-probe.spl");
        let hint = super::single_file_hint_with_lookup(&source, |path| (path != source).then(|| path.to_path_buf()));
        assert_eq!(hint, Some(std::env::current_dir().unwrap()));
    }

    #[test]
    fn native_single_file_project_hint_only_applies_to_temp_sources() {
        let cwd_root = find_project_root_hint(&std::env::current_dir().expect("cwd")).expect("project root hint");
        let fixture = tempfile::tempdir().unwrap();
        let temp_source = fixture.path().join("probe.spl");
        let external_source = std::env::current_dir().expect("cwd").join("outside-project.spl");

        // TEMP may itself be inside a project. Isolate only the external
        // source lookup while leaving the cwd project discovery intact.
        let temp_hint = super::single_file_hint_with_lookup(&temp_source, |path| {
            find_project_root_hint(path).filter(|root| !path.starts_with(fixture.path()) || root.starts_with(fixture.path()))
        });
        let external_hint = native_single_file_project_hint(&external_source);

        assert_eq!(temp_hint.as_deref(), Some(cwd_root.as_path()));
        assert!(external_hint.is_none());

        std::fs::create_dir(fixture.path().join("src")).unwrap();
        assert!(native_single_file_project_hint(&temp_source).is_none());
    }

    #[test]
    fn single_file_runtime_bundle_prefers_runtime_only_for_leaf_host_source() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let options = NativeBinaryOptions::new().target(Target::host()).shared(false);
        assert!(single_file_prefers_runtime_only(
            Some(std::path::Path::new("/tmp/demo.spl")),
            &options
        ));
    }

    #[test]
    fn single_file_runtime_bundle_prefers_runtime_only_for_leaf_host_shared_source() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let options = NativeBinaryOptions::new().target(Target::host()).shared(true);
        assert!(single_file_prefers_runtime_only(
            Some(std::path::Path::new("/tmp/demo.spl")),
            &options
        ));
    }

    #[test]
    fn single_file_runtime_bundle_prefers_runtime_only_for_compiler_like_sources() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let options = NativeBinaryOptions::new().target(Target::host()).shared(false);
        assert!(single_file_prefers_runtime_only(
            Some(std::path::Path::new("/work/src/compiler/80.driver/main.spl")),
            &options
        ));
        assert!(single_file_prefers_runtime_only(
            Some(std::path::Path::new("/work/src/app/cli/main.spl")),
            &options
        ));
    }

    #[test]
    fn single_file_runtime_bundle_removes_native_all_for_leaf_host_source() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let options = NativeBinaryOptions::new()
            .target(Target::host())
            .shared(false)
            .library("simple_native_all");
        let filtered = filter_single_file_runtime_bundle(Some(std::path::Path::new("/tmp/demo.spl")), options);
        assert!(!filtered.libraries.iter().any(|lib| lib == "simple_native_all"));
        assert!(filtered.libraries.iter().any(|lib| lib == "simple_runtime"));
    }

    #[test]
    fn single_file_runtime_bundle_removes_native_all_for_leaf_host_shared_source() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let options = NativeBinaryOptions::new()
            .target(Target::host())
            .shared(true)
            .library("simple_native_all");
        let filtered = filter_single_file_runtime_bundle(Some(std::path::Path::new("/tmp/demo.spl")), options);
        assert!(!filtered.libraries.iter().any(|lib| lib == "simple_native_all"));
        assert!(filtered.libraries.iter().any(|lib| lib == "simple_runtime"));
    }

    #[test]
    fn single_file_runtime_bundle_keeps_native_all_for_cross_targets() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        // Any non-host Linux arch is a cross target; aarch64 is the host here
        // on an aarch64 machine, so pick another arch there.
        let cross_arch = if Target::host().arch == TargetArch::Aarch64 { TargetArch::Riscv64 } else { TargetArch::Aarch64 };
        let options = NativeBinaryOptions::new()
            .target(Target::new(cross_arch, TargetOS::Linux))
            .shared(false)
            .library("simple_native_all");
        let filtered = filter_single_file_runtime_bundle(Some(std::path::Path::new("/tmp/demo.spl")), options);
        assert!(filtered.libraries.iter().any(|lib| lib == "simple_native_all"));
    }

    #[test]
    fn single_file_runtime_bundle_removes_native_all_when_env_requests_all() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let previous = std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE").ok();
        std::env::set_var("SIMPLE_NATIVE_RUNTIME_BUNDLE", "all");

        let options = NativeBinaryOptions::new()
            .target(Target::host())
            .shared(false)
            .library("simple_native_all");
        let filtered = filter_single_file_runtime_bundle(Some(std::path::Path::new("/tmp/demo.spl")), options);

        match previous {
            Some(value) => std::env::set_var("SIMPLE_NATIVE_RUNTIME_BUNDLE", value),
            None => std::env::remove_var("SIMPLE_NATIVE_RUNTIME_BUNDLE"),
        }

        assert!(!filtered.libraries.iter().any(|lib| lib == "simple_native_all"));
        assert!(filtered.libraries.iter().any(|lib| lib == "simple_runtime"));
    }

    #[test]
    fn single_file_runtime_bundle_removes_native_all_when_env_requests_hosted() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let previous = std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE").ok();
        std::env::set_var("SIMPLE_NATIVE_RUNTIME_BUNDLE", "hosted");

        let options = NativeBinaryOptions::new()
            .target(Target::host())
            .shared(false)
            .library("simple_native_all");
        let filtered = filter_single_file_runtime_bundle(Some(std::path::Path::new("/tmp/demo.spl")), options);

        match previous {
            Some(value) => std::env::set_var("SIMPLE_NATIVE_RUNTIME_BUNDLE", value),
            None => std::env::remove_var("SIMPLE_NATIVE_RUNTIME_BUNDLE"),
        }

        assert!(!filtered.libraries.iter().any(|lib| lib == "simple_native_all"));
        assert!(filtered.libraries.iter().any(|lib| lib == "simple_runtime"));
    }

    #[test]
    fn single_file_runtime_bundle_keeps_simple_runtime_for_compiler_like_source() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let options = NativeBinaryOptions::new()
            .target(Target::host())
            .shared(true)
            .library("simple_runtime");
        let filtered = filter_single_file_runtime_bundle(
            Some(std::path::Path::new("/work/src/compiler/80.driver/main.spl")),
            options,
        );
        assert!(filtered.libraries.iter().any(|lib| lib == "simple_runtime"));
        assert!(!filtered.libraries.iter().any(|lib| lib == "simple_native_all"));
    }

    #[test]
    fn single_file_runtime_bundle_keeps_simple_runtime_when_env_requests_hosted() {
        let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
        let previous = std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE").ok();
        std::env::set_var("SIMPLE_NATIVE_RUNTIME_BUNDLE", "hosted");

        let options = NativeBinaryOptions::new()
            .target(Target::host())
            .shared(true)
            .library("simple_runtime");
        let filtered = filter_single_file_runtime_bundle(Some(std::path::Path::new("/tmp/demo.spl")), options);

        match previous {
            Some(value) => std::env::set_var("SIMPLE_NATIVE_RUNTIME_BUNDLE", value),
            None => std::env::remove_var("SIMPLE_NATIVE_RUNTIME_BUNDLE"),
        }

        assert!(filtered.libraries.iter().any(|lib| lib == "simple_runtime"));
        assert!(!filtered.libraries.iter().any(|lib| lib == "simple_native_all"));
    }

    /// Compile a `main`-less library entry to SMF and return its bytes.
    fn compile_library_smf(files: &[(&str, &str)]) -> Vec<u8> {
        let dir = tempfile::tempdir().unwrap();
        for (name, body) in files {
            std::fs::write(dir.path().join(name), body).unwrap();
        }
        let out = dir.path().join("lib.smf");
        let mut compiler = crate::CompilerPipeline::new().unwrap();
        compiler
            .compile(&dir.path().join("lib.spl"), &out)
            .expect("library entry must compile to SMF");
        std::fs::read(&out).unwrap()
    }

    fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
        haystack.windows(needle.len()).any(|w| w == needle)
    }

    /// dynSMF bundle shape: no `fn main`, reaching a `use m.{f as g}` alias.
    /// The alias used to be buried in a synthesized `main` (undefined
    /// identifier), and a `main`-less entry used to become the 219-byte stub.
    #[test]
    fn library_smf_resolves_aliased_import_and_emits_real_code() {
        let bytes = compile_library_smf(&[
            ("a.spl", "fn upd(x: i64) -> i64:\n    x + 1\n"),
            ("b.spl", "use a.{upd as _shared_upd}\n\nfn upd(x: i64) -> i64:\n    _shared_upd(x) * 2\n"),
            ("lib.spl", "use b.{upd}\n\nfn entry_ready() -> i64:\n    upd(20)\n"),
        ]);
        assert!(bytes.len() > 219, "got the {}-byte stub, not real code", bytes.len());
        assert!(contains_bytes(&bytes, b"entry_ready"), "exported function missing from SMF");
    }

    /// Preservation: a file-backed legacy `main = <expr>` entry still takes
    /// the interpreter fallback and emits the constant stub, byte for byte.
    #[test]
    fn file_backed_main_assignment_still_emits_constant_stub() {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("m42.spl");
        let out = dir.path().join("m42.smf");
        std::fs::write(&src, "main = 42\n").unwrap();
        crate::CompilerPipeline::new().unwrap().compile(&src, &out).unwrap();
        // A few interior stub bytes vary between runs; compare size and tail.
        let bytes = std::fs::read(&out).unwrap();
        assert_eq!(bytes.len(), super::generate_smf_bytes(42, None).len());
        assert!(bytes.ends_with(b"main\0"));
    }

    /// Preservation: an in-memory (no source path) main-less module keeps the
    /// interpreter fallback; only file-backed libraries get real codegen.
    #[test]
    fn in_memory_mainless_module_still_emits_constant_stub() {
        let bytes = crate::CompilerPipeline::new()
            .unwrap()
            .compile_source_to_memory("fn f() -> i64:\n    1\n")
            .unwrap();
        // Same stub shape as before (a few interior bytes are not
        // deterministic across calls, so compare size and the symbol table).
        let stub = super::generate_smf_bytes(0, None);
        assert_eq!(bytes.len(), stub.len());
        assert!(bytes.ends_with(b"main\0"));
        assert!(!contains_bytes(&bytes, b"\0f\0"), "real code was emitted for `f`");
    }

    /// Entry with an interpreter-only function (`.?` is `TryOperator` under
    /// AotNative) called from a natively compiled `main`.
    const INTERP_FALLBACK_ENTRY: &str =
        "fn present(v: i64?) -> i64:\n    if v.?:\n        7\n    else:\n        3\n\nfn main() -> i64:\n    present(1)\n";

    /// Reproducer (compile side) for
    /// doc/08_tracking/bug/smf_standalone_interp_fallback_functions_unavailable_2026-06-14.md:
    /// a file-backed module with an interp-routed function compiles to an SMF
    /// that carries the `.interp_snapshot` record pinning its entry source.
    #[test]
    fn file_backed_smf_with_interp_fallback_embeds_snapshot_section() {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("fb.spl");
        let out = dir.path().join("fb.smf");
        std::fs::write(&src, INTERP_FALLBACK_ENTRY).unwrap();
        crate::CompilerPipeline::new()
            .unwrap()
            .compile(&src, &out)
            .expect("interp-only function must not refuse a file-backed SMF");
        let bytes = std::fs::read(&out).unwrap();
        assert!(contains_bytes(&bytes, super::INTERP_SNAPSHOT_SECTION_NAME.as_bytes()));
        assert!(contains_bytes(&bytes, b"\"version\":1"));
        assert!(contains_bytes(&bytes, b"fn present(v: i64?)"), "entry text must travel with the artifact");
    }

    /// Prevention: the snapshot is only ever a pinned ENTRY. An in-memory
    /// module has nothing to pin, so it keeps the fail-closed diagnostic
    /// instead of shipping an SMF whose routed calls resolve to NIL; and a
    /// fully native module emits no section.
    #[test]
    fn interp_snapshot_requires_a_file_backed_entry_and_is_absent_without_fallback() {
        let err = crate::CompilerPipeline::new()
            .unwrap()
            .compile_source_to_memory(INTERP_FALLBACK_ENTRY)
            .expect_err("in-memory interp-only module must stay fail-closed");
        assert!(format!("{err}").contains("cannot compile to standalone SMF"), "{err}");

        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("plain.spl");
        let out = dir.path().join("plain.smf");
        std::fs::write(&src, "fn main() -> i64:\n    5\n").unwrap();
        crate::CompilerPipeline::new().unwrap().compile(&src, &out).unwrap();
        let bytes = std::fs::read(&out).unwrap();
        assert!(!contains_bytes(&bytes, super::INTERP_SNAPSHOT_SECTION_NAME.as_bytes()));
    }

    /// The seeding path round-trips the payload shape the compiler emits and
    /// refuses a foreign version rather than seeding nothing silently.
    #[test]
    fn interp_snapshot_payload_round_trips_and_rejects_unknown_version() {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("fb.spl");
        std::fs::write(&src, INTERP_FALLBACK_ENTRY).unwrap();
        let payload = super::interp_snapshot_payload(&src).unwrap();
        super::seed_interpreter_from_smf_snapshot(&payload).expect("seed from pinned entry on disk");
        std::fs::remove_file(&src).unwrap();
        super::seed_interpreter_from_smf_snapshot(&payload).expect("seed from materialised entry");
        let foreign = br#"{"version":99,"path":"x.spl","source":""}"#;
        let err = super::seed_interpreter_from_smf_snapshot(foreign).expect_err("unknown version");
        assert!(format!("{err}").contains("unsupported payload version"), "{err}");
    }

    #[test]
    fn interp_snapshot_rejects_invalid_struct_layout_bounds_and_vtable_overlap() {
        let _lock = crate::runtime_bridge::COMPILED_STRUCT_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _guard = crate::runtime_bridge::CompiledStructLayoutGuard::new();
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("bad_layout.spl");
        std::fs::write(&src, INTERP_FALLBACK_ENTRY).unwrap();
        let cases = [
            (
                "byte_size below 8",
                serde_json::json!([{
                    "canonical_name": "BadSmall",
                    "display_name": "BadSmall",
                    "type_id": 101,
                    "is_class": false,
                    "byte_size": 4,
                    "has_vtable": false,
                    "vtable_symbol": null,
                    "fields": []
                }]),
            ),
            (
                "field overlaps vtable slot",
                serde_json::json!([{
                    "canonical_name": "BadVtableOverlap",
                    "display_name": "BadVtableOverlap",
                    "type_id": 102,
                    "is_class": false,
                    "byte_size": 16,
                    "has_vtable": true,
                    "vtable_symbol": "__vtable_BadVtableOverlap",
                    "fields": [{"name": "x", "byte_offset": 0, "kind": "I64"}]
                }]),
            ),
            (
                "field exceeds byte_size",
                serde_json::json!([{
                    "canonical_name": "BadOob",
                    "display_name": "BadOob",
                    "type_id": 103,
                    "is_class": false,
                    "byte_size": 8,
                    "has_vtable": false,
                    "vtable_symbol": null,
                    "fields": [{"name": "x", "byte_offset": 8, "kind": "I64"}]
                }]),
            ),
            (
                "f32 field exceeds byte_size",
                serde_json::json!([{
                    "canonical_name": "BadF32Oob",
                    "display_name": "BadF32Oob",
                    "type_id": 104,
                    "is_class": false,
                    "byte_size": 8,
                    "has_vtable": false,
                    "vtable_symbol": null,
                    "fields": [{"name": "f", "byte_offset": 6, "kind": "F32"}]
                }]),
            ),
        ];
        for (label, layouts) in cases {
            let payload = serde_json::json!({
                "version": 1,
                "path": src.display().to_string(),
                "source": INTERP_FALLBACK_ENTRY,
                "struct_layouts": layouts,
            })
            .to_string()
            .into_bytes();
            let err = super::seed_interpreter_from_smf_snapshot(&payload)
                .expect_err(&format!("{label}: must be rejected"));
            assert!(
                format!("{err}").contains("invalid struct layout"),
                "{label}: unexpected error: {err}"
            );
        }
    }

    #[test]
    fn interp_snapshot_resolves_macho_prefixed_vtable_symbol() {
        let _lock = crate::runtime_bridge::COMPILED_STRUCT_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _guard = crate::runtime_bridge::CompiledStructLayoutGuard::new();
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("macho_vt.spl");
        std::fs::write(&src, INTERP_FALLBACK_ENTRY).unwrap();
        let type_id = crate::codegen::shared::struct_runtime_type_id("MachoVtRec");
        let payload = serde_json::json!({
            "version": 1,
            "path": src.display().to_string(),
            "source": INTERP_FALLBACK_ENTRY,
            "struct_layouts": [{
                "canonical_name": "MachoVtRec",
                "display_name": "MachoVtRec",
                "type_id": type_id,
                "is_class": false,
                "byte_size": 16,
                "has_vtable": true,
                "vtable_symbol": "__vtable_MachoVtRec",
                "fields": [{"name": "n", "byte_offset": 8, "kind": "I64"}]
            }]
        })
        .to_string()
        .into_bytes();
        let fake_vt: usize = 0x0000_7777_0000_1234;
        super::seed_interpreter_from_smf_snapshot_with_symbols(&payload, |name| {
            (name == "___vtable_MachoVtRec").then_some(fake_vt)
        })
        .expect("Mach-O leading-underscore vtable symbol must resolve");
        let mut fields = std::collections::HashMap::new();
        fields.insert("n".to_string(), crate::value::Value::Int(42));
        let rv = crate::runtime_bridge::value_to_runtime(&crate::value::Value::Object {
            class: "MachoVtRec".to_string(),
            fields: std::sync::Arc::new(fields),
        });
        assert_eq!(simple_runtime::value::rt_struct_type_id_of(rv), type_id);
        let base = (rv.to_raw() as usize) & !7usize;
        let stored = unsafe { simple_runtime::value::read_struct_u64(base, 0) } as usize;
        assert_eq!(stored, fake_vt);
    }

    // Native parity tests run the result on this machine. MSYSTEM may
    // select GNU tools even when Cargo built the runtime for MSVC.
    fn parity_target(mut host: Target, build_abi: LinkerFlavor) -> Target {
        if host.os == TargetOS::Windows && host.linker_flavor() != build_abi {
            host.linker_flavor_hint = Some(build_abi);
        }
        host
    }

    #[test]
    fn native_parity_targets_follow_windows_build_abi() {
        for (ambient, built) in [
            (LinkerFlavor::Gnu, LinkerFlavor::Msvc),
            (LinkerFlavor::Msvc, LinkerFlavor::Gnu),
        ] {
            let windows = Target {
                os: TargetOS::Windows,
                linker_flavor_hint: Some(ambient),
                ..Target::host()
            };
            assert_eq!(parity_target(windows, built).linker_flavor(), built);
            assert_eq!(parity_target(windows, ambient), windows);
        }
    }

    /// Build `source` as a standalone native binary, run it, return stdout.
    fn native_stdout(source: &str) -> String {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("parity.spl");
        let bin = dir.path().join("parity.bin");
        std::fs::write(&src, source).unwrap();
        let build_abi = if cfg!(target_env = "gnu") { LinkerFlavor::Gnu } else { LinkerFlavor::Msvc };
        let target = parity_target(Target::host(), build_abi);
        let options = NativeBinaryOptions::for_native_executable().output(&bin);
        let options = if target == options.target { options } else { options.target(target) };
        crate::CompilerPipeline::new()
            .unwrap()
            .compile_file_to_native_binary(&src, &bin, Some(options))
            .expect("native build");
        let out = std::process::Command::new(&bin).output().expect("run native binary");
        assert!(out.status.success(), "native binary failed: {:?}", out);
        String::from_utf8(out.stdout).unwrap()
    }

    /// `?` on every subject shape. EXPECTED is the tree-walk interpreter's
    /// output (`SIMPLE_EXECUTION_MODE=interpret simple run`). Before the
    /// lower_try fix the native build continued past nil `[T]?`/`{K:V}?`/
    /// tuple?/`Option` None and lost present collections.
    ///
    /// Exception, `N1` (`any_try(true)`): `?` on a bare PRESENT value held as
    /// untyped/`ANY` is rejected by the interpreter at run time ("? operator
    /// requires Result or Option type"). Natively it is the identity (the
    /// value continues, `N1 3`) via `rt_unwrap_or_trap`; it must never read
    /// as nil and continue silently, which is what `rt_enum_payload` did.
    const TRY_FORMS_SRC: &str = r#"fn arr_opt(flag: bool) -> [u8]?:
    if flag:
        return [7u8, 8u8, 9u8]
    nil

fn arr_try(flag: bool) -> [u8]?:
    val a = arr_opt(flag)?
    print "arr_try continued len={a.len()}"
    [a[0], a[2]]

fn dict_opt(flag: bool) -> Dict<text, i64>?:
    if flag:
        return {"k": 5}
    nil

fn dict_try(flag: bool) -> i64?:
    val d = dict_opt(flag)?
    print "dict_try continued"
    d["k"] + 1

fn tup_opt(flag: bool) -> (i64, i64)?:
    if flag:
        return (3, 4)
    nil

fn tup_try(flag: bool) -> i64?:
    val t = tup_opt(flag)?
    print "tup_try continued"
    t.0 * 10 + t.1

fn enum_opt(flag: bool) -> Option<i64>:
    if flag:
        return Some(41)
    None

fn enum_try(flag: bool) -> Option<i64>:
    val v = enum_opt(flag)?
    print "enum_try continued"
    Some(v + 1)

fn any_src(flag: bool):
    if flag:
        return [1, 2, 3]
    nil

fn any_try(flag: bool) -> i64?:
    val v = any_src(flag)?
    print "any_try continued"
    v.len()

fn res(x: i64) -> Result<i64, text>:
    if x < 0:
        return Err("neg")
    Ok(x * 2)

fn res_try(x: i64) -> Result<i64, text>:
    val v = res(x)?
    print "res_try continued"
    Ok(v + 1)

fn loop_try(n: i64) -> Result<i64, text>:
    var acc = 0
    var i = 0
    while i < n:
        if i == 2:
            val bad = res(-1)?
            acc = acc + bad
        val r = res(i)?
        acc = acc + r
        i = i + 1
    Ok(acc)

fn err_any(flag: bool):
    if flag:
        return Err("boom")
    Some(5)

fn opt_from_any(flag: bool) -> Option<i64>:
    val o: Option<i64> = err_any(flag)
    val v = o?
    print "opt_from_any continued"
    Some(v + 1)

fn falsy(k: i64) -> Option<i64>:
    if k == 0:
        return Some(0)
    None

fn falsy_try(k: i64) -> Option<i64>:
    val v = falsy(k)?
    print "falsy_try continued v={v}"
    Some(v + 10)

fn show_arr(a: [u8]?) -> text:
    if val x = a:
        return "arr[{x[0]},{x[1]}]"
    "nil"

fn show_i(v: i64?) -> text:
    if val x = v:
        return "{x}"
    "nil"

fn main():
    print "A1 {show_arr(arr_try(true))}"
    print "A2 {show_arr(arr_try(false))}"
    print "D1 {show_i(dict_try(true))}"
    print "D2 {show_i(dict_try(false))}"
    print "T1 {show_i(tup_try(true))}"
    print "T2 {show_i(tup_try(false))}"
    match enum_try(true):
        case Some(v): print "E1 {v}"
        case None: print "E1 none"
    match enum_try(false):
        case Some(v): print "E2 {v}"
        case None: print "E2 none"
    print "N1 {show_i(any_try(true))}"
    print "N2 {show_i(any_try(false))}"
    match res_try(5):
        case Ok(v): print "R1 {v}"
        case Err(e): print "R1 err {e}"
    match res_try(-5):
        case Ok(v): print "R2 {v}"
        case Err(e): print "R2 err {e}"
    match loop_try(2):
        case Ok(v): print "L1 {v}"
        case Err(e): print "L1 err {e}"
    match loop_try(5):
        case Ok(v): print "L2 {v}"
        case Err(e): print "L2 err {e}"
    # Only the absence of "opt_from_any continued" is observed here: a native
    # `match` on an Option slot holding a Result.Err is a separate question.
    val r1 = opt_from_any(true)
    print "X1 returned"
    match opt_from_any(false):
        case Some(v): print "X2 {v}"
        case None: print "X2 none"
        case _: print "X2 propagated"
    match falsy_try(0):
        case Some(v): print "F1 {v}"
        case None: print "F1 none"
    match falsy_try(1):
        case Some(v): print "F2 {v}"
        case None: print "F2 none"
"#;

    const TRY_FORMS_EXPECTED: &str = "arr_try continued len=3\nA1 arr[7,9]\nA2 nil\ndict_try continued\nD1 6\nD2 nil\ntup_try continued\nT1 34\nT2 nil\nenum_try continued\nE1 42\nE2 none\nany_try continued\nN1 3\nN2 nil\nres_try continued\nR1 11\nR2 err neg\nL1 2\nL2 err neg\nX1 returned\nopt_from_any continued\nX2 6\nfalsy_try continued v=0\nF1 10\nF2 none\n";

    #[test]
    fn native_try_operator_matches_interpreter_on_every_subject_shape() {
        assert_eq!(native_stdout(TRY_FORMS_SRC), TRY_FORMS_EXPECTED);
    }

    /// Constructs admitted to AotNative by the compilability relaxation
    /// (`?`, `??`, slices, `[v; n]` static/dynamic/u8/text, int-literal match).
    /// EXPECTED is the interpreter's output.
    const CONSTRUCTS_SRC: &str = r#"fn half(x: i64) -> Result<i64, text>:
    if x % 2 != 0:
        return Err("odd")
    Ok(x / 2)

fn quarter(x: i64) -> Result<i64, text>:
    val h = half(x)?
    half(h)

fn maybe_arr(flag: bool) -> [u8]?:
    if flag:
        return Some([1u8, 2u8, 3u8])
    nil

fn arr_or_empty(flag: bool) -> [u8]:
    maybe_arr(flag) ?? []

fn opt_or(v: i64?) -> i64:
    v ?? 99

fn mid(s: text) -> text:
    s[1:3]

fn rev(s: text) -> text:
    val n = s.len()
    var out: [text] = []
    var i = n - 1
    while i >= 0:
        out.push(s[i:i + 1])
        i = i - 1
    out.join("")

fn tail_from(xs: [i64], k: i64) -> [i64]:
    xs[k:]

fn fill_sum(n: i64) -> i64:
    var a: [i64] = [0; n]
    var i = 0
    while i < n:
        a[i] = i * 3
        i = i + 1
    var s = 0
    for v in a:
        s = s + v
    s

fn fixed_bytes() -> i64:
    var b: [u8] = [0u8; 64]
    b[63] = 7u8
    b.len() + b[63].to_i64()

fn text_fill() -> text:
    var t: [text] = [""; 4]
    t[0] = "a"
    t[3] = "z"
    t.join("-")

fn tier(code: i64) -> i64:
    match code:
        case 0: 10
        case 1: 11
        case 2: 12
        case _: -1

fn main():
    match quarter(8):
        case Ok(v): print "q8={v}"
        case Err(e): print "q8err={e}"
    match quarter(6):
        case Ok(v): print "q6={v}"
        case Err(e): print "q6err={e}"
    print "arr_t={arr_or_empty(true).len()} arr_f={arr_or_empty(false).len()}"
    print "opt={opt_or(5)} none={opt_or(nil)}"
    print "mid={mid("abcdef")} rev={rev("hello")}"
    val tl = tail_from([1, 2, 3, 4, 5], 2)
    print "tail={tl.len()} first={tl[0]}"
    print "fill={fill_sum(10)} bytes={fixed_bytes()} text={text_fill()}"
    print "tier={tier(0)},{tier(2)},{tier(9)}"
"#;

    const CONSTRUCTS_EXPECTED: &str = "q8=2\nq6err=odd\narr_t=3 arr_f=0\nopt=5 none=99\nmid=bc rev=olleh\ntail=3 first=3\nfill=135 bytes=71 text=a---z\ntier=10,12,-1\n";

    #[test]
    fn native_admitted_constructs_match_interpreter() {
        assert_eq!(native_stdout(CONSTRUCTS_SRC), CONSTRUCTS_EXPECTED);
    }

    /// A library with a liftable module global has no script body to wrap and
    /// was refused with "could not be lowered to a real `main`".
    #[test]
    fn library_smf_with_module_global_emits_real_code() {
        let bytes = compile_library_smf(&[("lib.spl", "val K = 5\n\nfn add_k(x: i64) -> i64:\n    x + K\n")]);
        assert!(bytes.len() > 219, "got the {}-byte stub, not real code", bytes.len());
        assert!(contains_bytes(&bytes, b"add_k"), "exported function missing from SMF");
    }

    #[test]
    fn native_generic_future_and_await_now_preserve_ready_value() {
        let src = r#"enum Poll<T>:
    Ready(T)
    Pending

class Future<T>:
    poll_result: Poll<T>

    static fn from_value(value: T) -> Future<T>:
        Future(poll_result: Poll.Ready(value))

    static fn pending() -> Future<T>:
        Future(poll_result: Poll.Pending)

    fn poll() -> Poll<T>:
        self.poll_result

fn await_polls_probe<T>(f: Future<T>, max_polls: i64) -> Poll<T>:
    var n = 0
    while n < max_polls:
        val p: Poll<T> = f.poll()
        match p:
            case Poll.Ready(v): return Poll.Ready(v)
            case Poll.Pending: n = n + 1
    Poll.Pending

fn await_now_probe<T>(f: Future<T>) -> T:
    val p: Poll<T> = await_polls_probe(f, 100)
    match p:
        case Poll.Ready(v): v
        case Poll.Pending: panic("pending")

@representation_boundary(kind: "ffi", reason: "dead boundary helper")
fn unused_boundary() -> i64:
    1

fn unused_exists(o: i64?) -> bool:
    o.?

fn main():
    val f = Future<i64>.from_value(41)
    val p = f.poll()
    match p:
        case Poll.Ready(v): print "direct={v}"
        case Poll.Pending: print "direct=pending"
    val awaited = await_now_probe(f)
    print "awaited={awaited}"
"#;
        assert_eq!(native_stdout(src), "direct=41\nawaited=41\n");
    }
}
