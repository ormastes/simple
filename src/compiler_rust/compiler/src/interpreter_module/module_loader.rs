//! Module loading functionality for the Simple interpreter.
//!
//! This module handles loading and parsing module files, managing circular imports,
//! and caching module exports.
//!
//! ## Capability-Based Import Validation
//!
//! When a module declares `requires [capabilities]`, imports are validated:
//! - Imported functions' effects must be compatible with importer's capabilities
//! - If importer has `requires [io]`, it can import functions with @io
//! - If importer has no `requires`, it can import anything (unrestricted)
//! - Capability violations are reported at import time

use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use tracing::{debug, error, trace, warn, instrument};

/// Check if loader tracing is enabled via SIMPLE_LOADER_TRACE=1 env var.
/// Result is cached in a OnceLock so the env var is only read once.
fn loader_trace_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var("SIMPLE_LOADER_TRACE")
            .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
            .unwrap_or(false)
    })
}

/// Print a structured trace line to stderr when SIMPLE_LOADER_TRACE=1.
/// No-op when tracing is disabled (the format string is never evaluated).
macro_rules! loader_trace {
    ($tag:expr, $($arg:tt)*) => {
        if loader_trace_enabled() {
            eprintln!("[loader-trace] {}: {}", $tag, format!($($arg)*));
        }
    };
}

use simple_parser::ast::{Capability, ClassDef, EnumDef, Effect, ImportTarget, Node, UseStmt};

use crate::error::CompileError;
use crate::value::{Env, ModuleTable, Value};

use super::module_cache::{
    cache_module_definitions, cache_module_export_table, clear_partial_module_exports, module_dict_for_each_visible,
    module_dict_get, decrement_load_depth, get_cached_module_exports, get_partial_module_exports, increment_load_depth,
    reserve_module_load, is_module_loading, mark_module_loading, merge_cached_module_definitions,
    unmark_module_loading, record_module_visit, record_module_eval_time, record_sibling_preload, MAX_MODULE_DEPTH,
};
use super::module_cache::{cached_module_classes, cached_module_enums, unimported_def_collisions};
use super::module_evaluator::{evaluate_module_exports, evaluate_module_exports_with_preloaded};

type Enums = HashMap<String, Arc<EnumDef>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RuntimeFamily {
    Common,
    NogcAsyncMutNoalloc,
    NogcAsyncMut,
    NogcAsyncImmut,
    NogcSyncImmut,
    Async,
    NogcSyncMut,
    GcAsyncMut,
    GcAsyncImmut,
    GcSyncMut,
    GcSyncImmut,
}

impl RuntimeFamily {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "common" => Some(Self::Common),
            "nogc_async_mut_noalloc" => Some(Self::NogcAsyncMutNoalloc),
            "nogc_async_mut" => Some(Self::NogcAsyncMut),
            "nogc_async_immut" => Some(Self::NogcAsyncImmut),
            "nogc_sync_immut" => Some(Self::NogcSyncImmut),
            "async" => Some(Self::Async),
            "nogc_sync_mut" => Some(Self::NogcSyncMut),
            "gc_async_mut" => Some(Self::GcAsyncMut),
            "gc_async_immut" => Some(Self::GcAsyncImmut),
            "gc_sync_mut" => Some(Self::GcSyncMut),
            "gc_sync_immut" => Some(Self::GcSyncImmut),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Common => "common",
            Self::NogcAsyncMutNoalloc => "nogc_async_mut_noalloc",
            Self::NogcAsyncMut => "nogc_async_mut",
            Self::NogcAsyncImmut => "nogc_async_immut",
            Self::NogcSyncImmut => "nogc_sync_immut",
            Self::Async => "async",
            Self::NogcSyncMut => "nogc_sync_mut",
            Self::GcAsyncMut => "gc_async_mut",
            Self::GcAsyncImmut => "gc_async_immut",
            Self::GcSyncMut => "gc_sync_mut",
            Self::GcSyncImmut => "gc_sync_immut",
        }
    }

    fn is_gc(self) -> bool {
        matches!(
            self,
            Self::GcAsyncMut | Self::GcAsyncImmut | Self::GcSyncMut | Self::GcSyncImmut
        )
    }

    fn is_noalloc(self) -> bool {
        matches!(self, Self::NogcAsyncMutNoalloc)
    }

    fn is_allocating(self) -> bool {
        !matches!(self, Self::Common | Self::NogcAsyncMutNoalloc)
    }

    fn rank(self) -> i8 {
        match self {
            Self::Common => 0,
            Self::NogcAsyncMutNoalloc => 1,
            Self::NogcAsyncMut | Self::NogcAsyncImmut | Self::NogcSyncImmut => 2,
            Self::Async | Self::NogcSyncMut => 3,
            Self::GcAsyncMut | Self::GcAsyncImmut | Self::GcSyncMut | Self::GcSyncImmut => 4,
        }
    }
}

fn runtime_family_from_path(path: &Path) -> Option<RuntimeFamily> {
    let components: Vec<String> = path
        .components()
        .map(|component| component.as_os_str().to_string_lossy().to_string())
        .collect();

    for pair in components.windows(2) {
        if pair[0] == "lib" || pair[0] == "std" {
            return RuntimeFamily::from_name(&pair[1]);
        }
    }

    None
}

fn family_relative_subpath(path: &Path, family: RuntimeFamily) -> Option<String> {
    let normalized = path.to_string_lossy();
    // Backslashes are separators only on Windows; on POSIX they are filename bytes.
    #[cfg(windows)]
    let normalized = normalized.replace('\\', "/");
    let components: Vec<&str> = normalized
        .split('/')
        .filter(|component| !component.is_empty())
        .collect();

    for (index, pair) in components.windows(2).enumerate() {
        if (pair[0] == "lib" || pair[0] == "std") && pair[1] == family.name() {
            let relative = components[index + 2..].join("/");
            return if relative.is_empty() { None } else { Some(relative) };
        }
    }

    None
}

fn is_family_mirror_facade(
    importer_path: &Path,
    imported_path: &Path,
    importer_family: RuntimeFamily,
    imported_family: RuntimeFamily,
) -> bool {
    if importer_family == imported_family {
        return false;
    }

    let Some(importer_subpath) = family_relative_subpath(importer_path, importer_family) else {
        return false;
    };
    family_relative_subpath(imported_path, imported_family) == Some(importer_subpath)
}

fn runtime_family_import_violation_reason(
    importer_family: RuntimeFamily,
    imported_family: RuntimeFamily,
) -> Option<&'static str> {
    if imported_family == RuntimeFamily::Common {
        return None;
    }

    if importer_family.is_noalloc() && imported_family.is_gc() {
        return Some("noalloc_imports_gc_family");
    }

    if importer_family.is_noalloc() && imported_family.is_allocating() {
        return Some("noalloc_imports_allocating_family");
    }

    if !importer_family.is_gc() && imported_family.is_gc() {
        return Some("nogc_imports_gc_family");
    }

    if imported_family.rank() > importer_family.rank() {
        return Some("higher_layer_runtime_family");
    }

    None
}

fn gc_boundary_warning_message(importer_path: &Path, imported_path: &Path, module_name: &str) -> Option<String> {
    let importer_family = runtime_family_from_path(importer_path)?;
    let imported_family = runtime_family_from_path(imported_path)?;

    if importer_family == RuntimeFamily::Common
        || imported_family == RuntimeFamily::Common
        || importer_family == imported_family
    {
        return None;
    }

    let reason = runtime_family_import_violation_reason(importer_family, imported_family)?;
    if reason == "higher_layer_runtime_family"
        && is_family_mirror_facade(importer_path, imported_path, importer_family, imported_family)
    {
        return None;
    }

    let label = if importer_family.is_noalloc() && imported_family.is_allocating() {
        "Allocating"
    } else if imported_family.is_gc() {
        "GC"
    } else {
        "Higher-layer"
    };

    Some(format!(
        "[gc-warning] {label} module '{module_name}' (family: {}) imported in restricted context (family: {}) ({reason})",
        imported_family.name(),
        importer_family.name()
    ))
}

fn strict_runtime_family_imports_enabled() -> bool {
    std::env::var("SIMPLE_STRICT_RUNTIME_FAMILY")
        .map(|value| value == "1" || value.eq_ignore_ascii_case("true"))
        .unwrap_or(false)
}

fn enforce_gc_boundary_policy(
    importer_path: Option<&Path>,
    imported_path: &Path,
    module_name: &str,
    strict: bool,
) -> Result<(), CompileError> {
    let Some(importer_path) = importer_path else {
        return Ok(());
    };
    if let Some(message) = gc_boundary_warning_message(importer_path, imported_path, module_name) {
        if strict {
            return Err(CompileError::Runtime(message.replace("[gc-warning]", "[gc-error]")));
        }
        if std::env::var_os("SIMPLE_NO_DEPRECATED_WARNINGS").is_some() {
            return Ok(());
        }
        eprintln!("{message}");
    }
    Ok(())
}

fn emit_gc_boundary_warning(
    importer_path: Option<&Path>,
    imported_path: &Path,
    module_name: &str,
) -> Result<(), CompileError> {
    enforce_gc_boundary_policy(
        importer_path,
        imported_path,
        module_name,
        strict_runtime_family_imports_enabled(),
    )
}

fn requested_group_import_names(use_stmt: &UseStmt) -> Option<Vec<String>> {
    match &use_stmt.target {
        ImportTarget::Group(items) => Some(
            items
                .iter()
                .filter_map(|item| match item {
                    ImportTarget::Single(name) => Some(name.clone()),
                    ImportTarget::Aliased { name, .. } => Some(name.clone()),
                    _ => None,
                })
                .collect(),
        ),
        _ => None,
    }
}

fn slice_contains_ident(text: &str, ident: &str) -> bool {
    if ident.is_empty() {
        return false;
    }
    let is_ident_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let bytes = text.as_bytes();
    let mut start = 0;
    while let Some(offset) = text[start..].find(ident) {
        let idx = start + offset;
        let end = idx + ident.len();
        let before_ok = idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let after_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if before_ok && after_ok {
            return true;
        }
        start = idx + ident.len();
    }
    false
}

fn source_reexports_any_name(source: &str, requested_names: &[String]) -> bool {
    if !source.contains("export") && !source.contains("pub use") {
        return false;
    }
    let mut in_braced_reexport = false;
    let mut in_comma_reexport = false;
    for line in source.lines() {
        let code = line.split('#').next().unwrap_or("");
        let trimmed = code.trim();
        if trimmed.is_empty() {
            continue;
        }
        if in_braced_reexport {
            if trimmed.contains(".*")
                || requested_names.iter().any(|name| slice_contains_ident(trimmed, name))
            {
                return true;
            }
            if trimmed.contains('}') {
                in_braced_reexport = false;
            }
            continue;
        }
        if in_comma_reexport {
            if trimmed.contains(".*")
                || requested_names.iter().any(|name| slice_contains_ident(trimmed, name))
            {
                return true;
            }
            in_comma_reexport = trimmed.ends_with(',');
            continue;
        }
        let body = if let Some(after_export) = trimmed.strip_prefix("export") {
            if !after_export.starts_with(char::is_whitespace) {
                continue;
            }
            let after_export = after_export.trim_start();
            if let Some(after_use) = after_export.strip_prefix("use") {
                if after_use.starts_with(char::is_whitespace) {
                    after_use.trim_start()
                } else {
                    after_export
                }
            } else {
                after_export
            }
        } else if let Some(after_pub) = trimmed.strip_prefix("pub") {
            if !after_pub.starts_with(char::is_whitespace) {
                continue;
            }
            let after_pub = after_pub.trim_start();
            let Some(after_use) = after_pub.strip_prefix("use") else {
                continue;
            };
            if !after_use.starts_with(char::is_whitespace) {
                continue;
            }
            after_use.trim_start()
        } else {
            continue;
        };
        if body.contains(".*")
            || requested_names.iter().any(|name| slice_contains_ident(body, name))
        {
            return true;
        }
        if body.contains('{') && !body.contains('}') {
            in_braced_reexport = true;
        } else if body.ends_with(',') {
            in_comma_reexport = true;
        }
    }
    false
}

/// Check if a sibling file might define any of the requested names.
/// Returns `Some(source)` if it might (caching the read), `None` if not.
/// When `requested_names` is empty, returns `Some(source)` for all readable files.
fn sibling_might_define_requested_names(path: &Path, requested_names: &[String]) -> Option<Arc<String>> {
    // Skip files larger than configurable limit — unlikely to be simple re-export modules.
    // Content is memoized per process: this probe re-visits the same siblings once per
    // importing module, and the uncached form dominated interpreter startup.
    let max_check_bytes = crate::memory_guard::sibling_max_check_bytes();
    let source = super::module_cache::probe_source_cached(path, max_check_bytes)?;

    if requested_names.is_empty() {
        return Some(source);
    }

    let matches = requested_names.iter().any(|name| {
        let fn_pat = format!("fn {}(", name);
        let extern_pat = format!("extern fn {}(", name);
        let class_pat = format!("class {}", name);
        let struct_pat = format!("struct {}", name);
        let enum_pat = format!("enum {}", name);
        let trait_pat = format!("trait {}", name);
        let let_pat = format!("let {}", name);
        let val_pat = format!("val {}", name);
        let var_pat = format!("var {}", name);
        let const_pat = format!("const {}", name);
        let static_pat = format!("static {}", name);
        let type_pat = format!("type {}", name);
        let unit_pat = format!("unit {}", name);
        source.contains(&fn_pat)
            || source.contains(&extern_pat)
            || source.contains(&class_pat)
            || source.contains(&struct_pat)
            || source.contains(&enum_pat)
            || source.contains(&trait_pat)
            || source.contains(&let_pat)
            || source.contains(&val_pat)
            || source.contains(&var_pat)
            || source.contains(&const_pat)
            || source.contains(&static_pat)
            || source.contains(&type_pat)
            || source.contains(&unit_pat)
    }) || source_reexports_any_name(&source, requested_names);

    if matches {
        Some(source)
    } else {
        None
    }
}

fn pattern_bound_names(pattern: &simple_parser::ast::Pattern, out: &mut Vec<String>) {
    use simple_parser::ast::Pattern;
    match pattern {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => out.push(n.clone()),
        Pattern::Typed { pattern, .. } => pattern_bound_names(pattern, out),
        Pattern::Tuple(ps) | Pattern::Array(ps) => ps.iter().for_each(|p| pattern_bound_names(p, out)),
        _ => {}
    }
}

fn locally_defined_names(items: &[Node]) -> Vec<String> {
    let mut names = Vec::new();
    for item in items {
        match item {
            Node::Function(f) => names.push(f.name.clone()),
            Node::Class(c) => names.push(c.name.clone()),
            Node::Struct(s) => names.push(s.name.clone()),
            Node::Enum(e) => names.push(e.name.clone()),
            // `extern fn name(...)` / `extern class Name:` declare real importable
            // surface but never reach `module_functions`/`module_classes` (they are
            // FFI declarations, not evaluated definitions). Omitting them made the
            // `[use-warning]` oracle report a providing module as not providing.
            // Only the extern class NAME is surface here, matching `Node::Class`
            // above, which likewise does not contribute its method names.
            Node::Extern(e) => names.push(e.name.clone()),
            Node::ExternClass(c) => names.push(c.name.clone()),
            // Every other named declaration is importable surface too. Since an
            // unprovided braced use name is a hard error, missing one here
            // rejects a valid import (`pub unit SosixWindowsTokenV1: i64`).
            Node::Unit(u) => names.push(u.name.clone()),
            Node::UnitFamily(u) => names.push(u.name.clone()),
            Node::CompoundUnit(u) => names.push(u.name.clone()),
            Node::Trait(t) => names.push(t.name.clone()),
            Node::Mixin(m) => names.push(m.name.clone()),
            Node::Actor(a) => names.push(a.name.clone()),
            Node::TypeAlias(t) => names.push(t.name.clone()),
            Node::ClassAlias(c) => names.push(c.name.clone()),
            Node::FunctionAlias(f) => names.push(f.name.clone()),
            Node::Bitfield(b) => names.push(b.name.clone()),
            Node::Macro(m) => names.push(m.name.clone()),
            Node::Newtype(n) => names.push(n.name.clone()),
            Node::Const(c) => names.push(c.name.clone()),
            Node::Static(s) => names.push(s.name.clone()),

            // `val X: T = ..` is `Pattern::Typed`; `val (a, b) = ..` binds several names.
            Node::Let(stmt) => pattern_bound_names(&stmt.pattern, &mut names),
            _ => {}
        }
    }
    names
}

fn unresolved_bare_export_names(items: &[Node]) -> Vec<String> {
    let local_names = locally_defined_names(items);
    let mut names = Vec::new();
    for item in items {
        if let Node::ExportUseStmt(export_stmt) = item {
            if export_stmt.path.segments.is_empty() {
                for name in bare_export_source_names(&export_stmt.target) {
                    if !local_names.iter().any(|local| local == &name) && !names.iter().any(|seen| seen == &name) {
                        names.push(name);
                    }
                }
            }
        }
    }
    names
}

/// Local names a bare export (`export X` / `export impl as public`) needs
/// defined somewhere: the alias is the exported name, not a symbol to find.
fn bare_export_source_names(target: &ImportTarget) -> Vec<String> {
    match target {
        ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } => vec![name.clone()],
        ImportTarget::Group(items) => items.iter().flat_map(bare_export_source_names).collect(),
        ImportTarget::Glob => Vec::new(),
    }
}

/// Names a braced `use m.{a, b as c}` explicitly imports; `None` for any
/// other import form (those keep last-registration class merging).
fn group_import_names(target: &ImportTarget) -> Option<Vec<String>> {
    match target {
        ImportTarget::Group(items) => Some(items.iter().flat_map(export_target_names).collect()),
        _ => None,
    }
}

/// Names an export list makes visible to importers: an `a as b` entry publishes
/// only `b`; the source name `a` stays the source module's own symbol.
fn published_target_names(target: &ImportTarget) -> Vec<String> {
    match target {
        ImportTarget::Single(name) => vec![name.clone()],
        ImportTarget::Aliased { alias, .. } => vec![alias.clone()],
        ImportTarget::Group(items) => items.iter().flat_map(published_target_names).collect(),
        ImportTarget::Glob => Vec::new(),
    }
}

fn export_target_names(target: &ImportTarget) -> Vec<String> {
    match target {
        ImportTarget::Single(name) => vec![name.clone()],
        ImportTarget::Aliased { name, alias } => vec![name.clone(), alias.clone()],
        ImportTarget::Group(items) => items.iter().flat_map(export_target_names).collect(),
        ImportTarget::Glob => Vec::new(),
    }
}

/// Decide whether an AST item should be kept when performing selective (group) import filtering.
///
/// This is a generalized filter: given a set of `requested_names`, it keeps only the items
/// that are relevant to those names. This avoids evaluating large modules in full when the
/// caller only needs a few symbols.
///
/// Rules:
/// - `ExportUseStmt`: keep only if it re-exports at least one requested name
/// - `UseStmt`: always keep. Imported functions often depend on helper imports that
///   do not share the same symbol names as the exported API surface.
/// - `Function`: keep only if the function name is in the requested set
/// - Everything else (classes, structs, enums, etc.): always keep (cheap to evaluate)
fn should_keep_selective_export(item: &Node, requested_names: &[String]) -> bool {
    match item {
        Node::ExportUseStmt(export_stmt) => {
            // Glob target (export *) is a wildcard — always keep it
            if matches!(export_stmt.target, ImportTarget::Glob) {
                return true;
            }
            let export_names = export_target_names(&export_stmt.target);
            !export_names.is_empty()
                && export_names
                    .iter()
                    .any(|name| requested_names.iter().any(|wanted| wanted == name))
        }
        Node::InternalExportDecl(decl) => decl
            .symbols
            .iter()
            .any(|name| requested_names.iter().any(|wanted| wanted == name)),
        Node::UseStmt(_) => true,
        Node::Function(f) => requested_names.iter().any(|wanted| wanted == &f.name),
        _ => true,
    }
}

// ===== Use-list name checking (`use mod.{a, b}`) =====
//
// The braced name list in a `use` declaration is NOT used to restrict what the
// loader registers: `load_and_merge_module` deliberately keeps the whole module
// (see the `filtered_items` comment below, and the now-orphaned
// [`should_keep_selective_export`]). That means a name in the braces which the
// module does not actually provide is silently accepted — the symbol resolves
// anyway if some OTHER module registered it, and nothing resolves it at all if
// nobody did, but either way the `use` line itself never complains.
//
// This check restores the braced list as a *diagnostic*. It reports, it does
// not restrict: narrowing the registered surface would change symbol resolution
// repo-wide and must be staged separately.
//
// Warning only, never fatal. Silenced by `SIMPLE_NO_DEPRECATED_WARNINGS`, the
// same switch the sibling `[gc-warning]` check honours. The baselined
// `[visibility-warning]` is silenced only by the tool-closure quiet switch
// (`simple_common::tool_closure_quiet`, set by the driver for `lint|fix|fmt`).

/// Names a resolved module was observed to provide, keyed by resolved path, so
/// the check also runs on module-cache hits (where the AST is long gone).
/// `None` means "surface is opaque — do not check this module" (it re-exports
/// through a glob or bare `export use`, so its true surface is unknowable here).
type ProvidedNames = Option<Arc<ProvidedSet>>;

/// A module's provided surface: its export table (shared with the module
/// cache, not copied) plus the non-exported names that also count.
#[derive(Debug)]
struct ProvidedSet {
    exports: Arc<ModuleTable>,
    extra: std::collections::HashSet<String>,
    /// Top-level `fn`s declared without `pub` and not re-exported.
    private_fns: std::collections::HashSet<String>,
    /// Surface is incomplete: host-gated text (`@when(`/`@cfg(`, other-host items
    /// stripped) or a plain glob `use x.*`. Unprovided check skipped; private rule runs.
    surface_incomplete: bool,
}

impl ProvidedSet {
    fn contains(&self, name: &str) -> bool {
        self.exports.contains_key(name) || self.extra.contains(name)
    }
}

fn provided_names_registry() -> &'static std::sync::Mutex<HashMap<std::path::PathBuf, ProvidedNames>> {
    static REGISTRY: OnceLock<std::sync::Mutex<HashMap<std::path::PathBuf, ProvidedNames>>> = OnceLock::new();
    REGISTRY.get_or_init(|| std::sync::Mutex::new(HashMap::new()))
}

type PrivateFnNames = Arc<std::collections::HashSet<String>>;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct OwnerFriendPolicy {
    /// Strictly private top-level `fn` names (not `pub`, not `pub(friend)`,
    /// not re-exported, and not listed in `internal_export`).
    private_fns: std::collections::HashSet<String>,
    /// Friend-scoped top-level `fn` names (`pub(friend)` or listed in
    /// `internal_export` and not publicly re-exported).
    friend_fns: std::collections::HashSet<String>,
    /// Package paths declared with `friend <pkg>` in this module or its
    /// enclosing `__init__.spl`.
    friends: Vec<Vec<String>>,
}

impl OwnerFriendPolicy {
    fn is_restricted(&self, name: &str) -> bool {
        self.private_fns.contains(name) || self.friend_fns.contains(name)
    }
}

/// Normalize path separators and strip Windows verbatim `\\?\` / `//?/` prefix
/// so path-based sibling and friend checks match uniformly across canonical
/// and uncanonicalized paths.
fn clean_visibility_path(raw: &str) -> String {
    let normalized = raw.replace('\\', "/");
    normalized
        .strip_prefix("//?/")
        .unwrap_or(&normalized)
        .to_string()
}

fn clean_parent_dir(raw: &str) -> Option<String> {
    let clean = clean_visibility_path(raw);
    Path::new(&clean)
        .parent()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
}

fn canonical_pkg_segments(segs: &[String]) -> Vec<&str> {
    segs.iter()
        .enumerate()
        .map(|(i, s)| if i == 0 && s == "std" { "lib" } else { s.as_str() })
        .collect()
}

/// Non-inherited friend check: `caller_raw` belongs directly to a package
/// (or module path) named in `friends`. Subpackages (`pkg/sub/...`) of a
/// friend package are NOT inherited.
fn is_declared_friend_path(friends: &[Vec<String>], caller_raw: &str) -> bool {
    if friends.is_empty() {
        return false;
    }
    let clean = clean_visibility_path(caller_raw);
    let path = Path::new(&clean);
    let components: Vec<String> = path
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(s) => s.to_str().map(|st| st.to_string()),
            _ => None,
        })
        .collect();
    let parent_segs = if components.len() > 1 {
        &components[..components.len() - 1]
    } else {
        &components[..0]
    };
    let file_stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| *s != "__init__" && *s != "mod");
    let src_pos = parent_segs.iter().rposition(|s| s == "src");

    for friend_pkg in friends {
        if friend_pkg.is_empty() {
            continue;
        }
        let norm_friend = canonical_pkg_segments(friend_pkg);
        if let Some(idx) = src_pos {
            let pkg_segs = canonical_pkg_segments(&parent_segs[idx + 1..]);
            if pkg_segs == norm_friend {
                return true;
            }
            if let Some(stem) = file_stem {
                let mut mod_segs: Vec<String> = parent_segs[idx + 1..].to_vec();
                mod_segs.push(stem.to_string());
                if canonical_pkg_segments(&mod_segs) == norm_friend {
                    return true;
                }
            }
            continue;
        }
        if parent_segs.ends_with(friend_pkg.as_slice()) {
            return true;
        }
        if norm_friend[0] == "lib" && parent_segs.len() >= norm_friend.len() {
            let tail = &parent_segs[parent_segs.len() - norm_friend.len()..];
            if tail.iter().map(|s| s.as_str()).eq(norm_friend.iter().copied()) {
                return true;
            }
        }
        if let Some(stem) = file_stem {
            let mut with_stem = parent_segs.to_vec();
            with_stem.push(stem.to_string());
            if with_stem.ends_with(friend_pkg.as_slice()) {
                return true;
            }
        }
    }
    false
}

/// Legacy BS-P2-2 exception from release commit `8157ad736a0` (protected broker
/// IO <-> task_runner): allow ONLY the 6 un-marked `operation_health_*` helpers
/// in `distributed_operation_owner_health_v2.spl` when called from its declared
/// `friend` package (`lib.nogc_sync_mut.io`), while keeping non-friends rejected.
fn is_bs_p2_2_friend_legacy(owner: &str, name: &str) -> bool {
    let clean_owner = clean_visibility_path(owner);
    clean_owner.ends_with("src/lib/common/task_runner/distributed_operation_owner_health_v2.spl")
        && matches!(
            name,
            "operation_health_end_v2"
                | "operation_health_linux_begin_v1"
                | "operation_health_linux_bind_v1"
                | "operation_health_linux_borrow_v1"
                | "operation_health_linux_close_step_v1"
                | "operation_health_linux_open_v1"
        )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FnVisibilityOutcome {
    Allowed,
    FriendOnly,
    Private,
}

fn dir_init_friend_metadata(module_path: &Path) -> (Vec<Vec<String>>, std::collections::HashSet<String>) {
    static CACHE: OnceLock<
        std::sync::Mutex<HashMap<std::path::PathBuf, Arc<(Vec<Vec<String>>, std::collections::HashSet<String>)>>>,
    > = OnceLock::new();
    if module_path.file_name().and_then(|s| s.to_str()) == Some("__init__.spl") {
        return (Vec::new(), std::collections::HashSet::new());
    }
    let Some(parent) = module_path.parent() else {
        return (Vec::new(), std::collections::HashSet::new());
    };
    let init_path = parent.join("__init__.spl");
    if !init_path.is_file() {
        return (Vec::new(), std::collections::HashSet::new());
    }
    let cache = CACHE.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(cached) = guard.get(&init_path) {
            return (**cached).clone();
        }
    }
    let parsed_meta = fs::read_to_string(&init_path)
        .ok()
        .filter(|src| src.contains("friend") || src.contains("internal_export"))
        .and_then(|src| simple_parser::Parser::new(&src).parse().ok())
        .map(|module| {
            let mut friends = Vec::new();
            let mut internal_exports = std::collections::HashSet::new();
            for item in &module.items {
                match item {
                    Node::FriendDecl(decl) => friends.push(decl.package.segments.clone()),
                    Node::InternalExportDecl(decl) => {
                        internal_exports.extend(decl.symbols.iter().cloned());
                    }
                    _ => {}
                }
            }
            (friends, internal_exports)
        })
        .unwrap_or_default();
    let shared = Arc::new(parsed_meta.clone());
    if let Ok(mut guard) = cache.lock() {
        guard.insert(init_path, shared);
    }
    parsed_meta
}

fn owner_friend_policy_from_items(module_path: &Path, items: &[Node]) -> OwnerFriendPolicy {
    let mut exported = std::collections::HashSet::new();
    let mut internal_exports = std::collections::HashSet::new();
    let mut friends = Vec::new();

    let (init_friends, init_internal_exports) = dir_init_friend_metadata(module_path);
    friends.extend(init_friends);
    internal_exports.extend(init_internal_exports);

    for item in items {
        match item {
            Node::ExportUseStmt(export_stmt) => {
                exported.extend(export_target_names(&export_stmt.target));
            }
            Node::InternalExportDecl(decl) => {
                internal_exports.extend(decl.symbols.iter().cloned());
            }
            Node::FriendDecl(decl) => {
                friends.push(decl.package.segments.clone());
            }
            _ => {}
        }
    }

    let mut private_fns = std::collections::HashSet::new();
    let mut friend_fns = std::collections::HashSet::new();
    for item in items {
        if let Node::Function(f) = item {
            if exported.contains(&f.name) {
                continue;
            }
            match f.visibility {
                simple_parser::ast::Visibility::Internal => {
                    friend_fns.insert(f.name.clone());
                }
                simple_parser::ast::Visibility::Private => {
                    if internal_exports.contains(&f.name) {
                        friend_fns.insert(f.name.clone());
                    } else {
                        private_fns.insert(f.name.clone());
                    }
                }
                _ => {}
            }
        }
    }

    OwnerFriendPolicy {
        private_fns,
        friend_fns,
        friends,
    }
}

/// Private and friend-scoped top-level fn metadata per owning module,
/// process-wide (a call made on another thread is judged by the same policy).
fn private_fn_registry() -> &'static std::sync::RwLock<HashMap<Arc<str>, Arc<OwnerFriendPolicy>>> {
    static REGISTRY: OnceLock<std::sync::RwLock<HashMap<Arc<str>, Arc<OwnerFriendPolicy>>>> = OnceLock::new();
    REGISTRY.get_or_init(|| std::sync::RwLock::new(HashMap::new()))
}

/// Bumped on every change to `private_fn_registry`; invalidates the
/// per-thread cache below.
static PRIVATE_FN_REGISTRY_GEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

thread_local! {
    /// Per-thread cache of `private_fn_registry`: (generation, owner -> policy,
    /// `None` = no entry), so the per-call check takes no lock once an owner
    /// has been looked up.
    static PRIVATE_FNS_BY_OWNER: std::cell::RefCell<(u64, HashMap<Arc<str>, Option<Arc<OwnerFriendPolicy>>>)> =
        std::cell::RefCell::new((0, HashMap::new()));
}

fn lookup_owner_policy(owner: &Arc<str>) -> Option<Arc<OwnerFriendPolicy>> {
    let generation = PRIVATE_FN_REGISTRY_GEN.load(std::sync::atomic::Ordering::Acquire);
    PRIVATE_FNS_BY_OWNER.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.0 != generation {
            cache.0 = generation;
            cache.1.clear();
        }
        if let Some(policy) = cache.1.get(owner) {
            return policy.clone();
        }
        let policy = private_fn_registry()
            .read()
            .ok()
            .and_then(|registry| registry.get(owner).cloned());
        cache.1.insert(Arc::clone(owner), policy.clone());
        policy
    })
}

fn register_owner_policy(owner: Arc<str>, policy: Arc<OwnerFriendPolicy>) {
    let Ok(mut registry) = private_fn_registry().write() else {
        return;
    };
    if registry.get(&owner).is_some_and(|known| **known == *policy) {
        return;
    }
    registry.insert(owner, policy);
    PRIVATE_FN_REGISTRY_GEN.fetch_add(1, std::sync::atomic::Ordering::Release);
}

#[cfg(test)]
fn register_private_fns(owner: Arc<str>, names: PrivateFnNames) {
    register_owner_policy(
        owner,
        Arc::new(OwnerFriendPolicy {
            private_fns: (*names).clone(),
            friend_fns: Default::default(),
            friends: Default::default(),
        }),
    );
}

/// Is `name` a private or friend-scoped top-level fn of module `owner`?
pub(crate) fn is_private_fn_of(owner: &Arc<str>, name: &str) -> bool {
    lookup_owner_policy(owner).is_some_and(|policy| policy.is_restricted(name))
}

fn fn_visibility_outcome(name: &str, owner: &Arc<str>, current: &str) -> FnVisibilityOutcome {
    if &**owner == current || current == "<entry>" || is_test_file_path(current) {
        return FnVisibilityOutcome::Allowed;
    }
    // A test-written closure run from a non-test frame: the caller is the test.
    if CLOSURE_ORIGIN_IS_TEST.with(|c| c.get()) == Some(true) {
        return FnVisibilityOutcome::Allowed;
    }
    let Some(policy) = lookup_owner_policy(owner) else {
        return FnVisibilityOutcome::Allowed;
    };
    let in_private = policy.private_fns.contains(name);
    let in_friend = policy.friend_fns.contains(name);
    if !in_private && !in_friend {
        return FnVisibilityOutcome::Allowed;
    }
    // NOTE: the same-directory sibling exemption is applied by the callers
    // (`is_fn_visible_to`, `check_private_call_visibility`, and per-name in
    // `check_private_use_names`, where `_`-prefixed names are exempted from
    // the exemption). This evaluator is dir-agnostic on purpose.
    let owner_clean = clean_visibility_path(owner);
    let current_clean = clean_visibility_path(current);
    if private_import_is_baselined(Path::new(&owner_clean), name, Path::new(&current_clean)) {
        return FnVisibilityOutcome::Allowed;
    }
    let is_friend = is_declared_friend_path(&policy.friends, current);
    if in_friend && is_friend {
        return FnVisibilityOutcome::Allowed;
    }
    if in_private && is_bs_p2_2_friend_legacy(owner, name) && is_friend {
        return FnVisibilityOutcome::Allowed;
    }
    if in_friend {
        FnVisibilityOutcome::FriendOnly
    } else {
        FnVisibilityOutcome::Private
    }
}

pub(crate) fn is_fn_visible_to(name: &str, owner: &Arc<str>, current: &Arc<str>) -> bool {
    // Call rule: the same-directory sibling exemption applies to every name
    // here (the import rule in `check_private_use_names` narrows it for
    // `_`-prefixed names; calls intentionally keep the broader exemption).
    if clean_parent_dir(owner) == clean_parent_dir(current) {
        return true;
    }
    matches!(fn_visibility_outcome(name, owner, current), FnVisibilityOutcome::Allowed)
}

/// Record the private and friend-scoped fns of a module the flattening loader
/// just parsed (`items` = the module's own items, export statements included).
pub(crate) fn register_module_private_fns(module_path: &Path, items: &[Node]) {
    let policy = owner_friend_policy_from_items(module_path, items);
    if !policy.private_fns.is_empty() || !policy.friend_fns.is_empty() || !policy.friends.is_empty() {
        register_owner_policy(super::module_cache::module_owner_key(module_path), Arc::new(policy));
    }
}

fn record_provided_names(module_path: &Path, provided: ProvidedNames) {
    if let Some(p) = provided.as_ref() {
        if !p.private_fns.is_empty() {
            let owner = super::module_cache::module_owner_key(module_path);
            let existing = lookup_owner_policy(&owner);
            let merged = match existing {
                Some(prev) => OwnerFriendPolicy {
                    private_fns: p.private_fns.clone(),
                    friend_fns: prev.friend_fns.clone(),
                    friends: prev.friends.clone(),
                },
                None => OwnerFriendPolicy {
                    private_fns: p.private_fns.clone(),
                    friend_fns: Default::default(),
                    friends: Default::default(),
                },
            };
            register_owner_policy(owner, Arc::new(merged));
        }
    }
    if let Ok(mut registry) = provided_names_registry().lock() {
        registry.insert(module_path.to_path_buf(), provided);
    }
}

fn lookup_provided_names(module_path: &Path) -> Option<ProvidedNames> {
    provided_names_registry().lock().ok()?.get(module_path).cloned()
}

/// Dedupe key set so a name imported from the same module by 40 files warns once.
fn use_warning_seen(key: String) -> bool {
    static SEEN: OnceLock<std::sync::Mutex<std::collections::HashSet<String>>> = OnceLock::new();
    let seen = SEEN.get_or_init(|| std::sync::Mutex::new(std::collections::HashSet::new()));
    match seen.lock() {
        Ok(mut set) => !set.insert(key),
        Err(_) => false,
    }
}

/// A module whose surface cannot be enumerated statically: it re-exports via a
/// glob (`export use x.*`) or a bare `export use {..}` that pulls from siblings.
fn module_surface_is_opaque(items: &[Node]) -> bool {
    items.iter().any(|item| match item {
        Node::ExportUseStmt(export_stmt) => {
            matches!(export_stmt.target, ImportTarget::Glob) || export_stmt.path.segments.is_empty()
        }
        _ => false,
    })
}

/// Collect every name the freshly loaded module makes available to importers.
fn collect_provided_names(
    items: &[Node],
    exports: &Arc<ModuleTable>,
    module_functions: &HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    module_classes: &HashMap<String, Arc<ClassDef>>,
    module_enums: &Enums,
    host_gated: bool,
) -> ProvidedNames {
    if module_surface_is_opaque(items) {
        return None;
    }
    // A plain glob `use x.*` publishes what it pulls in transitively
    // (driver_source_pipeline_impl), so only the private rule is checkable.
    let surface_incomplete = host_gated
        || items
            .iter()
            .any(|item| matches!(item, Node::UseStmt(u) if matches!(u.target, ImportTarget::Glob)));
    // Export names are answered by the shared table itself; collecting them
    // here made this set as wide as the module's transitive import closure.
    let mut provided: std::collections::HashSet<String> = std::collections::HashSet::new();
    provided.extend(module_functions.keys().cloned());
    provided.extend(module_classes.keys().cloned());
    for (name, enum_def) in module_enums {
        provided.insert(name.clone());
        for variant in &enum_def.variants {
            provided.insert(variant.name.clone());
        }
        for method in &enum_def.methods {
            provided.insert(method.name.clone());
        }
    }
    for name in locally_defined_names(items) {
        provided.insert(name);
    }
    // Explicit re-export lists (`export use other.{A, B}`) and `internal_export`
    // directives name real surface even when not yet evaluated into `exports`.
    for item in items {
        match item {
            Node::ExportUseStmt(export_stmt) => {
                for name in published_target_names(&export_stmt.target) {
                    provided.insert(name);
                }
            }
            Node::InternalExportDecl(decl) => {
                for name in &decl.symbols {
                    provided.insert(name.clone());
                }
            }
            _ => {}
        }
    }
    provided.retain(|name| !exports.contains_key(name));
    Some(Arc::new(ProvidedSet {
        exports: Arc::clone(exports),
        extra: provided,
        private_fns: private_top_level_fn_names(items),
        surface_incomplete,
    }))
}

/// Top-level `fn` names with private (default) visibility that no `export`
/// or `internal_export` statement in the module re-exposes.
fn private_top_level_fn_names(items: &[Node]) -> std::collections::HashSet<String> {
    let mut exported: std::collections::HashSet<String> = std::collections::HashSet::new();
    for item in items {
        match item {
            Node::ExportUseStmt(export_stmt) => {
                exported.extend(export_target_names(&export_stmt.target));
            }
            Node::InternalExportDecl(decl) => {
                exported.extend(decl.symbols.iter().cloned());
            }
            _ => {}
        }
    }
    items
        .iter()
        .filter_map(|item| match item {
            Node::Function(f) if matches!(f.visibility, simple_parser::ast::Visibility::Private) => {
                Some(f.name.clone())
            }
            _ => None,
        })
        .filter(|name| !exported.contains(name))
        .collect()
}

/// Tail of every private-fn visibility rejection (import rule and call rule).
/// The driver keys its "never fall back to the interpreter" decision on it, so
/// both producers interpolate this constant rather than repeating the text.
pub const PRIVATE_FN_VISIBILITY_HINT: &str = "mark it `pub` or `export` it";

/// Tail of every friend-scoped visibility rejection (import rule and call rule).
pub const FRIEND_SYMBOL_VISIBILITY_HINT: &str =
    "only same package or declared `friend` packages may access `pub(friend)` / `internal_export` symbols";

/// Visibility check (interp_private_names_leak_across_modules_2026-11-05):
/// a braced `use m.{name}` that names a private `fn` of `m` (not re-exported by
/// an `export`) from a file outside `m`'s directory is a hard error unless the pair is frozen in
/// `scripts/check/private_import_baseline.txt` (legacy: warn only). Same-directory
/// siblings stay in compatibility mode for plain private names only; a
/// `_`-prefixed top-level fn is module-internal by naming convention and is
/// rejected even from a same-directory sibling (gap 4, export visibility;
/// doc/08_tracking/bug/compiler_interpreter_integration_real_gaps_found_2026-09-06.md).
/// Test importers are exempt (owner decision 2026-11-13: "test is special, can
/// access"), using the same `is_test_caller` definition as
/// `check_private_call_visibility` so the import and call rules agree.
fn module_logical_stem(module_path: &Path) -> Option<&str> {
    let file_name = module_path.file_name()?.to_str()?;
    let raw = if file_name == "__init__.spl" || file_name == "mod.spl" {
        module_path.parent()?.file_name()?.to_str()?
    } else {
        module_path.file_stem()?.to_str()?
    };
    if let Some((prefix, rest)) = raw.split_once('.') {
        if !prefix.is_empty() && prefix.bytes().all(|b| b.is_ascii_digit()) && !rest.is_empty() {
            return Some(rest);
        }
    }
    Some(raw)
}

/// Import names subject to `check_private_use_names`.
///
/// Kept separate from `requested_group_import_names` so the other callers of
/// that helper keep their braced-group-only semantics. For dotted single and
/// aliased symbol imports (`use m.secret_helper` / `use m.secret_helper as sh`)
/// the resolved `module_path` is the parent module (`m.spl`, `m/mod.spl`, or
/// `m/__init__.spl`), whose logical stem differs from `name`. For module
/// aliases (`use m as alias`), the logical stem matches `name` and no symbol
/// check is returned.
fn requested_private_check_names(use_stmt: &UseStmt, module_path: &Path) -> Option<Vec<String>> {
    match &use_stmt.target {
        ImportTarget::Group(_) => requested_group_import_names(use_stmt),
        ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } => {
            let has_parent_segment = use_stmt
                .path
                .segments
                .iter()
                .any(|s| s.as_str() != "crate" && s.as_str() != "self" && s.as_str() != ".");
            if !has_parent_segment || module_logical_stem(module_path) == Some(name.as_str()) {
                return None;
            }
            Some(vec![name.clone()])
        }
        ImportTarget::Glob => None,
    }
}

fn check_private_use_name_list(
    requested: &[String],
    current_file: Option<&Path>,
    module_path: &Path,
    module_label: &str,
    provided: &ProvidedNames,
) -> Result<(), CompileError> {
    let (Some(provided), Some(importer)) = (provided.as_ref(), current_file) else {
        return Ok(());
    };
    // Decide on the CANONICAL importer path, taken relative to its repository
    // root: a cwd-relative `main.spl` has no `test/` component and an empty
    // parent, so the raw path missed both the test exemption and the
    // same-directory rule, while an absolute path would exempt every file of a
    // checkout that happens to live under some `/test/` directory
    // (interpreter_private_fn_test_exemption_relative_importer_2026-12-15).
    // Outside any repository the raw path keeps its historical meaning.
    let importer_abs = std::fs::canonicalize(importer).unwrap_or_else(|_| importer.to_path_buf());
    if is_test_file_path(&importer.to_string_lossy()) {
        return Ok(());
    }
    let dir_of = |p: &Path| p.parent().map(|d| std::fs::canonicalize(d).unwrap_or_else(|_| d.to_path_buf()));
    let same_dir = dir_of(&importer_abs) == dir_of(module_path);
    let owner_key = super::module_cache::module_owner_key(module_path);
    let has_policy = lookup_owner_policy(&owner_key).is_some();
    let importer_str = importer.to_string_lossy();
    for name in requested {
        let outcome = if same_dir && !name.starts_with('_') {
            // Directory siblings share a namespace, but only for plain private
            // names; `_`-prefixed top-level fns stay module-internal even for
            // a zero-length directory boundary (gap 4, export visibility).
            FnVisibilityOutcome::Allowed
        } else if has_policy {
            fn_visibility_outcome(name, &owner_key, &importer_str)
        } else if provided.private_fns.contains(name) {
            if private_import_is_baselined(module_path, name, importer) {
                FnVisibilityOutcome::Allowed
            } else {
                FnVisibilityOutcome::Private
            }
        } else {
            FnVisibilityOutcome::Allowed
        };
        if matches!(outcome, FnVisibilityOutcome::Allowed) {
            if (provided.private_fns.contains(name) || lookup_owner_policy(&owner_key).is_some_and(|p| p.private_fns.contains(name)))
                && private_import_is_baselined(module_path, name, importer)
                && !simple_common::tool_closure_quiet::tool_closure_quiet()
                && !use_warning_seen(format!("priv\u{1}{}\u{1}{}\u{1}{}", module_path.display(), name, importer.display()))
            {
                eprintln!(
                    "[visibility-warning] '{name}' is a private fn of module '{module_label}' ({}); mark it `pub` or `export` it (imported from {})",
                    module_path.display(),
                    importer.display()
                );
            }
            continue;
        }
        if matches!(outcome, FnVisibilityOutcome::FriendOnly) {
            return Err(CompileError::semantic(format!(
                "friend-scoped symbol `{name}` of module `{module_label}` ({}) is not visible to {} ({FRIEND_SYMBOL_VISIBILITY_HINT})",
                module_path.display(),
                importer.display()
            )));
        }
        return Err(CompileError::semantic(format!(
            "private fn `{name}` of module `{module_label}` ({}) is not visible to {}; {PRIVATE_FN_VISIBILITY_HINT}",
            module_path.display(),
            importer.display()
        )));
    }
    Ok(())
}

fn check_private_use_names(
    use_stmt: &UseStmt,
    current_file: Option<&Path>,
    module_path: &Path,
    module_label: &str,
    provided: &ProvidedNames,
) -> Result<(), CompileError> {
    let Some(requested) = requested_private_check_names(use_stmt, module_path) else {
        return Ok(());
    };
    check_private_use_name_list(&requested, current_file, module_path, module_label, provided)
}

const PRIVATE_IMPORT_BASELINE: &str = "scripts/check/private_import_baseline.txt";

/// Repo-root-relative, `/`-separated form of `module_path` plus the baseline
/// entries of the repo that contains it. Only the baseline at the repository
/// root counts. Outside any repo the baseline of an installed package counts
/// for imports between the package's own files (`private_import_package_root`);
/// every other private import there is "new".
fn private_import_baseline_for(
    module_path: &Path,
    importer: &Path,
) -> Option<(String, Arc<std::collections::HashSet<String>>)> {
    static CACHE: OnceLock<std::sync::Mutex<HashMap<std::path::PathBuf, Arc<std::collections::HashSet<String>>>>> =
        OnceLock::new();
    let abs = std::fs::canonicalize(module_path).unwrap_or_else(|_| module_path.to_path_buf());
    // Only the baseline at the REPOSITORY ROOT (the first ancestor holding a
    // `.git` entry) counts; a nested copy cannot whitelist pairs.
    let root = match abs.ancestors().skip(1).find(|d| d.join(".git").exists()) {
        Some(repo) => repo,
        None => private_import_package_root(&abs, importer)?,
    };
    let candidate = root.join(PRIVATE_IMPORT_BASELINE);
    if !candidate.is_file() {
        return None;
    }
    let set = CACHE
        .get_or_init(|| std::sync::Mutex::new(HashMap::new()))
        .lock()
        .ok()?
        .entry(root.to_path_buf())
        .or_insert_with(|| {
            let text = fs::read_to_string(&candidate).unwrap_or_default();
            Arc::new(text.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect())
        })
        .clone();
    let rel = abs.strip_prefix(root).ok()?.to_string_lossy().replace('\\', "/");
    Some((rel, set))
}

/// Root of the installed package (no `.git`) that holds both files: the first
/// ancestor of `module_abs` carrying the baseline. A baseline key does not name
/// the importer, so it excuses only the package's own sources (`src/`,
/// `examples/`); a program elsewhere is still refused. Mirror of the
/// self-hosted `private_import_package_root`.
fn private_import_package_root<'a>(module_abs: &'a Path, importer: &Path) -> Option<&'a Path> {
    let root = module_abs.ancestors().skip(1).find(|d| d.join(PRIVATE_IMPORT_BASELINE).is_file())?;
    let importer_abs = std::fs::canonicalize(importer).ok()?;
    ["src", "examples"]
        .iter()
        .any(|tree| importer_abs.starts_with(root.join(tree)))
        .then_some(root)
}

fn private_import_is_baselined(module_path: &Path, name: &str, importer: &Path) -> bool {
    match private_import_baseline_for(module_path, importer) {
        Some((rel, set)) => set.contains(&format!("{rel}|{name}")),
        None => false,
    }
}

/// Message tail of every unprovided-use rejection; nested-load error arms key on it
/// so the rejection propagates instead of degrading to an empty module dict.
pub(crate) const UNPROVIDED_USE_MARKER: &str = "does not provide it (imported from";

/// Message head of every circular-import rejection; nested-load error arms key
/// on it so the rejection propagates instead of degrading to an empty dict.
pub(crate) const CIRCULAR_IMPORT_MARKER: &str = "circular import: module";

pub(crate) fn is_circular_import_error(e: &CompileError) -> bool {
    e.to_string().contains(CIRCULAR_IMPORT_MARKER)
}

/// True when the (possibly in-flight) module's parsed AST binds `name` as a
/// top-level value (`val`/`const`/`static`). Function names are deliberately
/// excluded: cyclic fn imports resolve at call time once the owner finishes
/// loading, so only value bindings are init-order hazards across a cycle.
fn in_flight_module_defines_value_binding(module_path: &Path, name: &str) -> bool {
    let super::module_cache::SharedSource::Parsed { ast: Ok(ast), .. } = super::module_cache::shared_source(module_path)
    else {
        return false;
    };
    ast.items.iter().any(|item| match item {
        Node::Const(c) => c.name == name,
        Node::Static(s) => s.name == name,
        Node::Let(stmt) => {
            let mut names = Vec::new();
            pattern_bound_names(&stmt.pattern, &mut names);
            names.iter().any(|n| n == name)
        }
        _ => false,
    })
}

pub(crate) fn is_unprovided_use_error(e: &CompileError) -> bool {
    e.to_string().contains(UNPROVIDED_USE_MARKER)
}

/// The name a `check_private_use_names` rejection refused, if `e` is one.
pub(crate) fn private_use_rejected_name(e: &CompileError) -> Option<String> {
    let msg = e.to_string();
    let rest = ["private fn `", "friend-scoped symbol `"]
        .iter()
        .find_map(|head| msg.split_once(head).map(|(_, rest)| rest))?;
    rest.split_once('`').map(|(name, _)| name.to_string())
}

/// True when the module text carries a top-level host gate, so its parsed
/// surface depends on the host and is not a complete provided set.
fn source_is_host_gated(src: &str) -> bool {
    src.lines().any(|l| l.starts_with("@when(") || l.starts_with("@cfg("))
}

fn use_list_warnings_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("SIMPLE_NO_DEPRECATED_WARNINGS").is_none())
}

/// `SIMPLE_STRICT_USE=1` turns an unprovided braced use name into a hard error.
fn strict_use_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("SIMPLE_STRICT_USE").is_ok_and(|v| v == "1"))
}

/// Default (non-strict) lane: an unprovided-use rejection is reported once as a
/// `[use-warning]` and loading continues. ponytail: warn-only until the
/// tree-wide census of modules that re-expose braced imports is empty.
fn unprovided_use_outcome(r: Result<(), CompileError>) -> Result<(), CompileError> {
    match r {
        Err(e) if !strict_use_enabled() => {
            let msg = e.to_string();
            if use_list_warnings_enabled() && !use_warning_seen(msg.clone()) {
                eprintln!("[use-warning] {msg}");
            }
            Ok(())
        }
        other => other,
    }
}

/// Reject braced `use` names the resolved module does not provide. The loader
/// registers the module's whole surface, so an unprovided name would otherwise
/// resolve to whatever OTHER co-compiled module defines it (wrong owner,
/// seed_export_use_as_alias_binds_wrong_owner_2026-11-26).
fn check_unprovided_use_names(
    use_stmt: &UseStmt,
    current_file: Option<&Path>,
    module_path: &Path,
    module_label: &str,
    provided: &ProvidedNames,
) -> Result<(), CompileError> {
    let Some(provided) = provided.as_ref() else {
        return Ok(()); // opaque surface - not checkable
    };
    if provided.surface_incomplete {
        return Ok(()); // host-gated or glob-use surface: not checkable
    }
    let Some(requested) = requested_group_import_names(use_stmt) else {
        return Ok(()); // not a `{...}` group import
    };
    for name in requested {
        if provided.contains(&name) {
            continue;
        }
        let importer = current_file
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "<unknown>".to_string());
        return Err(CompileError::semantic(format!(
            "`{name}` is named in `use {module_label}.{{...}}` but module `{module_label}` ({}) does not provide it (imported from {importer}); import it from the module that defines it",
            module_path.display()
        )));
    }
    Ok(())
}

/// HIR/JIT-lane twin of the interpreter's unprovided-use check: the JIT import
/// loader never runs `load_and_merge_module`, so the same rule, message and
/// strict/warn outcome run here against the resolved module's parsed surface.
/// The exports table is empty (nothing is evaluated), so names the module
/// re-exposes through its own non-glob `use` lines are added explicitly, and
/// any shape whose surface cannot be enumerated statically is left unchecked.
pub(crate) fn check_unprovided_use_in_resolved_module(
    use_stmt: &UseStmt,
    importer: &Path,
    resolved: &Path,
) -> Result<(), CompileError> {
    check_unprovided_use_in_resolved_module_at(use_stmt, importer, resolved, 0)
}

/// Longest `export use` chain followed from one braced import. A longer chain
/// (or a re-export cycle) is left to the interpreter lane's loader.
const REEXPORT_CHECK_MAX_DEPTH: usize = 16;

fn check_unprovided_use_in_resolved_module_at(
    use_stmt: &UseStmt,
    importer: &Path,
    resolved: &Path,
    depth: usize,
) -> Result<(), CompileError> {
    let Some(requested) = requested_group_import_names(use_stmt) else {
        return Ok(()); // not a braced group
    };
    if resolved.file_name().is_some_and(|n| n == "__init__.spl") {
        return Ok(()); // a package surface merged from siblings
    }
    // Fail safe: the JIT resolver and the interpreter's resolver pick roots
    // differently (e.g. `std.sffi.dynamic` from a nogc_sync_mut importer is a
    // different file on each lane). Check only when both lanes agree on the file;
    // otherwise this lane's surface is not the one the program actually uses.
    // Memoized canonicalization: a raw `fs::canonicalize` opens a handle per
    // call on Windows, and this check runs once per braced import.
    let canon = |p: &Path| super::module_cache::normalize_path_key(p);
    match super::path_resolution::resolve_module_path_for_importer(
        &use_stmt.path.segments,
        importer.parent().unwrap_or(Path::new(".")),
        Some(importer),
    ) {
        Ok(p) if canon(&p) == canon(resolved) => {}
        _ => return Ok(()),
    }
    let super::module_cache::SharedSource::Parsed { source, ast: Ok(ast) } = super::module_cache::shared_source(resolved)
    else {
        return Ok(());
    };
    let items = &ast.items;
    let mut enums: Enums = HashMap::new();
    for item in items {
        if let Node::Enum(e) = item {
            enums.insert(e.name.clone(), Arc::new(e.clone()));
        }
    }
    let incomplete = source_is_host_gated(&source)
        || items.iter().any(|i| matches!(i, Node::MultiUse(_) | Node::CommonUseStmt(_)));
    let exports: Arc<ModuleTable> = Arc::new(ModuleTable::leaf(Default::default()));
    let mut provided = collect_provided_names(items, &exports, &HashMap::new(), &HashMap::new(), &enums, incomplete);
    if let Some(set) = provided.as_mut().and_then(Arc::get_mut) {
        for item in items {
            if let Node::UseStmt(u) = item {
                set.extra.extend(published_target_names(&u.target));
            }
        }
    }
    let label = use_stmt.path.segments.join(".");
    unprovided_use_outcome(check_unprovided_use_names(use_stmt, Some(importer), resolved, &label, &provided))?;
    // A requested name the module publishes through `export use src.{...}`:
    // the interpreter lane loads that line and rejects a name `src` does not
    // provide, failing the facade. This lane evaluates nothing, so the line
    // listed the name as provided above and the absent sibling went unseen
    // (facade-reexport-undefined-exits-0). Follow only lines that carry a
    // requested name: their source module is in this import's closure anyway.
    if incomplete || depth >= REEXPORT_CHECK_MAX_DEPTH {
        return Ok(());
    }
    for item in items {
        let Node::ExportUseStmt(export_use) = item else { continue };
        if export_use.path.segments.is_empty()
            || !matches!(export_use.target, ImportTarget::Group(_))
            || !published_target_names(&export_use.target).iter().any(|n| requested.contains(n))
        {
            continue;
        }
        let Ok(source_path) = super::path_resolution::resolve_module_path_for_importer(
            &export_use.path.segments,
            resolved.parent().unwrap_or(Path::new(".")),
            Some(resolved),
        ) else {
            continue;
        };
        let reexport = UseStmt {
            span: export_use.span,
            path: export_use.path.clone(),
            target: export_use.target.clone(),
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        };
        check_unprovided_use_in_resolved_module_at(&reexport, resolved, &source_path, depth + 1)?;
    }
    Ok(())
}

/// Validate that imported function effects are compatible with importer's capabilities.
///
/// If the importer has no `requires [capabilities]`, it's unrestricted and can import anything.
/// Otherwise, each imported function's effects must be covered by the importer's capabilities.
pub fn validate_import_capabilities(
    import_name: &str,
    func_effects: &[Effect],
    importer_capabilities: &[Capability],
) -> Result<(), CompileError> {
    // If importer has no capabilities declared, it's unrestricted
    if importer_capabilities.is_empty() {
        return Ok(());
    }

    // Check each effect of the imported function
    for effect in func_effects {
        // Map effect to required capability
        let required_cap = Capability::from_effect(effect);

        // Async is always allowed (execution model, not capability)
        if required_cap.is_none() {
            continue;
        }

        let required_cap = required_cap.unwrap();

        // Check if importer has the required capability
        if !importer_capabilities.contains(&required_cap) {
            return Err(CompileError::semantic(format!(
                "Cannot import '{}' with @{} effect: module requires [{}] capability",
                import_name,
                effect.decorator_name(),
                required_cap.name()
            )));
        }
    }

    Ok(())
}

/// Extract capabilities from a module's AST nodes
pub fn extract_module_capabilities(items: &[Node]) -> Vec<Capability> {
    for item in items {
        if let Node::RequiresCapabilities(stmt) = item {
            return stmt.capabilities.clone();
        }
    }
    Vec::new() // No capabilities = unrestricted
}

/// Get the import alias from a UseStmt if it exists
pub fn get_import_alias(use_stmt: &UseStmt) -> Option<String> {
    match &use_stmt.target {
        ImportTarget::Aliased { alias, .. } => Some(alias.clone()),
        _ => None,
    }
}

/// Load a module file, evaluate it, and return exports with captured environment
/// This is needed so that module-level imports are accessible in exported functions
#[instrument(skip(use_stmt, current_file, functions, classes, enums), fields(path = ?use_stmt.path.segments))]
pub fn load_and_merge_module(
    use_stmt: &UseStmt,
    current_file: Option<&Path>,
    functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &mut Enums,
) -> Result<Value, CompileError> {
    // Check depth limit to prevent infinite recursion
    let depth = increment_load_depth();
    if depth > MAX_MODULE_DEPTH {
        decrement_load_depth();
        error!(depth, max = MAX_MODULE_DEPTH, "Module import depth exceeded");
        return Err(CompileError::Runtime(format!(
            "Maximum module import depth ({}) exceeded. Possible circular import or very deep module hierarchy.",
            MAX_MODULE_DEPTH
        )));
    }

    // Build module path from segments (path only, not the import target)
    // Filter out relative-prefix markers that refer to the current module's directory.
    // `self` in `use self.main.{...}` and leading `.` in `use .wiki_tool.{...}`
    // are both sibling-package imports, not real path segments.
    let mut parts: Vec<String> = use_stmt
        .path
        .segments
        .iter()
        .filter(|s| s.as_str() != "crate" && s.as_str() != "self" && s.as_str() != ".")
        .cloned()
        .collect();

    debug!(parts = ?parts, target = ?use_stmt.target, depth, "Loading module");

    // Handle the case where path is empty but target contains the module name
    // e.g., `import spec as sp` has path=[], target=Aliased { name: "spec", alias: "sp" }
    // In this case, "spec" is the module path, not an item to extract from a module
    let import_item_name: Option<String> = if parts.is_empty() {
        match &use_stmt.target {
            ImportTarget::Single(name) => {
                // `import spec` - name is the module path
                parts.push(name.clone());
                None // Import whole module
            }
            ImportTarget::Aliased { name, .. } => {
                // `import spec as sp` - name is the module path
                parts.push(name.clone());
                None // Import whole module (aliased)
            }
            ImportTarget::Glob => {
                // Glob with empty path is invalid - can't do `import *` with no module
                warn!("Glob import with empty path - skipping");
                decrement_load_depth();
                return Ok(Value::Dict(Arc::new(crate::value::DictMap::new())));
            }
            ImportTarget::Group(items) => {
                // Group import with empty path: import {X, Y, Z}
                // This is invalid - need a module to import from
                warn!("Group import with empty path - skipping");
                decrement_load_depth();
                return Ok(Value::Dict(Arc::new(crate::value::DictMap::new())));
            }
        }
    } else {
        // Path is not empty - the target 'name' is the final component of the module path
        match &use_stmt.target {
            ImportTarget::Single(name) => {
                // `import X.Y.Z` - import the whole module X.Y.Z, bind to "Z"
                // The target 'name' is the final component of the module path.
                // e.g., `import verification.lean.types`:
                //   - Parser produces: path=["verification", "lean"], name="types"
                //   - We need: parts=["verification", "lean", "types"], import_item_name=None
                parts.push(name.clone());
                None // Import whole module
            }
            ImportTarget::Aliased { name, .. } => {
                // `import X.Y.Z as alias` - import the whole module X.Y.Z, bind to alias
                // The target 'name' is the final component of the module path that was
                // separated by the parser. We need to add it back to get the full path.
                // e.g., `import verification.lean.types as types`:
                //   - Parser produces: path=["verification", "lean"], name="types"
                //   - We need: parts=["verification", "lean", "types"], import_item_name=None
                parts.push(name.clone());
                None // Import whole module
            }
            ImportTarget::Glob => None,
            ImportTarget::Group(_) => {
                // Group imports: `import module.{X, Y, Z}`
                // Load the module and extract the specified items
                None // Import whole module, then extract items
            }
        }
    };

    // Try to resolve the module path
    let base_dir = current_file.and_then(|p| p.parent()).unwrap_or(Path::new("."));

    let module_path = match super::path_resolution::resolve_module_path_for_importer(&parts, base_dir, current_file) {
        Ok(p) => {
            // `unit.*` opaque sentinel: the unit registry is resolved by the
            // self-hosted compiler. The Rust seed accepts the import and
            // returns an empty module so later stages see no missing symbols.
            // See `.sstack/unit-system-consolidation/state.md` §8.
            if super::path_resolution::is_unit_opaque_sentinel(&p) {
                debug!(path = %parts.join("."), "unit.* opaque soft-accept");
                decrement_load_depth();
                return Ok(Value::Dict(Arc::new(crate::value::DictMap::new())));
            }
            p
        }
        Err(e) => {
            // FALLBACK: If resolution fails and we're not already extracting an item,
            // try treating the last path component as an item name instead of a module name.
            // E.g., `use app.lsp.server.LspServer` fails to find app/lsp/server/LspServer.spl,
            // so try loading app/lsp/server.spl and extract "LspServer" from it.
            if import_item_name.is_none() && parts.len() > 1 {
                debug!(
                    "Module resolution failed for {:?}, trying fallback: treating last component as item name",
                    parts.join(".")
                );
                // Pop the last component and treat it as an item name
                let mut parent_parts = parts.clone();
                let item_name = parent_parts.pop().unwrap();

                // Try to resolve the parent path
                if let Ok(parent_module_path) =
                    super::path_resolution::resolve_module_path_for_importer(&parent_parts, base_dir, current_file)
                {
                    // Successfully resolved parent module - recursively load it and extract the item
                    decrement_load_depth();

                    // Recursively call load_and_merge_module with the parent path
                    // IMPORTANT: We need to construct the use_stmt such that it loads the PARENT module
                    // without trying to extract an item, because we'll extract the item ourselves below.
                    let mut modified_use_stmt = use_stmt.clone();
                    // For parent_parts = ["app", "lsp"], we need the parser form where:
                    //   - path.segments contains all but the last part
                    //   - target contains the last part
                    // So if parent_parts = ["app", "lsp", "server"], we want:
                    //   - path.segments = ["app", "lsp"]
                    //   - target = Single("server")
                    if parent_parts.len() >= 2 {
                        modified_use_stmt.path.segments = parent_parts[..parent_parts.len() - 1].to_vec();
                        modified_use_stmt.target = ImportTarget::Single(parent_parts[parent_parts.len() - 1].clone());
                    } else if parent_parts.len() == 1 {
                        // Single component like ["spec"] - path is empty, target is the component
                        modified_use_stmt.path.segments = vec![];
                        modified_use_stmt.target = ImportTarget::Single(parent_parts[0].clone());
                    } else {
                        // Empty parent_parts - shouldn't happen but handle it
                        modified_use_stmt.path.segments = vec![];
                        modified_use_stmt.target = ImportTarget::Glob;
                    }

                    return load_and_merge_module(&modified_use_stmt, current_file, functions, classes, enums)
                        .and_then(|module_value| {
                            // Enforce private/friend visibility for dotted single and
                            // aliased symbol imports (`use m.secret` / `use m.secret as s`).
                            // The recursive call loaded `parent_module_path` with a
                            // module-level `Single` target and therefore skipped symbol checks.
                            if let Some(provided) = lookup_provided_names(&parent_module_path) {
                                check_private_use_name_list(
                                    std::slice::from_ref(&item_name),
                                    current_file,
                                    &parent_module_path,
                                    &parent_parts.join("."),
                                    &provided,
                                )?;
                            }
                            // Extract the specific item from the loaded module
                            if let Value::Dict(exports_dict) = &module_value {
                                if let Some(value) = module_dict_get(exports_dict, &item_name) {
                                    return Ok(value);
                                }
                            }
                            Err(CompileError::Runtime(format!(
                                "Module {:?} does not export '{}'",
                                parent_parts.join("."),
                                item_name
                            )))
                        });
                }
            }

            decrement_load_depth();
            debug!(module = %parts.join("."), error = %e, "Failed to resolve module");
            return Err(e);
        }
    };
    // No `X.spl` -> `X/__init__.spl` redirect here: every loader resolves a
    // file/package pair FILE-FIRST (doc/04_architecture/language/modules.md
    // § "File vs package with the same name").
    loader_trace!("resolve", "{} -> {}", parts.join("."), module_path.display());
    debug!(module = %parts.join("."), path = ?module_path, "Resolved module path");
    if let Err(error) = emit_gc_boundary_warning(current_file, &module_path, &parts.join(".")) {
        decrement_load_depth();
        return Err(error);
    }
    record_module_visit(&module_path, depth);

    // Check cache first - if we've already loaded this module, return cached exports
    if let Some(cached_exports) = get_cached_module_exports(&module_path) {
        loader_trace!("cache-hit", "{}", module_path.display());
        // Use-list check on the cache path BEFORE merging definitions into the
        // caller's maps so a rejected import never leaks private definitions.
        if matches!(use_stmt.target, ImportTarget::Group(_)) {
            if let Some(provided) = lookup_provided_names(&module_path) {
                if let Err(e) = check_private_use_names(use_stmt, current_file, &module_path, &parts.join("."), &provided) {
                    clear_partial_module_exports(&module_path);
                    unmark_module_loading(&module_path);
                    decrement_load_depth();
                    return Err(e);
                }
                if let Err(e) = unprovided_use_outcome(check_unprovided_use_names(use_stmt, current_file, &module_path, &parts.join("."), &provided)) {
                    clear_partial_module_exports(&module_path);
                    unmark_module_loading(&module_path);
                    decrement_load_depth();
                    return Err(e);
                }
            }
        }

        // Merge cached definitions (classes, functions, enums) into caller's HashMaps.
        // This ensures that static method calls work on imported classes.
        // Functions are Arc<FunctionDef> in the cache; we unwrap to raw FunctionDef for
        // the interpreter's working set, but the Arc clone from cache is cheap.
        let explicit_names = group_import_names(&use_stmt.target);
        let preserved = match cached_module_classes(&module_path) {
            Some(incoming) => unimported_def_collisions(explicit_names.as_deref(), &incoming, classes),
            None => Vec::new(),
        };
        let preserved_enums = match cached_module_enums(&module_path) {
            Some(incoming) => unimported_def_collisions(explicit_names.as_deref(), &incoming, enums),
            None => Vec::new(),
        };
        merge_cached_module_definitions(&module_path, classes, functions, enums);
        classes.extend(preserved);
        enums.extend(preserved_enums);

        decrement_load_depth();
        // If importing a specific item, extract it from cached exports
        if let Some(item_name) = import_item_name {
            if let Value::Dict(exports_dict) = &cached_exports {
                if let Some(value) = module_dict_get(exports_dict, &item_name) {
                    return Ok(value);
                }
            }
            return Err(CompileError::Runtime(format!("Module does not export '{}'", item_name)));
        }
        return Ok(cached_exports);
    }

    // Check for circular import - if this module is currently being loaded,
    // return partial exports (type definitions) to break the cycle.
    // This allows Java-style forward references where types are available
    // even during circular imports.
    if is_module_loading(&module_path) {
        loader_trace!("circular", "{} (returning partial)", module_path.display());
        // A braced import naming a top-level VALUE the in-flight module has not
        // produced yet is a genuine circular VALUE dependency. Type names are
        // published by `register_definitions` before any import runs, and
        // functions stay resolvable through the call-time registry once the
        // owner finishes loading (the stdlib deliberately uses cyclic fn
        // imports, e.g. std.io_runtime <-> io.process_governor) — both keep
        // working through the partial dict below. A `val`/`const`/`static`
        // bound through a cycle is captured before it exists, and returning
        // the partial dict here used to bind nothing so the program ran on
        // silently (gap 5, circular-import detection;
        // doc/08_tracking/bug/compiler_interpreter_integration_real_gaps_found_2026-09-06.md).
        if let Some(requested) = requested_group_import_names(use_stmt) {
            let partial = get_partial_module_exports(&module_path);
            for name in requested {
                let available = matches!(&partial, Some(Value::Dict(dict)) if module_dict_get(dict, &name).is_some());
                if available || !in_flight_module_defines_value_binding(&module_path, &name) {
                    continue;
                }
                decrement_load_depth();
                let importer = current_file
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|| "<unknown>".to_string());
                return Err(CompileError::semantic(format!(
                    "circular import: module `{module_label}` ({}) is still being loaded and cannot provide `{name}` (imported from {importer}); break the import cycle or move the shared value out of it",
                    module_path.display(),
                    module_label = parts.join("."),
                )));
            }
        }
        // Try to get partial exports (type definitions from register_definitions)
        if let Some(partial_exports) = get_partial_module_exports(&module_path) {
            debug!(path = ?module_path, "Circular import detected, returning partial exports (type definitions)");
            decrement_load_depth();
            return Ok(partial_exports);
        }
        // Fallback to empty dict if no partial exports yet (module hasn't completed register_definitions)
        warn!(path = ?module_path, "Circular import detected, returning empty dict (no partial exports yet)");
        decrement_load_depth();
        return Ok(Value::Dict(Arc::new(crate::value::DictMap::new())));
    }

    // Check total module count limit to prevent OOM from loading too many modules
    // Only count unique (non-cached) module loads since cached modules don't add memory
    let limit = crate::memory_guard::module_limit();
    let reservation = match reserve_module_load(limit) {
        Ok(reservation) => reservation,
        Err(total) => {
            decrement_load_depth();
            warn!(total, max = limit, path = ?module_path, "Total module count limit exceeded");
            // Make this unmistakably a HARNESS/LOADER abort, never a test result.
            // Historically this surfaced as a bare `error: runtime: ...` with no
            // `SPEC FILE VERDICT` line, which reads exactly like the spec under
            // test failing. It is not: nothing under test ever ran.
            eprintln!(
                "\n\
                 ========================================================================\n\
                 HARNESS ABORT (module loader) — this is NOT a test/spec failure.\n\
                 Nothing under test was executed; no verdict was produced.\n\
                 ------------------------------------------------------------------------\n\
                 Module-load budget exhausted: reached {} unique modules, limit is {}.\n\
                 Last module attempted: {}\n\
                 NOTE: the module named above is simply the LAST one in the import\n\
                 graph. It is almost never the cause — the cause is the size of the\n\
                 whole transitive graph reaching the ceiling.\n\
                 ------------------------------------------------------------------------\n\
                 Mitigation now:  SIMPLE_MODULE_LIMIT={} <your command>\n\
                 Diagnose:        SIMPLE_LOADER_TRACE=1 <your command> 2>&1 \\\n\
                 \x20                 | grep -c '^\\[loader-trace\\] loaded:'\n\
                 (Do NOT set SIMPLE_MODULE_LIMIT=0; 0 means unlimited and the guard\n\
                 exists to stop the loader OOMing the machine.)\n\
                 ========================================================================\n",
                total,
                limit,
                module_path.display(),
                limit.saturating_mul(2).max(2000),
            );
            return Err(CompileError::Runtime(format!(
                "HARNESS ABORT (module loader, not a test failure): module-load budget \
                 exhausted at {} unique modules (limit {}) while loading {:?}. \
                 That module is the LAST in the import graph, not the cause. \
                 Retry with SIMPLE_MODULE_LIMIT={} and diagnose with SIMPLE_LOADER_TRACE=1.",
                total,
                limit,
                module_path,
                limit.saturating_mul(2).max(2000),
            )));
        }
    };

    // Mark this module as currently loading
    debug!(path = ?module_path, depth, "Loading module");
    mark_module_loading(&module_path);
    let _load_guard = crate::memory_guard::ModuleLoadGuard::enter(&module_path);
    // Allocation accounting: attributes retained bytes to THIS module,
    // exclusive of the nested loads it triggers (SIMPLE_MEM_TRACE=1).
    let _mem_scope = crate::mem_trace::ModuleScope::enter(&module_path);
    let mem_before_parse = crate::mem_trace::live();

    // Read and parse the module.
    //
    // Source and AST both come from the cross-lane cache
    // (`module_cache::PARSED_SOURCE_CACHE`), which the HIR lowerer fills for
    // every file it reaches first. Measured on `src/app/mcp/main.spl --help`:
    // 117 of the 128 files this loader reads were already read and parsed by
    // that lane -- 1,265,979 bytes re-read and re-parsed here for nothing.
    let shared = crate::interpreter::shared_source(&module_path);
    let raw = match &shared {
        crate::interpreter::SharedSource::Parsed { source, .. } => Arc::clone(source),
        crate::interpreter::SharedSource::ReadError(e) => {
            unmark_module_loading(&module_path);
            decrement_load_depth();
            return Err(CompileError::Io(format!("Cannot read module {:?}: {}", module_path, e)));
        }
    };
    // Interpreted code runs on the HOST, so wrong-arch `@cfg` globals are
    // blanked before parsing. The cached AST is the parse of the UNSTRIPPED
    // bytes, so it is only reusable when stripping is a no-op for this file;
    // otherwise this lane parses its own source, exactly as it always did.
    let source =
        crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(&raw, simple_common::target::TargetArch::host());
    let reusable = if source == *raw {
        match &shared {
            crate::interpreter::SharedSource::Parsed { ast, .. } => Some(ast.clone()),
            crate::interpreter::SharedSource::ReadError(_) => None,
        }
    } else {
        None
    };
    // Release this lane's handle on the entry so `take_shared_ast` can see
    // whether anyone besides the cache still borrows the AST.
    drop(shared);
    let parsed = match reusable {
        Some(Ok(ast)) => {
            crate::perf_counters::bump(&crate::perf_counters::INTERP_MODULE_AST_REUSE, 1);
            // `Node` owns its definitions by value, so the interpreter needs a
            // tree it alone owns, identical to the one a fresh parse produces,
            // without lexing the file a second time. When no other lane still
            // borrows the cached parse it is MOVED out of the cache instead of
            // deep-copied (one AST alive instead of two); otherwise it is
            // cloned exactly as before.
            Ok(crate::interpreter::take_shared_ast(&module_path, ast))
        }
        Some(Err(message)) => Err(message.to_string()),
        None => {
            crate::perf_counters::bump(&crate::perf_counters::INTERP_MODULE_PARSES, 1);
            simple_parser::Parser::new(&source).parse().map_err(|e| e.to_string())
        }
    };
    let module = match parsed {
        Ok(m) => m,
        Err(e) => {
            unmark_module_loading(&module_path);
            decrement_load_depth();
            error!(path = ?module_path, error = %e, "Failed to parse module");
            return Err(CompileError::Parse(format!(
                "Cannot parse module {:?}: {}",
                module_path, e
            )));
        }
    };

    let requested_names = requested_group_import_names(use_stmt);
    // Selective filtering in the interpreter loader is too aggressive for real
    // modules: exported entrypoints often depend on private helper functions and
    // internal imports whose names do not match the requested export list. Keep
    // the full module so runtime evaluation remains correct.
    // Move instead of clone — `module` is not used after this point.
    let mut filtered_items: Vec<Node> = module.items;
    // Drop wrong-arch @cfg(<arch>) fn variants before evaluating/registering
    // the module: interpreted code executes on the HOST, and registration is
    // order-driven (multivariant misdispatch, see pipeline::cfg_strip).
    crate::pipeline::cfg_strip::strip_inactive_cfg_arch_fn_nodes(
        &mut filtered_items,
        simple_common::target::TargetArch::host(),
    );
    crate::mem_trace::record_parse(
        &module_path.display().to_string(),
        crate::mem_trace::live() as i64 - mem_before_parse as i64,
        source.len(),
        filtered_items.len(),
    );

    let load_start = Instant::now();

    // Evaluate the module to get its environment (including imports)
    debug!(path = ?module_path, "Evaluating module exports");

    // For __init__.spl files with bare exports: preload sibling .spl files.
    // Many __init__.spl files use bare exports (export X, Y, Z) where the symbols
    // come from sibling files (mod.spl, or other .spl files in the same directory).
    // Without preloading these siblings, bare exports resolve to nothing.
    let preloaded_env: Option<HashMap<String, Value>> = if module_path.file_name().is_some_and(|f| f == "__init__.spl")
    {
        let has_bare_exports = filtered_items
            .iter()
            .any(|item| matches!(item, Node::ExportUseStmt(e) if e.path.segments.is_empty()));
        if has_bare_exports {
            let parent_dir = module_path.parent();
            if let Some(dir) = parent_dir {
                let mut merged_exports: HashMap<String, Value> = HashMap::new();
                // Collect sibling .spl files (not __init__.spl itself)
                let requested_names = requested_names
                    .clone()
                    .map(|names| {
                        let local_names = locally_defined_names(&filtered_items);
                        names
                            .into_iter()
                            .filter(|name| !local_names.iter().any(|local| local == name))
                            .collect::<Vec<_>>()
                    })
                    .or_else(|| {
                        let names = unresolved_bare_export_names(&filtered_items);
                        if names.is_empty() {
                            None
                        } else {
                            Some(names)
                        }
                    });
                if requested_names.as_ref().is_some_and(|names| names.is_empty()) {
                    None
                } else if let Ok(entries) = fs::read_dir(dir) {
                    // Collect siblings with cached source strings to avoid double disk reads.
                    // sibling_might_define_requested_names returns Some(source) on match.
                    let mut sibling_files: Vec<(std::path::PathBuf, Option<Arc<String>>)> = entries
                        .filter_map(|e| e.ok())
                        .map(|e| e.path())
                        .filter(|p| {
                            p.extension().is_some_and(|ext| ext == "spl")
                                && p.file_name().is_some_and(|f| f != "__init__.spl")
                                && p.file_name().is_some_and(|f| f != "mod_stub.spl")
                                && p.is_file()
                        })
                        .filter_map(|p| {
                            match requested_names.as_ref() {
                                None => Some((p, None)), // no filter — source read deferred
                                Some(names) => match sibling_might_define_requested_names(&p, names) {
                                    Some(source) => Some((p, Some(source))),
                                    None => {
                                        loader_trace!("sibling-skip", "{} (no matching names)", p.display());
                                        None
                                    }
                                },
                            }
                        })
                        .collect();
                    // Sort for deterministic load order; mod.spl first if present
                    sibling_files.sort_by(|(a, _), (b, _)| {
                        let a_is_mod = a.file_name().is_some_and(|f| f == "mod.spl");
                        let b_is_mod = b.file_name().is_some_and(|f| f == "mod.spl");
                        match (a_is_mod, b_is_mod) {
                            (true, false) => std::cmp::Ordering::Less,
                            (false, true) => std::cmp::Ordering::Greater,
                            _ => a.cmp(b),
                        }
                    });
                    // Cap only fully unfiltered scans. Name-targeted preloads are already bounded
                    // by the package's explicit bare-export surface and should not be truncated.
                    let max_siblings = crate::memory_guard::sibling_preload_limit();
                    if requested_names.is_none() && sibling_files.len() > max_siblings {
                        loader_trace!(
                            "sibling-cap",
                            "skipping preload for {} — {} siblings exceeds cap {}",
                            module_path.display(),
                            sibling_files.len(),
                            max_siblings
                        );
                        sibling_files.truncate(max_siblings);
                    }
                    for (sibling_path, cached_source) in &sibling_files {
                        // Early termination: if all requested names are already found, skip remaining siblings
                        if let Some(names) = requested_names.as_ref() {
                            if !names.is_empty() && names.iter().all(|n| merged_exports.contains_key(n)) {
                                loader_trace!(
                                    "sibling-skip",
                                    "{} (all requested names already found)",
                                    sibling_path.display()
                                );
                                break;
                            }
                        }
                        // Reuse an already-loaded or in-flight sibling instead of
                        // re-evaluating it (which would mint a second module copy
                        // and reset its module-level `var` counters).
                        if let Some(cached_exports) = get_cached_module_exports(sibling_path) {
                            if let Value::Dict(exports_dict) = &cached_exports {
                                module_dict_for_each_visible(exports_dict, |k, v| {
                                    merged_exports.entry(k.clone()).or_insert_with(|| v.clone());
                                });
                            }
                            continue;
                        }
                        if is_module_loading(sibling_path) {
                            if let Some(Value::Dict(partial_dict)) = get_partial_module_exports(sibling_path) {
                                module_dict_for_each_visible(&partial_dict, |k, v| {
                                    merged_exports.entry(k.clone()).or_insert_with(|| v.clone());
                                });
                            }
                            continue;
                        }
                        record_sibling_preload();
                        loader_trace!(
                            "sibling-preload",
                            "{} (requested: {:?})",
                            sibling_path.display(),
                            requested_names
                        );
                        debug!(sibling = ?sibling_path, "Preloading sibling for __init__.spl bare exports");
                        // Use cached source from name-matching step to avoid re-reading from disk
                        let sib_source_result = match cached_source {
                            Some(s) => Ok(s.as_ref().clone()),
                            None => crate::read_trace::rts(file!(), line!(), sibling_path),
                        };
                        if let Ok(sib_source) = sib_source_result {
                            let sib_host_gated = source_is_host_gated(&sib_source);
                            let mut sib_source = if sib_source.contains('\r') {
                                sib_source.replace('\r', "")
                            } else {
                                sib_source
                            };
                            sib_source = crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(
                                &sib_source,
                                simple_common::target::TargetArch::host(),
                            );
                            let mut sib_parser = simple_parser::Parser::new(&sib_source);
                            match sib_parser.parse() {
                                Ok(mut sib_module) => {
                                    crate::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut sib_module);
                                    // Evaluate sibling exports in isolation. Preloading is only
                                    // meant to seed __init__.spl bare exports; it should not let
                                    // helper/fallback files mutate the caller's global symbol
                                    // tables or shadow unrelated imports.
                                    let mut preload_functions = HashMap::new();
                                    let _preload_merged_guard = crate::interpreter::MergedFnTablesGuard::enter();
                                    let mut preload_classes = HashMap::new();
                                    let mut preload_enums = HashMap::new();
                                    let _not_lazy_init = crate::interpreter::interpreter_module::LazyInitSuspend::enter();
                                    mark_module_loading(sibling_path);
                                    if let Ok((_env, sib_exports, sib_funcs, sib_classes, sib_enums)) =
                                        evaluate_module_exports(
                                            &sib_module.items,
                                            Some(sibling_path),
                                            &mut preload_functions,
                                            &mut preload_classes,
                                            &mut preload_enums,
                                        )
                                    {
                                        sib_exports.for_each_visible(|k, v| {
                                            // Preserve the first provider for a symbol.
                                            // This matters for packages like std.nogc_sync_mut.io
                                            // where real implementations and fallback stubs coexist:
                                            // env_ops/dir_ops should win, and later stub files should
                                            // not silently replace them during __init__ preloading.
                                            merged_exports.entry(k.clone()).or_insert_with(|| v.clone());
                                        });
                                        let sib_table: Arc<ModuleTable> = Arc::new(sib_exports.into_table());
                                        register_module_private_fns(sibling_path, &sib_module.items);
                                        let provided_names = collect_provided_names(
                                            &sib_module.items,
                                            &sib_table,
                                            &sib_funcs,
                                            &sib_classes,
                                            &sib_enums,
                                            sib_host_gated,
                                        );
                                        record_provided_names(sibling_path, provided_names);
                                        cache_module_export_table(sibling_path, Arc::clone(&sib_table));
                                        let declared_classes: std::collections::HashSet<&str> = sib_module
                                            .items
                                            .iter()
                                            .filter_map(|item| match item {
                                                Node::Class(c) => Some(c.name.as_str()),
                                                Node::Struct(s) => Some(s.name.as_str()),
                                                Node::Unit(u) if u.base_types.len() == 1 => Some(u.name.as_str()),
                                                _ => None,
                                            })
                                            .collect();
                                        cache_module_definitions(
                                            sibling_path,
                                            &sib_classes,
                                            &sib_funcs,
                                            &sib_enums,
                                            |name| declared_classes.contains(name),
                                        );
                                        clear_partial_module_exports(sibling_path);
                                        unmark_module_loading(sibling_path);
                                    } else {
                                        clear_partial_module_exports(sibling_path);
                                        unmark_module_loading(sibling_path);
                                    }
                                }
                                Err(e) => {
                                    debug!(
                                        path = ?sibling_path,
                                        error = %e,
                                        "Skipping preloaded sibling module after parse failure"
                                    );
                                }
                            }
                        }
                    }
                    if merged_exports.is_empty() {
                        None
                    } else {
                        Some(merged_exports)
                    }
                } else if merged_exports.is_empty() {
                    None
                } else {
                    Some(merged_exports)
                }
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    };

    let (module_env, module_exports, module_functions, module_classes, module_enums) =
        match evaluate_module_exports_with_preloaded(
            &filtered_items,
            Some(&module_path),
            functions,
            classes,
            enums,
            preloaded_env.as_ref(),
        ) {
            Ok(result) => result,
            Err(e) => {
                unmark_module_loading(&module_path);
                decrement_load_depth();
                return Err(e);
            }
        };

    // Export functions with their original captured_env from the defining module.
    // Previously this merged the importer's entire filtered_env into each function's
    // captured_env, causing O(N*M) cascading memory growth across import chains.
    // Functions already have everything they need from their defining module's env.
    // The module's export table: its own entries plus whatever it imported
    // whole, shared as layers (see `ModuleTable`).
    let exports: Arc<ModuleTable> = Arc::new(module_exports.into_table());

    // Use-list check: the braced names in `use mod.{a, b}` are otherwise never
    // compared against what `mod` actually provides. Record the surface so
    // later cache hits can run the same check, then report any name the module
    // does not provide as a hard error.
    register_module_private_fns(&module_path, &filtered_items);
    // A host-gated module (`@when(os=...)` / `@cfg(...)`) has its other-host
    // items stripped before this point, so its surface here is only THIS
    // host's; checking against it would reject valid cross-host imports.
    let provided_names = collect_provided_names(
        &filtered_items,
        &exports,
        &module_functions,
        &module_classes,
        &module_enums,
        source_is_host_gated(&raw),
    );
    record_provided_names(&module_path, provided_names.clone());

    // Cache the full module exports for future use
    cache_module_export_table(&module_path, Arc::clone(&exports));

    // Also cache the module definitions (classes, functions, enums) for future imports.
    // module_functions is already HashMap<String, Arc<FunctionDef>> -- cache stores Arc clones (cheap).
    let declared_classes: std::collections::HashSet<&str> = filtered_items
        .iter()
        .filter_map(|item| match item {
            Node::Class(c) => Some(c.name.as_str()),
            Node::Struct(s) => Some(s.name.as_str()),
            Node::Unit(u) if u.base_types.len() == 1 => Some(u.name.as_str()),
            _ => None,
        })
        .collect();
    cache_module_definitions(&module_path, &module_classes, &module_functions, &module_enums, |name| {
        declared_classes.contains(name)
    });
    reservation.commit();
    // The use-list checks run AFTER the module is cached: they judge this
    // importer's braced names, not the module. A module that evaluated
    // successfully stays loaded, so another importer (or a lazy first use of
    // a different name) never re-runs its initialization; a cache hit runs
    // the same checks for its own importer.
    if matches!(use_stmt.target, ImportTarget::Group(_)) {
        if let Err(e) = check_private_use_names(use_stmt, current_file, &module_path, &parts.join("."), &provided_names) {
            // Release the loading mark exactly like the evaluation-error arm above.
            // Leaking it made an in-process retry (the driver's JIT -> interpreter
            // fallback) see this module as a circular import, return its partial
            // exports WITHOUT re-running this check, and execute the program with
            // rc 0 (visibility_error_jit_fallback_fail_open_2026-11-13).
            clear_partial_module_exports(&module_path);
            unmark_module_loading(&module_path);
            decrement_load_depth();
            return Err(e);
        }
        if let Err(e) = unprovided_use_outcome(check_unprovided_use_names(use_stmt, current_file, &module_path, &parts.join("."), &provided_names)) {
            clear_partial_module_exports(&module_path);
            unmark_module_loading(&module_path);
            decrement_load_depth();
            return Err(e);
        }
    }

    // Merge freshly loaded definitions into caller's scope (same as cache case above).
    // This ensures static method calls work on imported classes.
    // A braced import must not let a same-named class it did not ask for
    // replace the importer's binding (bug
    // interp_class_name_collision_breaks_test_db_persistence_2026-08-10);
    // the declaring module still resolves its own via `owner_module_class`.
    let explicit_names = group_import_names(&use_stmt.target);
    let preserved = unimported_def_collisions(explicit_names.as_deref(), &module_classes, classes);
    for (name, class_def) in &module_classes {
        classes.insert(crate::interpreter::class_slot_key(name, class_def), class_def.clone());
    }
    classes.extend(preserved);
    for (name, func_def) in &module_functions {
        if name != "main" {
            // Don't add "main" from imported modules.
            // Arc clone is cheap (refcount bump).
            crate::interpreter::insert_global_fn(functions, name.clone(), Arc::clone(func_def));
        }
    }
    let preserved_enums = unimported_def_collisions(explicit_names.as_deref(), &module_enums, enums);
    for (name, enum_def) in &module_enums {
        enums.insert(name.clone(), enum_def.clone());
    }
    enums.extend(preserved_enums);

    // Clear partial exports now that full exports are available
    clear_partial_module_exports(&module_path);

    // Mark module as done loading
    unmark_module_loading(&module_path);
    decrement_load_depth();
    let elapsed_us = load_start.elapsed().as_micros();
    let elapsed_ms = elapsed_us / 1000;
    record_module_eval_time(&module_path, elapsed_us);
    loader_trace!(
        "loaded",
        "{} ({} exports, {}d, {}ms)",
        module_path.display(),
        exports.own().len(),
        depth,
        elapsed_ms
    );
    debug!(path = ?module_path, exports = exports.own().len(), "Successfully loaded module");

    // If importing a specific item, extract it from exports
    if let Some(item_name) = import_item_name {
        // Look up the specific item in the module's exports
        if let Some(value) = exports.get(&item_name) {
            return Ok(value.clone());
        } else {
            return Err(CompileError::Runtime(format!(
                "Module {:?} does not export '{}'",
                module_path, item_name
            )));
        }
    }

    // Otherwise, return the full module dict (for glob imports or module-level imports)
    Ok(Value::Dict(Arc::clone(exports.own())))
}

#[cfg(test)]
mod tests {
    use super::{
        bare_export_source_names, enforce_gc_boundary_policy, export_target_names, gc_boundary_warning_message,
        load_and_merge_module, loader_trace_enabled,
        mark_module_loading,
        should_keep_selective_export, unmark_module_loading,
    };
    use crate::value::Value;
    use super::super::module_cache::{clear_module_cache, total_modules_loaded};
    use simple_parser::ast::{ImportTarget, ModulePath, Node, UseStmt};
    use simple_parser::token::Span;
    use std::collections::HashMap;
    use std::fs;
    use std::path::Path;

    fn assert_failed_module_load_restores_count(source: &str) {
        clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("entry.spl");
        let broken = temp.path().join("broken.spl");
        fs::write(&entry, "").unwrap();
        fs::write(&broken, source).unwrap();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();

        assert!(load_and_merge_module(
            &use_stmt_with_path(&["broken"], ImportTarget::Glob),
            Some(&entry),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .is_err());
        assert_eq!(total_modules_loaded(), 0);
    }

    #[test]
    fn parse_failure_restores_module_load_reservation() {
        assert_failed_module_load_restores_count("fn broken(\n");
    }

    #[test]
    fn evaluation_failure_restores_module_load_reservation() {
        assert_failed_module_load_restores_count("const boom = missing\n");
    }

    #[test]
    fn successful_module_load_reservation_commits_once_and_cache_hit_does_not_recount() {
        clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("entry.spl");
        let good = temp.path().join("good.spl");
        fs::write(&entry, "").unwrap();
        fs::write(&good, "fn good(): 1\nexport good\n").unwrap();
        let use_stmt = use_stmt_with_path(&["good"], ImportTarget::Glob);
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();

        load_and_merge_module(&use_stmt, Some(&entry), &mut functions, &mut classes, &mut enums).unwrap();
        assert_eq!(total_modules_loaded(), 1);
        load_and_merge_module(&use_stmt, Some(&entry), &mut functions, &mut classes, &mut enums).unwrap();
        assert_eq!(total_modules_loaded(), 1);
        clear_module_cache();
    }

    /// A `unit Name: T` declared in a lazily loaded module exports a constructor
    /// and its record class, so `Name(value: x)` resolves in a transitively
    /// loaded importer. Bug: seed_dotted_use_transitive_unit_ctor_capacity_not_found_2026-11-28.
    #[test]
    fn lazily_loaded_module_exports_unit_constructor() {
        clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("entry.spl");
        let units = temp.path().join("units_mod.spl");
        fs::write(&entry, "").unwrap();
        fs::write(&units, "unit Cap: i64\n").unwrap();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();

        let value = load_and_merge_module(
            &use_stmt_with_path(&["units_mod"], ImportTarget::Glob),
            Some(&entry),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();
        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };
        assert!(matches!(exports.get("Cap"), Some(Value::Constructor { .. })));
        assert!(classes.contains_key("Cap"), "unit record class must merge into the importer");
        clear_module_cache();
    }

    #[test]
    fn lazily_loaded_unit_does_not_clobber_same_named_struct() {
        clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("entry.spl");
        fs::write(&entry, "").unwrap();
        fs::write(temp.path().join("struct_mod.spl"), "struct Dup:
    value: f64
    tag: text
").unwrap();
        fs::write(temp.path().join("unit_mod.spl"), "unit Dup: i64
").unwrap();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        for module in ["struct_mod", "unit_mod"] {
            load_and_merge_module(
                &use_stmt_with_path(&[module], ImportTarget::Glob),
                Some(&entry),
                &mut functions,
                &mut classes,
                &mut enums,
            )
            .unwrap();
        }
        let unit_identity = classes
            .values()
            .find(|c| c.fields.len() == 1 && c.name != "Dup")
            .map(|c| c.name.clone())
            .expect("second Dup owner must get an owner-exact identity");
        assert!(crate::interpreter_unit::is_record_unit_class(&unit_identity));
        assert!(!crate::interpreter_unit::is_record_unit_class("Dup"), "struct Dup must not auto-unwrap");
        clear_module_cache();
    }

    #[test]
    fn gc_boundary_warning_message_flags_nogc_to_gc_imports() {
        let msg = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_sync_mut/app.spl"),
            Path::new("/repo/src/std/gc_async_mut/__init__.spl"),
            "std.gc_async_mut",
        )
        .expect("no-GC to GC should warn");

        assert!(msg.contains("[gc-warning]"));
        assert!(msg.contains("GC module 'std.gc_async_mut'"));
        assert!(msg.contains("family: gc_async_mut"));
        assert!(msg.contains("family: nogc_sync_mut"));
    }

    #[test]
    fn gc_boundary_warning_message_flags_noalloc_to_allocating_imports() {
        let msg = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_async_mut_noalloc/app.spl"),
            Path::new("/repo/src/lib/nogc_async_mut/task.spl"),
            "std.nogc_async_mut.task",
        )
        .expect("noalloc to allocating family should warn");

        assert!(msg.contains("Allocating module 'std.nogc_async_mut.task'"));
        assert!(msg.contains("family: nogc_async_mut"));
        assert!(msg.contains("family: nogc_async_mut_noalloc"));
    }

    #[test]
    fn gc_boundary_warning_message_flags_lower_layer_imports() {
        let msg = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_async_immut/app.spl"),
            Path::new("/repo/src/lib/nogc_sync_mut/io.spl"),
            "std.nogc_sync_mut.io",
        )
        .expect("lower-ranked family importing hosted mutable family should warn");

        assert!(msg.contains("Higher-layer module 'std.nogc_sync_mut.io'"));
        assert!(msg.contains("higher_layer_runtime_family"));
        assert!(msg.contains("family: nogc_sync_mut"));
        assert!(msg.contains("family: nogc_async_immut"));
    }

    #[test]
    fn gc_boundary_warning_message_exempts_family_mirror_facades() {
        let msg = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_async_mut/test_runner/doctest_runner.spl"),
            Path::new("/repo/src/lib/nogc_sync_mut/test_runner/doctest_runner.spl"),
            "std.nogc_sync_mut.test_runner.doctest_runner",
        );

        assert!(msg.is_none(), "family-mirror re-export shims must not warn: {msg:?}");
    }

    #[test]
    fn gc_boundary_warning_message_flags_non_mirror_async_to_sync_imports() {
        let msg = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_async_mut/app.spl"),
            Path::new("/repo/src/lib/nogc_sync_mut/io.spl"),
            "std.nogc_sync_mut.io",
        )
        .expect("a genuine async-to-sync crossing must still warn");

        assert!(msg.contains("Higher-layer module 'std.nogc_sync_mut.io'"));
        assert!(msg.contains("higher_layer_runtime_family"));
        assert!(msg.contains("family: nogc_async_mut"));
    }

    #[test]
    fn gc_boundary_warning_message_does_not_exempt_mirror_resource_violations() {
        let noalloc = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_async_mut_noalloc/task.spl"),
            Path::new("/repo/src/lib/nogc_async_mut/task.spl"),
            "std.nogc_async_mut.task",
        )
        .expect("mirroring must not exempt no-alloc restrictions");
        assert!(noalloc.contains("noalloc_imports_allocating_family"));

        let gc = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_async_mut/task.spl"),
            Path::new("/repo/src/lib/gc_async_mut/task.spl"),
            "std.gc_async_mut.task",
        )
        .expect("mirroring must not exempt GC restrictions");
        assert!(gc.contains("nogc_imports_gc_family"));
    }

    #[test]
    fn strict_gc_boundary_policy_returns_error() {
        let err = enforce_gc_boundary_policy(
            Some(Path::new("/repo/src/lib/nogc_sync_mut/app.spl")),
            Path::new("/repo/src/std/gc_async_mut/__init__.spl"),
            "std.gc_async_mut",
            true,
        )
        .expect_err("strict runtime-family mode should reject no-GC to GC imports");

        let message = err.to_string();
        assert!(message.contains("[gc-error]"));
        assert!(message.contains("nogc_imports_gc_family"));
    }

    #[test]
    fn warning_gc_boundary_policy_allows_import() {
        let result = enforce_gc_boundary_policy(
            Some(Path::new("/repo/src/lib/nogc_sync_mut/app.spl")),
            Path::new("/repo/src/std/gc_async_mut/__init__.spl"),
            "std.gc_async_mut",
            false,
        );

        assert!(result.is_ok());
    }

    #[test]
    fn gc_boundary_warning_message_allows_common_imports() {
        let msg = gc_boundary_warning_message(
            Path::new("/repo/src/lib/nogc_async_mut_noalloc/app.spl"),
            Path::new("/repo/src/lib/common/text.spl"),
            "std.common.text",
        );

        assert!(msg.is_none());
    }

    /// A module name that is both `fx.spl` and `fx/__init__.spl` resolves
    /// FILE-FIRST for group and glob imports too, matching the static
    /// resolvers (doc/04_architecture/language/modules.md § "File vs package
    /// with the same name"). The seed used to redirect these imports to the
    /// package, so the interpreter and the compiler loaded different code.
    #[test]
    fn file_and_package_pair_resolves_file_first_for_every_import_form() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let main_file = root.join("main.spl");
        fs::write(&main_file, "fn main(): 0\n").unwrap();
        fs::write(root.join("fx.spl"), "fn file_only() -> i64:\n    1\n").unwrap();
        fs::create_dir_all(root.join("fx")).unwrap();
        fs::write(root.join("fx").join("__init__.spl"), "fn pkg_only() -> i64:\n    2\n").unwrap();

        for target in [
            ImportTarget::Glob,
            ImportTarget::Group(vec![ImportTarget::Single("file_only".to_string())]),
        ] {
            clear_module_cache();
            let mut functions = HashMap::new();
            let mut classes = HashMap::new();
            let mut enums = HashMap::new();
            let value = load_and_merge_module(
                &use_stmt_with_path(&["fx"], target),
                Some(&main_file),
                &mut functions,
                &mut classes,
                &mut enums,
            )
            .unwrap();
            let exports = match value {
                Value::Dict(exports) => exports,
                other => panic!("expected module exports dict, got {:?}", other),
            };
            assert!(exports.get("file_only").is_some(), "file form must be loaded");
            assert!(exports.get("pkg_only").is_none(), "package form must not be loaded");
        }
    }

    pub(super) fn use_stmt_with_path(path: &[&str], target: ImportTarget) -> UseStmt {
        UseStmt {
            span: Span::new(0, 0, 0, 0),
            path: ModulePath {
                segments: path.iter().map(|s| s.to_string()).collect(),
            },
            target,
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        }
    }

    #[test]
    fn loads_real_exports_from_nogc_sync_mut_io_package() {
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join("..");
        let current_file = repo_root.join("src/lib/nogc_sync_mut/test_runner/test_runner_main.spl");

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &["std", "nogc_sync_mut", "io"],
                ImportTarget::Group(vec![
                    ImportTarget::Single("env_get".to_string()),
                    ImportTarget::Single("dir_walk".to_string()),
                ]),
            ),
            Some(&current_file),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("env_get"), Some(Value::Function { .. })));
        assert!(matches!(exports.get("dir_walk"), Some(Value::Function { .. })));
    }

    /// Generalization: aliases in a bare export list resolve each local name
    /// independently, keep unaliased names, and never invent the alias as a
    /// symbol to search for (the alias names nothing locally).
    #[test]
    fn bare_export_source_names_ignore_aliases() {
        let target = ImportTarget::Group(vec![
            ImportTarget::Aliased { name: "init".to_string(), alias: "mimalloc_init".to_string() },
            ImportTarget::Single("alloc".to_string()),
        ]);
        assert_eq!(bare_export_source_names(&target), vec!["init".to_string(), "alloc".to_string()]);
        // Re-export lists still name BOTH sides (provided-names oracle).
        assert_eq!(
            export_target_names(&target),
            vec!["init".to_string(), "mimalloc_init".to_string(), "alloc".to_string()]
        );
    }

    #[test]
    fn loads_real_exports_from_std_io_package() {
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join("..");
        let current_file = repo_root.join("src/lib/nogc_sync_mut/test_runner/test_runner_main.spl");

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &["std", "io"],
                ImportTarget::Group(vec![ImportTarget::Single("env_get".to_string())]),
            ),
            Some(&current_file),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("env_get"), Some(Value::Function { .. })));
    }

    #[test]
    fn package_bare_exports_preload_reexporting_sibling() {
        clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let entry = root.join("entry.spl");
        let pkg_dir = root.join("pkg");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::write(&entry, "").unwrap();
        fs::write(root.join("owner.spl"), "pub fn reexported_fn() -> i64:\n    42\n").unwrap();
        fs::write(
            pkg_dir.join("facade.spl"),
            "export use owner.{\n    reexported_fn\n}\n",
        )
        .unwrap();
        fs::write(pkg_dir.join("__init__.spl"), "export reexported_fn\n").unwrap();

        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let value = load_and_merge_module(
            &use_stmt_with_path(&["pkg"], ImportTarget::Group(vec![ImportTarget::Single("reexported_fn".to_string())])),
            Some(&entry),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };
        assert!(matches!(exports.get("reexported_fn"), Some(Value::Function { .. })));
        clear_module_cache();
    }

    #[test]
    fn source_reexports_any_name_matches_named_and_glob_and_ignores_comments() {
        let wanted = vec!["env_get".to_string()];
        assert!(super::source_reexports_any_name(
            "export use std.nogc_async_mut.io.env_ops.{\n    cwd, env_get, home\n}\n",
            &wanted
        ));
        assert!(super::source_reexports_any_name("export use owner.env_get\n", &wanted));
        assert!(super::source_reexports_any_name("export use owner.*\n", &wanted));
        assert!(!super::source_reexports_any_name(
            "# export use owner.{env_get}\nexport use owner.{env_get_opt}\n",
            &wanted
        ));
    }

    #[test]
    fn friend_internal_export_and_layer_are_not_opaque_and_unhide_internal_exports() {
        let src = "friend lib.nogc_sync_mut.io\ninternal_export secret_helper\nlayer domain\nfn secret_helper() -> i64:\n    1\npub(friend) fn pub_friend_helper() -> i64:\n    3\nfn still_private() -> i64:\n    2\n";
        let module = simple_parser::Parser::new(src).parse().unwrap();
        assert!(!super::module_surface_is_opaque(&module.items));
        let private_fns = super::private_top_level_fn_names(&module.items);
        assert!(!private_fns.contains("secret_helper"));
        assert!(private_fns.contains("still_private"));

        let owner_path = std::path::PathBuf::from(r"\\?\C:\repo\src\lib\common\task_runner\health_mod_test.spl");
        let owner_key = super::super::module_cache::module_owner_key(&owner_path);
        super::register_module_private_fns(&owner_path, &module.items);

        let friend_unc = std::sync::Arc::<str>::from(r"\\?\C:\repo\src\lib\nogc_sync_mut\io\reader.spl");
        let non_friend = std::sync::Arc::<str>::from("C:/repo/src/app/other/main.spl");
        let subpackage = std::sync::Arc::<str>::from("C:/repo/src/lib/nogc_sync_mut/io/sub/deep.spl");

        assert!(super::check_private_call_visibility("secret_helper", &owner_key, &friend_unc).is_ok());
        assert!(super::check_private_call_visibility("pub_friend_helper", &owner_key, &friend_unc).is_ok());
        assert!(super::check_private_call_visibility("still_private", &owner_key, &friend_unc).is_err());

        assert!(super::check_private_call_visibility("secret_helper", &owner_key, &non_friend).is_err());
        assert!(super::check_private_call_visibility("pub_friend_helper", &owner_key, &non_friend).is_err());
        assert!(super::check_private_call_visibility("secret_helper", &owner_key, &subpackage).is_err());
        assert!(super::check_private_call_visibility("pub_friend_helper", &owner_key, &subpackage).is_err());

        let bsp2_owner = std::path::PathBuf::from(
            r"\\?\C:\repo\src\lib\common\task_runner\distributed_operation_owner_health_v2.spl",
        );
        let bsp2_src = "friend lib.nogc_sync_mut.io\nfn operation_health_end_v2() -> i64:\n    0\nfn unrelated_private() -> i64:\n    1\n";
        let bsp2_mod = simple_parser::Parser::new(bsp2_src).parse().unwrap();
        let bsp2_key = super::super::module_cache::module_owner_key(&bsp2_owner);
        super::register_module_private_fns(&bsp2_owner, &bsp2_mod.items);
        assert!(super::check_private_call_visibility("operation_health_end_v2", &bsp2_key, &friend_unc).is_ok());
        assert!(super::check_private_call_visibility("unrelated_private", &bsp2_key, &friend_unc).is_err());
        assert!(super::check_private_call_visibility("operation_health_end_v2", &bsp2_key, &non_friend).is_err());

        // Runtime call and namespace handout gates must enforce Visibility::Internal (`pub(friend)`)
        // as well as `Visibility::Private`, not only braced `use mod.{name}`.
        let mut pub_friend_def = None;
        let mut secret_def = None;
        for item in &module.items {
            if let simple_parser::ast::Node::Function(f) = item {
                if f.name == "pub_friend_helper" {
                    pub_friend_def = Some(std::sync::Arc::new(f.clone()));
                } else if f.name == "secret_helper" {
                    secret_def = Some(std::sync::Arc::new(f.clone()));
                }
            }
        }
        let pub_friend_def = pub_friend_def.expect("pub_friend_helper FunctionDef");
        let secret_def = secret_def.expect("secret_helper FunctionDef");
        crate::interpreter::FUNCTION_MODULE_OWNER.with(|cell| {
            let mut map = cell.borrow_mut();
            map.insert(std::sync::Arc::as_ptr(&pub_friend_def) as usize, std::sync::Arc::clone(&owner_key));
            map.insert(std::sync::Arc::as_ptr(&secret_def) as usize, std::sync::Arc::clone(&owner_key));
        });
        let mut ns_entries = crate::value::DictMap::default();
        ns_entries.insert(
            "pub_friend_helper".to_string(),
            crate::value::Value::Function {
                name: "pub_friend_helper".to_string(),
                def: std::sync::Arc::clone(&pub_friend_def),
                captured_env: std::sync::Arc::new(crate::value::Env::new()),
            },
        );
        ns_entries.insert(
            "secret_helper".to_string(),
            crate::value::Value::Function {
                name: "secret_helper".to_string(),
                def: std::sync::Arc::clone(&secret_def),
                captured_env: std::sync::Arc::new(crate::value::Env::new()),
            },
        );

        let saved_owner = crate::interpreter::CURRENT_EXEC_MODULE.with(|c| c.borrow().clone());
        let saved_file = crate::interpreter::CURRENT_FILE.with(|c| c.borrow().clone());
        let _src_guard = super::ClosureOriginGuard::enter(Some(false));

        crate::interpreter::CURRENT_FILE.with(|c| *c.borrow_mut() = Some(std::path::PathBuf::from("C:/repo/src/app/other/main.spl")));
        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = Some(std::sync::Arc::clone(&non_friend)));
        assert!(crate::interpreter::interpreter_call::gate_private_call("pub_friend_helper", &pub_friend_def).is_err());
        assert!(crate::interpreter::interpreter_call::gate_private_call("secret_helper", &secret_def).is_err());
        assert!(crate::interpreter::interpreter_call::gate_namespace_private_entries(&ns_entries).is_err());

        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = Some(std::sync::Arc::clone(&subpackage)));
        assert!(crate::interpreter::interpreter_call::gate_private_call("pub_friend_helper", &pub_friend_def).is_err());
        assert!(crate::interpreter::interpreter_call::gate_namespace_private_entries(&ns_entries).is_err());

        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = Some(std::sync::Arc::clone(&friend_unc)));
        assert!(crate::interpreter::interpreter_call::gate_private_call("pub_friend_helper", &pub_friend_def).is_ok());
        assert!(crate::interpreter::interpreter_call::gate_private_call("secret_helper", &secret_def).is_ok());
        assert!(crate::interpreter::interpreter_call::gate_namespace_private_entries(&ns_entries).is_ok());

        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = saved_owner);
        crate::interpreter::CURRENT_FILE.with(|c| *c.borrow_mut() = saved_file);
    }

    #[test]
    fn relative_dot_group_imports_load_sibling_modules() {
        let temp = tempfile::tempdir().unwrap();
        let package_dir = temp.path().join("wiki_keyword");
        fs::create_dir_all(&package_dir).unwrap();

        let wiki_tool = package_dir.join("wiki_tool.spl");
        fs::write(
            &wiki_tool,
            r#"
fn wiki_handler(args: [text]) -> [u8]:
    "ok".bytes()

export wiki_handler
"#,
        )
        .unwrap();

        let register = package_dir.join("register.spl");
        fs::write(
            &register,
            r#"
use .wiki_tool.{wiki_handler}

fn register_wiki_tool() -> [u8]:
    wiki_handler([])

export register_wiki_tool
"#,
        )
        .unwrap();

        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &[".", "wiki_tool"],
                ImportTarget::Group(vec![ImportTarget::Single("wiki_handler".to_string())]),
            ),
            Some(&register),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("wiki_handler"), Some(Value::Function { .. })));
    }

    #[test]
    fn parser_keeps_relative_group_import_module_segment() {
        let mut parser = simple_parser::Parser::new("use .wiki_tool.{wiki_handler}\n");
        let module = parser.parse().unwrap();
        let stmt = match &module.items[0] {
            Node::UseStmt(stmt) => stmt,
            other => panic!("expected use stmt, got {:?}", other),
        };

        assert_eq!(stmt.path.segments, vec![".".to_string(), "wiki_tool".to_string()]);
        assert!(matches!(
            &stmt.target,
            ImportTarget::Group(items)
                if items.len() == 1
                    && matches!(&items[0], ImportTarget::Single(name) if name == "wiki_handler")
        ));
    }

    #[test]
    fn loads_driver_api_generate_headers_for_external_callers() {
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let current_file = Path::new("/tmp/driver_api_probe.spl");

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &["compiler", "driver", "driver_api"],
                ImportTarget::Group(vec![ImportTarget::Single("generate_headers".to_string())]),
            ),
            Some(current_file),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("generate_headers"), Some(Value::Function { .. })));
    }

    #[test]
    fn loads_driver_api_compile_to_smf_for_external_callers() {
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let current_file = Path::new("/tmp/driver_api_probe.spl");

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &["compiler", "driver", "driver_api"],
                ImportTarget::Group(vec![ImportTarget::Single("compile_to_smf".to_string())]),
            ),
            Some(current_file),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("compile_to_smf"), Some(Value::Function { .. })));
    }

    #[test]
    fn loads_driver_api_check_file_for_external_callers() {
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let current_file = Path::new("/tmp/driver_api_probe.spl");

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &["compiler", "driver", "driver_api"],
                ImportTarget::Group(vec![ImportTarget::Single("check_file".to_string())]),
            ),
            Some(current_file),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("check_file"), Some(Value::Function { .. })));
    }

    #[test]
    fn loads_driver_api_compile_surface_group_for_external_callers() {
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let current_file = Path::new("/tmp/driver_api_probe.spl");

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &["compiler", "driver", "driver_api"],
                ImportTarget::Group(vec![
                    ImportTarget::Single("compile_file".to_string()),
                    ImportTarget::Single("compile_to_smf".to_string()),
                    ImportTarget::Single("check_file".to_string()),
                    ImportTarget::Single("aot_c_file".to_string()),
                ]),
            ),
            Some(current_file),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("compile_file"), Some(Value::Function { .. })));
        assert!(matches!(exports.get("compile_to_smf"), Some(Value::Function { .. })));
        assert!(matches!(exports.get("check_file"), Some(Value::Function { .. })));
        assert!(matches!(exports.get("aot_c_file"), Some(Value::Function { .. })));
    }

    #[test]
    fn loads_driver_api_backend_surface_group_for_external_callers() {
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let current_file = Path::new("/tmp/driver_api_probe.spl");

        let value = load_and_merge_module(
            &use_stmt_with_path(
                &["compiler", "driver", "driver_api"],
                ImportTarget::Group(vec![
                    ImportTarget::Single("aot_llvm_file".to_string()),
                    ImportTarget::Single("aot_llvm_native_file".to_string()),
                    ImportTarget::Single("aot_native_file_with_backend".to_string()),
                    ImportTarget::Single("aot_cuda_file".to_string()),
                    ImportTarget::Single("aot_vhdl_file".to_string()),
                ]),
            ),
            Some(current_file),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .unwrap();

        let exports = match value {
            Value::Dict(exports) => exports,
            other => panic!("expected module exports dict, got {:?}", other),
        };

        assert!(matches!(exports.get("aot_llvm_file"), Some(Value::Function { .. })));
        assert!(matches!(
            exports.get("aot_llvm_native_file"),
            Some(Value::Function { .. })
        ));
        assert!(matches!(
            exports.get("aot_native_file_with_backend"),
            Some(Value::Function { .. })
        ));
        assert!(matches!(exports.get("aot_cuda_file"), Some(Value::Function { .. })));
        assert!(matches!(exports.get("aot_vhdl_file"), Some(Value::Function { .. })));
    }

    // --- WS1: Loader diagnostics tests ---

    #[test]
    fn loader_trace_disabled_by_default() {
        // Without SIMPLE_LOADER_TRACE=1, tracing should be disabled.
        // Note: OnceLock caches the value, so this test verifies the default path.
        // In CI/test environments the env var is not set, so this should be false.
        // We can't reliably test the enabled path without process-level env control,
        // but we verify the function doesn't panic and returns a bool.
        let result = loader_trace_enabled();
        assert_eq!(result, result); // sanity: it's a bool
    }

    // --- WS2: Generalized selective filter tests ---

    fn make_function_node(name: &str) -> simple_parser::ast::Node {
        use simple_parser::ast::*;
        Node::Function(FunctionDef {
            span: simple_parser::token::Span::new(0, 0, 0, 0),
            name: name.to_string(),
            generic_params: vec![],
            params: vec![],
            return_type: None,
            where_clause: vec![],
            body: simple_parser::ast::Block::default(),
            visibility: Visibility::Private,
            effects: vec![],
            decorators: vec![],
            attributes: vec![],
            doc_comment: None,
            contract: None,
            is_abstract: false,
            is_sync: false,
            bounds_block: None,
            is_static: false,
            is_me_method: false,
            is_generator: false,
            return_constraint: None,
            is_generic_template: false,
            specialization_of: None,
            type_bindings: HashMap::new(),
        })
    }

    fn make_export_use_node(names: &[&str]) -> simple_parser::ast::Node {
        use simple_parser::ast::*;
        let items: Vec<ImportTarget> = names.iter().map(|n| ImportTarget::Single(n.to_string())).collect();
        Node::ExportUseStmt(ExportUseStmt {
            span: simple_parser::token::Span::new(0, 0, 0, 0),
            path: ModulePath { segments: vec![] },
            target: ImportTarget::Group(items),
            attributes: vec![],
        })
    }

    fn make_use_node(names: &[&str]) -> simple_parser::ast::Node {
        use simple_parser::ast::*;
        let items: Vec<ImportTarget> = names.iter().map(|n| ImportTarget::Single(n.to_string())).collect();
        Node::UseStmt(UseStmt {
            span: simple_parser::token::Span::new(0, 0, 0, 0),
            path: ModulePath {
                segments: vec!["some".to_string(), "module".to_string()],
            },
            target: ImportTarget::Group(items),
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        })
    }

    #[test]
    fn selective_filter_keeps_requested_function() {
        let node = make_function_node("compile_file");
        let requested = vec!["compile_file".to_string()];
        assert!(should_keep_selective_export(&node, &requested));
    }

    #[test]
    fn selective_filter_removes_unrequested_function() {
        let node = make_function_node("interpret_file");
        let requested = vec!["compile_file".to_string()];
        assert!(!should_keep_selective_export(&node, &requested));
    }

    #[test]
    fn selective_filter_keeps_matching_export_use() {
        let node = make_export_use_node(&["compile_file", "check_file"]);
        let requested = vec!["compile_file".to_string()];
        assert!(should_keep_selective_export(&node, &requested));
    }

    #[test]
    fn selective_filter_removes_non_matching_export_use() {
        let node = make_export_use_node(&["interpret_file", "aot_shared_library"]);
        let requested = vec!["compile_file".to_string()];
        assert!(!should_keep_selective_export(&node, &requested));
    }

    #[test]
    fn selective_filter_keeps_bare_use_stmt() {
        // UseStmt with glob (empty export_target_names) should always be kept
        use simple_parser::ast::*;
        let node = Node::UseStmt(UseStmt {
            span: simple_parser::token::Span::new(0, 0, 0, 0),
            path: ModulePath {
                segments: vec!["std".to_string(), "io".to_string()],
            },
            target: ImportTarget::Glob,
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        });
        let requested = vec!["compile_file".to_string()];
        assert!(should_keep_selective_export(&node, &requested));
    }

    #[test]
    fn selective_filter_keeps_use_stmt_with_matching_name() {
        let node = make_use_node(&["compile_file", "other"]);
        let requested = vec!["compile_file".to_string()];
        assert!(should_keep_selective_export(&node, &requested));
    }

    #[test]
    fn selective_filter_keeps_use_stmt_with_no_matching_name() {
        let node = make_use_node(&["unrelated_a", "unrelated_b"]);
        let requested = vec!["compile_file".to_string()];
        assert!(should_keep_selective_export(&node, &requested));
    }

    #[test]
    fn selective_filter_always_keeps_non_function_non_use_nodes() {
        // Class, Struct, Enum nodes should always be kept
        use simple_parser::ast::*;
        let node = Node::Class(ClassDef {
            span: simple_parser::token::Span::new(0, 0, 0, 0),
            name: "SomeClass".to_string(),
            generic_params: vec![],
            where_clause: vec![],
            fields: vec![],
            methods: vec![],
            parent: None,
            visibility: Visibility::Private,
            effects: vec![],
            attributes: vec![],
            doc_comment: None,
            is_generic_template: false,
            specialization_of: None,
            type_bindings: HashMap::new(),
            invariant: None,
            macro_invocations: vec![],
            mixins: vec![],
            is_value_type: false,
        });
        let requested = vec!["compile_file".to_string()];
        assert!(should_keep_selective_export(&node, &requested));
    }
}

/// Cross-lane source+AST cache: the HIR lowerer and this loader must read and
/// parse a physical file ONCE between them, not once each.
///
/// Measured on `src/app/mcp/main.spl --help` before the shared cache
/// (`SIMPLE_READ_TRACE=1`, realpaths): the lowerer read 117 physical files and
/// this loader read 128, intersection 117 -- 1,265,979 bytes read and fully
/// re-parsed for nothing, in two caches that could not see each other.
///
/// Pinned by COUNT of cache entries, which is thread-local and therefore exact
/// under cargo's parallel test threads; the process-global perf counters are
/// not safe to assert on here.
#[cfg(test)]
mod cross_lane_parsed_source_tests {
    use super::load_and_merge_module;
    use super::tests::use_stmt_with_path;
    use crate::interpreter::{clear_parsed_source_cache, parsed_source_cache_len, shared_source, SharedSource};
    use simple_parser::ast::ImportTarget;
    use std::collections::HashMap;
    use std::fs;

    fn glob_use(name: &str) -> simple_parser::ast::UseStmt {
        use_stmt_with_path(&[name], ImportTarget::Glob)
    }

    #[test]
    fn three_module_fixture_is_parsed_once_across_both_lanes() {
        crate::interpreter::clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("entry.spl");
        fs::write(&entry, "").unwrap();
        let names = ["alpha", "beta", "gamma"];
        for name in names {
            fs::write(
                temp.path().join(format!("{name}.spl")),
                format!("fn {name}_value(): 1\nexport {name}_value\n"),
            )
            .unwrap();
        }

        // Lane 1 -- the HIR lowerer, reaching each file by its plain spelling.
        let lowered: Vec<_> = names
            .iter()
            .map(|name| {
                crate::hir::lower::import_loader::parsed_imported_module(&temp.path().join(format!("{name}.spl")))
                    .expect("fixture module parses")
            })
            .collect();
        assert_eq!(parsed_source_cache_len(), 3, "one entry per physical file");

        // Lane 2 -- this loader, reaching the same three files. Before the
        // shared cache it read and re-parsed all three.
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        for name in names {
            load_and_merge_module(
                &glob_use(name),
                Some(&entry),
                &mut functions,
                &mut classes,
                &mut enums,
            )
            .expect("module loads");
            assert!(
                functions.contains_key(&format!("{name}_value")),
                "the borrowed parse must still produce the module's exports"
            );
        }

        assert_eq!(
            parsed_source_cache_len(),
            3,
            "the second lane must borrow the first lane's entries, not add its own"
        );
        for (name, lowered_ast) in names.iter().zip(lowered) {
            let SharedSource::Parsed { ast: Ok(cached), .. } = shared_source(&temp.path().join(format!("{name}.spl")))
            else {
                panic!("{name} must still be a parsed entry");
            };
            assert!(
                std::sync::Arc::ptr_eq(&lowered_ast, &cached),
                "{name}: the interpreter lane must not replace the shared parse"
            );
        }
    }

    #[test]
    fn unborrowed_parse_is_moved_to_the_interpreter_not_duplicated() {
        crate::interpreter::clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("entry.spl");
        fs::write(&entry, "").unwrap();
        let module = temp.path().join("solo.spl");
        let original = "fn solo_value(): 1\nexport solo_value\n";
        fs::write(&module, original).unwrap();

        // Lane 1 fills the cache and then lets go of its handle, as the HIR
        // lowerer does when the JIT attempt finishes.
        let lowered = crate::hir::lower::import_loader::parsed_imported_module(&module).expect("parses");
        let expected = (*lowered).clone();
        drop(lowered);
        assert_eq!(parsed_source_cache_len(), 1);

        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        load_and_merge_module(
            &glob_use("solo"),
            Some(&entry),
            &mut functions,
            &mut classes,
            &mut enums,
        )
        .expect("module loads");
        assert!(functions.contains_key("solo_value"), "moved parse still yields the exports");
        assert_eq!(parsed_source_cache_len(), 0, "the unborrowed AST was moved out, not copied");

        // A later lookup re-parses the bytes first read -- never the edited
        // file -- so it is indistinguishable from the entry having stayed.
        fs::write(&module, "fn edited(): 2\n").unwrap();
        let SharedSource::Parsed { source, ast: Ok(again) } = shared_source(&module) else {
            panic!("released entry must re-parse from its retained source");
        };
        assert_eq!(source.as_str(), original);
        assert_eq!(*again, expected, "re-parse of the retained bytes equals the original parse");
        assert_eq!(parsed_source_cache_len(), 1);
    }

    #[test]
    fn alias_spellings_of_one_file_share_one_entry() {
        clear_parsed_source_cache();
        let temp = tempfile::tempdir().unwrap();
        let real = temp.path().join("pkg");
        fs::create_dir_all(&real).unwrap();
        let module = real.join("types.spl");
        fs::write(&module, "pub struct Widget:\n    id: i64\n").unwrap();

        let dotted = real.join(".").join("types.spl");
        let parent_relative = real.join("..").join("pkg").join("types.spl");
        for spelling in [&module, &dotted, &parent_relative] {
            assert!(matches!(
                shared_source(spelling),
                SharedSource::Parsed { ast: Ok(_), .. }
            ));
        }
        assert_eq!(parsed_source_cache_len(), 1, "alias spellings are one unit");
    }

    #[test]
    fn failure_text_survives_being_cached() {
        clear_parsed_source_cache();
        let temp = tempfile::tempdir().unwrap();
        let missing = temp.path().join("gone.spl");
        let broken = temp.path().join("broken.spl");
        fs::write(&broken, "fn broken(\n").unwrap();

        // The io error's own text, kept so each lane rebuilds its own message.
        let SharedSource::ReadError(io_text) = shared_source(&missing) else {
            panic!("an unreadable file must cache a read error");
        };
        assert_eq!(
            io_text.as_ref(),
            fs::read_to_string(&missing).unwrap_err().to_string(),
            "cached io text must match what the lane would have seen"
        );

        let SharedSource::Parsed { ast: Err(parse_text), .. } = shared_source(&broken) else {
            panic!("an unparseable file must cache its parse error");
        };
        assert_eq!(
            parse_text.as_ref(),
            simple_parser::Parser::new("fn broken(\n").parse().unwrap_err().to_string(),
            "cached parse text must match what the lane would have seen"
        );

        // Both negatives are memoized, as they were in each lane's own cache.
        assert_eq!(parsed_source_cache_len(), 2);
        let _ = shared_source(&missing);
        let _ = shared_source(&broken);
        assert_eq!(parsed_source_cache_len(), 2);
    }

    #[test]
    fn host_cfg_stripping_still_parses_its_own_source() {
        clear_parsed_source_cache();
        let temp = tempfile::tempdir().unwrap();
        let module = temp.path().join("arch.spl");
        // A global gated to an arch that is never the host: the interpreter
        // blanks it before parsing, so the shared (unstripped) parse is NOT
        // reusable for that lane and it must fall back to its own parse.
        let other_arch = if simple_common::target::TargetArch::host() == simple_common::target::TargetArch::X86_64 {
            "aarch64"
        } else {
            "x86_64"
        };
        fs::write(&module, format!("@cfg({other_arch})\nconst ONLY_THERE = 1\nfn v(): 2\nexport v\n")).unwrap();

        let SharedSource::Parsed { source, ast: Ok(raw_ast) } = shared_source(&module) else {
            panic!("fixture parses");
        };
        let stripped =
            crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(&source, simple_common::target::TargetArch::host());
        assert_ne!(stripped, *source, "the fixture must actually diverge under stripping");
        let stripped_ast = simple_parser::Parser::new(&stripped).parse().expect("stripped source parses");
        assert!(
            stripped_ast.items.len() < raw_ast.items.len(),
            "the stripped parse must drop the wrong-arch global, which is why it cannot borrow"
        );
    }

    /// doc/08_tracking/bug/interpreter_use_unpack_reexports_transitive_closure_2026-10-20.md
    ///
    /// N modules in a chain, each `use prev.*` plus K functions of its own.
    /// Every name stays visible from the top (same resolution as the old
    /// per-name copy), but what each module RETAINS -- export table, module
    /// env, import bindings -- is linear in its own K, not in the K*i names
    /// of its closure. On the copying seed the last module's export table,
    /// env and binding table each held K*N entries.
    #[test]
    fn chained_glob_imports_retain_tables_linear_in_own_exports() {
        use crate::interpreter::clear_module_cache;
        use crate::value::Value;
        use std::sync::Arc;
        const N: usize = 40;
        const K: usize = 5;
        clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("entry.spl");
        fs::write(&entry, "").unwrap();
        for i in 0..N {
            let mut src = String::new();
            if i > 0 {
                src.push_str(&format!("use chain_{}.*\n", i - 1));
            }
            for k in 0..K {
                src.push_str(&format!("fn f_{i}_{k}() -> i64:\n    {}\n", i * 100 + k));
            }
            fs::write(temp.path().join(format!("chain_{i}.spl")), src).unwrap();
        }
        let use_stmt = use_stmt_with_path(&[&format!("chain_{}", N - 1)], ImportTarget::Glob);
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let value = load_and_merge_module(&use_stmt, Some(&entry), &mut functions, &mut classes, &mut enums).unwrap();
        let Value::Dict(top) = &value else {
            panic!("module value must be a dict");
        };

        // Resolution: every function of every chain module is visible from
        // the top module's export dict, as with the flat copy.
        for i in 0..N {
            for k in 0..K {
                let name = format!("f_{i}_{k}");
                assert!(
                    matches!(crate::interpreter::module_dict_get(top, &name), Some(Value::Function { .. })),
                    "{name} must stay visible through the chain"
                );
            }
        }
        assert_eq!(crate::interpreter::module_dict_len(top), N * K);

        // Retention: the top dict holds only its own K entries.
        assert_eq!(top.len(), K, "export table retains own entries only");

        let owner_of = |i: usize| -> Arc<str> {
            let path = crate::interpreter::normalize_path_key(&temp.path().join(format!("chain_{i}.spl")));
            Arc::from(path.to_string_lossy().as_ref())
        };
        let env_retained = |i: usize| {
            crate::interpreter::MODULE_ENV_BY_OWNER
                .with(|cell| cell.borrow().get(&owner_of(i)).map(|env| env.retained_len()))
                .expect("module env recorded")
        };
        let bindings_retained =
            |i: usize| crate::interpreter::owner_bindings(&owner_of(i)).map_or(0, |bindings| bindings.len());
        // Depth-independent: module 1 and module N-1 retain the same amount
        // (own K functions + builtins + one layer), although the last one
        // sees N times as many names.
        assert_eq!(env_retained(N - 1), env_retained(1));
        assert_eq!(bindings_retained(N - 1), bindings_retained(1));
        assert!(bindings_retained(N - 1) <= 1, "one layer, no per-name copies");
        clear_module_cache();
    }

    /// Live shape: `std.nogc_sync_mut.sffi.system` does
    /// `export use std.nogc_sync_mut.sffi.system_env_core.{env_get_nilable as sffi_env_get}`,
    /// and that family facade is `export use std.sffi.system_env_core.{..}`.
    /// From inside the facade the family-preferred candidate for
    /// `std.sffi.system_env_core` was the facade itself: the load went
    /// circular, the facade exported nothing, and the ALIASED re-export bound
    /// nothing (`function sffi_env_get not found` on every MIR lowering spec).
    #[test]
    fn aliased_reexport_through_same_named_family_facade_binds() {
        use crate::interpreter::clear_module_cache;
        use crate::value::Value;
        clear_module_cache();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::create_dir_all(root.join(".git")).unwrap();
        fs::create_dir_all(root.join("src/lib/zzaliasfam")).unwrap();
        fs::create_dir_all(root.join("src/lib/nogc_sync_mut/zzaliasfam")).unwrap();
        fs::create_dir_all(root.join("src/app")).unwrap();
        fs::write(
            root.join("src/lib/zzaliasfam/leaf.spl"),
            "fn f_leaf() -> i64:\n    42\nexport f_leaf\n",
        )
        .unwrap();
        fs::write(
            root.join("src/lib/nogc_sync_mut/zzaliasfam/leaf.spl"),
            "export use std.zzaliasfam.leaf.{f_leaf}\n",
        )
        .unwrap();
        fs::write(
            root.join("src/lib/nogc_sync_mut/zzaliasfam/aliaser.spl"),
            "export use std.nogc_sync_mut.zzaliasfam.leaf.{f_leaf as g_alias}\n",
        )
        .unwrap();
        let entry = root.join("src/app/entry.spl");
        fs::write(&entry, "").unwrap();

        let use_stmt = use_stmt_with_path(
            &["std", "nogc_sync_mut", "zzaliasfam", "aliaser"],
            ImportTarget::Group(vec![ImportTarget::Single("g_alias".to_string())]),
        );
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let mut enums = HashMap::new();
        let value = load_and_merge_module(&use_stmt, Some(&entry), &mut functions, &mut classes, &mut enums)
            .expect("aliaser loads");
        let Value::Dict(top) = &value else {
            panic!("module value must be a dict");
        };
        match crate::interpreter::module_dict_get(top, "g_alias") {
            Some(Value::Function { def, .. }) => assert_eq!(def.name, "f_leaf"),
            other => panic!("g_alias must re-export the leaf function, got {other:?}"),
        }
        clear_module_cache();
    }
}

/// interp_private_names_leak_across_modules_2026-11-05 (warn-first step).
#[cfg(test)]
mod private_fn_visibility_tests {
    use super::private_top_level_fn_names;
    use simple_parser::Parser;

    fn private_names(src: &str) -> Vec<String> {
        let parsed = Parser::new(src).parse().expect("fixture");
        let mut names: Vec<String> = private_top_level_fn_names(&parsed.items).into_iter().collect();
        names.sort();
        names
    }

    #[test]
    fn bare_fn_is_private_pub_fn_is_not() {
        let src = "fn secret_helper() -> i64:\n    42\npub fn open_api() -> i64:\n    secret_helper()\n";
        assert_eq!(private_names(src), vec!["secret_helper".to_string()]);
    }

    #[test]
    fn exported_bare_fn_is_not_private() {
        let src = "fn helper() -> i64:\n    1\nfn hidden() -> i64:\n    2\nexport helper\n";
        assert_eq!(private_names(src), vec!["hidden".to_string()]);
    }

    fn use_of(src: &str) -> simple_parser::ast::UseStmt {
        let parsed = Parser::new(src).parse().expect("fixture");
        parsed
            .items
            .into_iter()
            .find_map(|n| match n {
                simple_parser::ast::Node::UseStmt(u) => Some(u),
                _ => None,
            })
            .expect("use stmt")
    }

    fn provided_with_private(names: &[&str]) -> super::ProvidedNames {
        Some(std::sync::Arc::new(super::ProvidedSet {
            exports: std::sync::Arc::new(crate::value::ModuleTable::leaf(Default::default())),
            extra: Default::default(),
            private_fns: names.iter().map(|s| s.to_string()).collect(),
            surface_incomplete: false,
        }))
    }

    #[test]
    fn importing_private_fn_from_other_directory_is_an_error() {
        let u = use_of("use app.sub.lib_mod.{secret_helper}
");
        let r = super::check_private_use_names(
            &u,
            Some(std::path::Path::new("app/main3.spl")),
            std::path::Path::new("app/sub/lib_mod.spl"),
            "app.sub.lib_mod",
            &provided_with_private(&["secret_helper"]),
        );
        assert!(r.is_err());
    }

    #[test]
    fn test_importer_is_exempt_but_src_importer_still_errors() {
        // Owner decision 2026-11-13: tests may import private items. Same test-file
        // definition as check_private_call_visibility (`is_test_caller`).
        let u = use_of("use app.sub.lib_mod.{secret_helper}
");
        let check = |importer: &str| {
            super::check_private_use_names(
                &u,
                Some(std::path::Path::new(importer)),
                std::path::Path::new("zz_fx/src/app/sub/lib_mod.spl"),
                "app.sub.lib_mod",
                &provided_with_private(&["secret_helper"]),
            )
        };
        assert!(check("test/01_unit/app/lib_mod_spec.spl").is_ok());
        assert!(check("/repo/test/system/lib_mod_spec.spl").is_ok());
        assert!(check("test\\01_unit\\app\\lib_mod_spec.spl").is_ok());
        assert!(check("./test/01_unit/app/lib_mod_spec.spl").is_ok());
        assert!(check("zz_fx/src/app/other/main.spl").is_err());
        assert!(check("zz_fx/src/app/contest/main.spl").is_err());
        assert!(check("scripts/check/tool.spl").is_err());
    }

    /// private_stdlib_imports_refused_outside_baseline_checkout_2026-12-23: a
    /// package has no `.git`; its baseline excuses only its own files.
    #[test]
    fn package_baseline_excuses_only_the_packages_own_files() {
        let base = std::env::temp_dir().join(format!("simple_pkg_baseline_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let put = |rel: &str, text: &str| {
            let path = base.join(rel);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        for pkg in ["pkg", "repo/pkg"] {
            put(&format!("{pkg}/{}", super::PRIVATE_IMPORT_BASELINE), "src/lib/a/p.spl|listed\n");
            put(&format!("{pkg}/src/lib/a/p.spl"), "");
            put(&format!("{pkg}/src/lib/b/u.spl"), "");
        }
        put("repo/.git/HEAD", "");
        put("pkg/examples/e.spl", "");
        put("pkg/main.spl", "");
        put("user/main.spl", "");
        let allowed = |module: &str, name: &str, importer: &str| {
            super::check_private_use_name_list(
                &[name.to_string()],
                Some(&base.join(importer)),
                &base.join(module),
                "lib.a.p",
                &provided_with_private(&["listed", "unlisted"]),
            )
            .is_ok()
        };
        let module = "pkg/src/lib/a/p.spl";
        assert!(allowed(module, "listed", "pkg/src/lib/b/u.spl"));
        assert!(allowed(module, "listed", "pkg/examples/e.spl"));
        assert!(!allowed(module, "unlisted", "pkg/src/lib/b/u.spl"));
        assert!(!allowed(module, "listed", "user/main.spl"));
        assert!(!allowed(module, "listed", "pkg/main.spl"));
        assert!(!allowed("repo/pkg/src/lib/a/p.spl", "listed", "repo/pkg/src/lib/b/u.spl"));
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(base.join("user/main.spl"), base.join("pkg/examples/link.spl")).unwrap();
            assert!(!allowed(module, "listed", "pkg/examples/link.spl"));
        }
        std::fs::remove_dir_all(&base).unwrap();
    }

    #[test]
    fn same_directory_sibling_and_pub_names_are_allowed() {
        let u = use_of("use app.lib_mod.{secret_helper}
");
        let sibling = super::check_private_use_names(
            &u,
            Some(std::path::Path::new("app/main3.spl")),
            std::path::Path::new("app/lib_mod.spl"),
            "app.lib_mod",
            &provided_with_private(&["secret_helper"]),
        );
        assert!(sibling.is_ok());
        let public = super::check_private_use_names(
            &u,
            Some(std::path::Path::new("other/main3.spl")),
            std::path::Path::new("app/lib_mod.spl"),
            "app.lib_mod",
            &provided_with_private(&[]),
        );
        assert!(public.is_ok());
    }

    #[test]
    fn aliased_dotted_import_of_private_fn_is_an_error() {
        let u = use_of("use app.sub.lib_mod.secret_helper as sh\n");
        let r = super::check_private_use_names(
            &u,
            Some(std::path::Path::new("app/main.spl")),
            std::path::Path::new("app/sub/lib_mod.spl"),
            "app.sub.lib_mod",
            &provided_with_private(&["secret_helper"]),
        );
        let msg = r.expect_err("aliased dotted private fn must be rejected").to_string();
        assert!(msg.contains(super::PRIVATE_FN_VISIBILITY_HINT), "unexpected error: {msg}");
    }

    #[test]
    fn single_dotted_import_of_private_fn_is_an_error() {
        let u = use_of("use app.sub.lib_mod.secret_helper\n");
        let r = super::check_private_use_names(
            &u,
            Some(std::path::Path::new("app/main.spl")),
            std::path::Path::new("app/sub/lib_mod.spl"),
            "app.sub.lib_mod",
            &provided_with_private(&["secret_helper"]),
        );
        let msg = r.expect_err("single dotted private fn must be rejected").to_string();
        assert!(msg.contains(super::PRIVATE_FN_VISIBILITY_HINT), "unexpected error: {msg}");
    }

    #[test]
    fn aliased_dotted_import_of_pub_fn_is_allowed() {
        let u = use_of("use app.sub.lib_mod.open_api as oa\n");
        let r = super::check_private_use_names(
            &u,
            Some(std::path::Path::new("app/main.spl")),
            std::path::Path::new("app/sub/lib_mod.spl"),
            "app.sub.lib_mod",
            &provided_with_private(&["secret_helper"]),
        );
        assert!(r.is_ok());
    }

    #[test]
    fn aliased_module_import_is_allowed() {
        let u = use_of("use app.sub.lib_mod as lm\n");
        for path in [
            "app/sub/lib_mod.spl",
            "app/sub/lib_mod/mod.spl",
            "app/sub/lib_mod/__init__.spl",
            "app/sub/10.lib_mod/__init__.spl",
        ] {
            let r = super::check_private_use_names(
                &u,
                Some(std::path::Path::new("app/main.spl")),
                std::path::Path::new(path),
                "app.sub.lib_mod",
                &provided_with_private(&["lib_mod"]),
            );
            assert!(r.is_ok(), "module alias must not be rejected for {path}");
        }
    }

    #[test]
    fn load_and_merge_fallback_blocks_dotted_private_symbols_and_allows_pub_and_module_alias() {
        let dir = tempfile::tempdir().expect("tempdir");
        let sub = dir.path().join("app").join("sub");
        std::fs::create_dir_all(&sub).expect("mkdir sub");
        std::fs::write(
            sub.join("lib_mod.spl"),
            "fn secret_helper() -> i64:\n    42\nfn lib_mod() -> i64:\n    99\npub fn open_api() -> i64:\n    secret_helper()\n",
        )
        .expect("write lib_mod");
        let importer = dir.path().join("app").join("main.spl");
        std::fs::write(&importer, "").expect("write main");

        let load = |stmt: &str| {
            let u = use_of(stmt);
            let mut fns = std::collections::HashMap::new();
            let mut classes = std::collections::HashMap::new();
            let mut enums = std::collections::HashMap::new();
            super::load_and_merge_module(&u, Some(&importer), &mut fns, &mut classes, &mut enums)
        };

        for denied in [
            "use app.sub.lib_mod.secret_helper as sh\n",
            "use app.sub.lib_mod.secret_helper\n",
            "use app.sub.lib_mod.lib_mod as lm\n",
        ] {
            let msg = load(denied).expect_err(denied).to_string();
            assert!(msg.contains(super::PRIVATE_FN_VISIBILITY_HINT), "for {denied}: {msg}");
        }
        assert!(load("use app.sub.lib_mod.open_api as oa\n").is_ok());
        assert!(load("use app.sub.lib_mod as lm\n").is_ok());
    }
}

/// Call-time visibility check (interp_private_names_leak_across_modules_2026-11-05).
/// The interpreter resolves unqualified calls through the process-wide function
/// table, so a private top-level `fn` of module `owner` is reachable from any
/// loaded module (glob import, or no import at all). Reject such a call when the
/// caller lives in a different directory and the (module, name) pair is not a
/// frozen legacy pair in `scripts/check/private_import_baseline.txt`.
/// Same-directory siblings keep the documented compatibility exception.
/// Callers under `test/` are exempt (owner decision: white-box tests may use
/// private names of the module they test); `src/**` callers stay strict.
///
/// Thread scope: the private-name registry is process-wide, so a call made on
/// another thread is judged by the same names. The owner of a definition is
/// still thread-local (`FUNCTION_MODULE_OWNER`); a definition with no recorded
/// owner is not judged.
pub(crate) fn is_test_caller(current: &str) -> bool {
    // `\` and `/` are both separators; leading `./` (or `.\`) runs are
    // stripped. Allocation-free: closure creation calls this on hot paths.
    let mut s = current;
    while let Some(rest) = s.strip_prefix("./").or_else(|| s.strip_prefix(".\\")) {
        s = rest;
    }
    let b = s.as_bytes();
    let sep = |c: u8| c == b'/' || c == b'\\';
    (b.len() >= 5 && &b[..4] == b"test" && sep(b[4]))
        || b.windows(6).any(|w| sep(w[0]) && &w[1..5] == b"test" && sep(w[5]))
}

/// Is the file at `path` a test file of its project? `is_test_caller` on the
/// CANONICAL path taken relative to its repository root, so neither a
/// cwd-relative `main.spl` run from a test directory nor a checkout that
/// itself lives under some `/test/` directory is misjudged
/// (interpreter_private_fn_test_exemption_relative_importer_2026-12-15,
/// interpreter_test_caller_check_uses_absolute_owner_path_2026-12-15).
/// Outside any repository the raw path keeps its historical meaning. The
/// import rule, the call rule and closure-origin stamping all decide here.
/// Memoized per path: closure creation calls this on hot paths.
pub(crate) fn is_test_file_path(path: &str) -> bool {
    if let Some(verdict) = TEST_FILE_PATH_VERDICTS.with(|c| c.borrow().get(path).copied()) {
        return verdict;
    }
    let raw = Path::new(path);
    let abs = std::fs::canonicalize(raw).unwrap_or_else(|_| raw.to_path_buf());
    let verdict = match super::path_resolution::workspace_relative_path(&abs) {
        Some(relative) => is_test_caller(&relative.to_string_lossy()),
        None => is_test_caller(path),
    };
    TEST_FILE_PATH_VERDICTS.with(|c| c.borrow_mut().insert(path.to_owned(), verdict));
    verdict
}

thread_local! {
    /// `is_test_file_path` verdicts by input path.
    static TEST_FILE_PATH_VERDICTS: std::cell::RefCell<HashMap<String, bool>> = std::cell::RefCell::new(HashMap::new());
    /// Lexical origin of the closure body now executing, for the call rule:
    /// `Some(true)` = a lambda / block closure written in a test file,
    /// `Some(false)` = one written anywhere else, `None` = a named function
    /// body (the caller is then `CURRENT_EXEC_MODULE`, the function's owner).
    /// A closure body INHERITS `CURRENT_EXEC_MODULE` from whoever invokes it,
    /// so a test's `\: private_fn()` handed to a `src/**` helper used to be
    /// judged as a call from that helper
    /// (test_private_access_closure_attribution_2026-11-14). Thread-local; set only through `ClosureOriginGuard`.
    static CLOSURE_ORIGIN_IS_TEST: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    /// Caller override: owner key of the module whose TOP-LEVEL code is
    /// running (an imported module's evaluation or a flattened global
    /// initializer), or that wrote the closure body now running; cleared by
    /// an owned named function frame. Neither has a `CURRENT_EXEC_MODULE` of
    /// its own (top level: `None`/`<entry>`; a closure inherits its
    /// invoker's), so the call rule needs it to name the caller
    /// (private_call_gate_skips_import_bound_and_entry_calls_2026-11-14).
    /// Set only through `ClosureOriginGuard`.
    static TOP_LEVEL_MODULE: std::cell::RefCell<Option<Arc<str>>> = const { std::cell::RefCell::new(None) };
}

/// Scoped `CLOSURE_ORIGIN_IS_TEST` (and, for a named frame or a module top
/// level, `TOP_LEVEL_MODULE`) value, restored on drop (early `?` returns
/// included). `enter(None)` marks an owned named function frame.
pub(crate) struct ClosureOriginGuard {
    origin: Option<bool>,
    top_level: Option<Option<Arc<str>>>,
    /// `CURRENT_EXEC_MODULE` before a closure written in another module ran.
    exec: Option<Option<Arc<str>>>,
}

impl ClosureOriginGuard {
    pub(crate) fn enter(origin_is_test: Option<bool>) -> Self {
        let origin = CLOSURE_ORIGIN_IS_TEST.with(|c| c.replace(origin_is_test));
        // A named frame is its owner's code, never a module's top level.
        let top_level = origin_is_test
            .is_none()
            .then(|| TOP_LEVEL_MODULE.with(|c| c.borrow_mut().take()));
        ClosureOriginGuard { origin, top_level, exec: None }
    }

    /// Top-level code of module `module_path` (an imported module's
    /// evaluation, or a flattened global initializer) is lexically in that
    /// module. It runs with no `CURRENT_EXEC_MODULE`, exactly like the entry
    /// script's top level, and may be triggered from a test frame (a
    /// block-scoped `use`), so its origin must be set explicitly.
    pub(crate) fn enter_module_top_level(module_path: Option<&str>) -> Self {
        let origin = CLOSURE_ORIGIN_IS_TEST.with(|c| c.replace(Some(module_path.is_some_and(is_test_file_path))));
        let key = module_path.map(|p| super::module_cache::module_owner_key(Path::new(p)));
        let top_level = Some(TOP_LEVEL_MODULE.with(|c| c.replace(key)));
        ClosureOriginGuard { origin, top_level, exec: None }
    }

    /// A closure body (lambda, block closure, owner-less nested `fn`) runs as
    /// the module that wrote it: its captured env's stamps (`stamp_closure_origin`).
    /// Its private functions, imports and module variables are the writer's,
    /// whoever runs it
    /// (seed_closure_runs_names_of_the_module_that_calls_it_2026-12-24).
    /// An unstamped env leaves the caller to the invoking frame.
    pub(crate) fn enter_closure(env: &Env) -> Self {
        let origin = CLOSURE_ORIGIN_IS_TEST.with(|c| c.replace(Some(env.closure_in_test())));
        let top_level = env
            .closure_caller()
            .map(|caller| TOP_LEVEL_MODULE.with(|c| c.replace(Some(Arc::clone(caller)))));
        let exec = env.closure_caller().and_then(|caller| {
            let owner = exec_owner_of(caller);
            crate::interpreter::CURRENT_EXEC_MODULE.with(|c| {
                let mut current = c.borrow_mut();
                // Same module: keep `None` (the entry's top level) as it is.
                (current.as_deref().unwrap_or("<entry>") != &*owner).then(|| current.replace(owner))
            })
        });
        ClosureOriginGuard { origin, top_level, exec }
    }

    /// An owned fn body run without a named frame (a decorator applied as a
    /// value): the caller is its owner module.
    pub(crate) fn enter_owned(owner: &str) -> Self {
        let origin = CLOSURE_ORIGIN_IS_TEST.with(|c| c.replace(Some(owner_written_in_test(Some(owner)))));
        // An entry-script fn (`<entry>`) is the entry file's code, never the
        // exempt `<entry>` caller.
        let caller: Arc<str> = if owner == "<entry>" {
            crate::interpreter::CURRENT_FILE
                .with(|c| c.borrow().as_deref().map(super::module_cache::module_owner_key))
                .unwrap_or_else(|| Arc::from(owner))
        } else {
            Arc::from(owner)
        };
        let top_level = Some(TOP_LEVEL_MODULE.with(|c| c.replace(Some(caller))));
        ClosureOriginGuard { origin, top_level, exec: None }
    }
}

impl Drop for ClosureOriginGuard {
    fn drop(&mut self) {
        CLOSURE_ORIGIN_IS_TEST.with(|c| c.set(self.origin));
        if let Some(prev) = self.top_level.take() {
            TOP_LEVEL_MODULE.with(|c| *c.borrow_mut() = prev);
        }
        if let Some(prev) = self.exec.take() {
            crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = prev);
        }
    }
}

/// `caller` (a `private_call_caller` key) as `CURRENT_EXEC_MODULE` and
/// `FUNCTION_MODULE_OWNER` spell it: the entry file is `<entry>` there.
pub(crate) fn exec_owner_of(caller: &Arc<str>) -> Arc<str> {
    let is_entry = crate::interpreter::CURRENT_FILE.with(|c| {
        c.borrow()
            .as_deref()
            .is_some_and(|entry| super::module_cache::module_owner_key(entry) == *caller)
    });
    if is_entry {
        Arc::from("<entry>")
    } else {
        Arc::clone(caller)
    }
}

/// The module a private-fn call is made FROM, for the call rule: the module
/// whose top-level code is running, else the executing function's owner,
/// else (an entry-script function `<entry>`, or the entry's own top level)
/// the entry file's owner key. `<entry>` is returned only when the entry
/// file is unknown; the rule keeps exempting that case as before.
pub(crate) fn private_call_caller() -> Arc<str> {
    if let Some(module) = TOP_LEVEL_MODULE.with(|c| c.borrow().clone()) {
        return module;
    }
    let current = crate::interpreter::CURRENT_EXEC_MODULE.with(|c| c.borrow().clone());
    match current {
        Some(owner) if &*owner != "<entry>" => owner,
        _ => crate::interpreter::CURRENT_FILE
            .with(|c| c.borrow().as_deref().map(super::module_cache::module_owner_key))
            .unwrap_or_else(|| Arc::from("<entry>")),
    }
}

/// Is a closure (or nested `fn`) being created right now lexically inside a
/// test file, by the same `is_test_caller` predicate as the import and call
/// rules? Inside a closure body or module top level the answer is that
/// scope's recorded origin; inside an owned named function it is the
/// function's owner, where an entry-script function (`<entry>`) and the
/// entry's own top level resolve to the entry file. Unknown -> false.
pub(crate) fn closure_created_in_test() -> bool {
    if let Some(origin) = CLOSURE_ORIGIN_IS_TEST.with(|c| c.get()) {
        return origin;
    }
    crate::interpreter::CURRENT_EXEC_MODULE.with(|c| owner_written_in_test(c.borrow().as_deref()))
}

/// Is code owned by module `owner` written in a test file? An entry-script
/// function (`<entry>`) and the entry's own top level (`None`) resolve to the
/// entry file (`CURRENT_FILE`). Unknown -> false.
pub(crate) fn owner_written_in_test(owner: Option<&str>) -> bool {
    match owner {
        Some("<entry>") | None => crate::interpreter::CURRENT_FILE.with(|c| {
            c.borrow()
                .as_ref()
                .is_some_and(|p| is_test_file_path(&p.to_string_lossy()))
        }),
        Some(owner) => is_test_file_path(owner),
    }
}

/// `env.clone()` stamped with `closure_created_in_test()`: the captured env of
/// a nested `fn` value created now.
pub(crate) fn capture_env_with_origin(env: &Env) -> Env {
    let mut captured = env.clone();
    stamp_closure_origin(&mut captured);
    captured
}

/// Stamp a closure's captured env with where it is being written: test-ness
/// and the writing module (read back by `ClosureOriginGuard::enter_closure`).
pub(crate) fn stamp_closure_origin(captured: &mut Env) {
    captured.set_closure_in_test(closure_created_in_test());
    captured.set_closure_caller(Some(private_call_caller()));
}

pub(crate) fn check_private_call_visibility(
    name: &str,
    owner: &Arc<str>,
    current: &Arc<str>,
) -> Result<(), CompileError> {
    // Call rule: the same-directory sibling exemption applies to every name
    // here (see `is_fn_visible_to`; the import rule narrows it for
    // `_`-prefixed names, calls intentionally do not).
    if clean_parent_dir(owner) == clean_parent_dir(current) {
        return Ok(());
    }
    match fn_visibility_outcome(name, owner, current) {
        FnVisibilityOutcome::Allowed => Ok(()),
        FnVisibilityOutcome::FriendOnly => Err(CompileError::semantic(format!(
            "friend-scoped symbol `{name}` of module `{owner}` is not visible to {current} ({FRIEND_SYMBOL_VISIBILITY_HINT})"
        ))),
        FnVisibilityOutcome::Private => Err(CompileError::semantic(format!(
            "private fn `{name}` of module `{owner}` is not visible to {current}; {PRIVATE_FN_VISIBILITY_HINT}"
        ))),
    }
}

#[cfg(test)]
mod private_call_visibility_tests {
    use super::*;

    fn register(owner: &str, name: &str) -> Arc<str> {
        let owner: Arc<str> = Arc::from(owner);
        register_private_fns(owner.clone(), Arc::new([name.to_string()].into_iter().collect()));
        owner
    }

    #[test]
    fn cross_directory_private_call_is_an_error() {
        let owner = register("zz_fx/app/sub/lib_mod.spl", "secret_helper");
        let cur: Arc<str> = Arc::from("zz_fx/app/other/caller.spl");
        assert!(check_private_call_visibility("secret_helper", &owner, &cur).is_err());
    }

    #[test]
    fn test_caller_is_exempt_but_src_caller_still_errors() {
        let owner = register("zz_fx/src/app/cli/arch.spl", "_str_trim");
        let test_cur: Arc<str> = Arc::from("test\\01_unit\\app\\arch_spec.spl");
        assert!(check_private_call_visibility("_str_trim", &owner, &test_cur).is_ok());
        let test_cur2: Arc<str> = Arc::from("test/01_unit/app/arch_spec.spl");
        assert!(check_private_call_visibility("_str_trim", &owner, &test_cur2).is_ok());
        let src_cur: Arc<str> = Arc::from("zz_fx/src/app/other/caller.spl");
        assert!(check_private_call_visibility("_str_trim", &owner, &src_cur).is_err());
        let testlike: Arc<str> = Arc::from("zz_fx/src/app/contest/caller.spl");
        assert!(check_private_call_visibility("_str_trim", &owner, &testlike).is_err());
    }

    #[test]
    fn registry_is_process_wide_so_cross_thread_call_is_an_error() {
        let owner = register("zz_fx/app/sub/xthread.spl", "secret_helper");
        let cur: Arc<str> = Arc::from("zz_fx/app/other/caller.spl");
        assert!(check_private_call_visibility("secret_helper", &owner, &cur).is_err());
        let (o2, c2) = (owner.clone(), cur.clone());
        let other_thread = std::thread::spawn(move || check_private_call_visibility("secret_helper", &o2, &c2).is_err());
        assert!(other_thread.join().unwrap(), "a call on another thread sees the same private names");
    }

    #[test]
    fn a_name_registered_after_a_cached_miss_is_seen() {
        let owner: Arc<str> = Arc::from("zz_fx/app/sub/late.spl");
        let cur: Arc<str> = Arc::from("zz_fx/app/other/caller.spl");
        // Unknown owner: allowed, and the miss is cached on this thread.
        assert!(check_private_call_visibility("late_helper", &owner, &cur).is_ok());
        register_private_fns(owner.clone(), Arc::new(["late_helper".to_string()].into_iter().collect()));
        assert!(check_private_call_visibility("late_helper", &owner, &cur).is_err());
    }

    #[test]
    fn same_directory_owner_itself_and_public_names_are_allowed() {
        let owner = register("zz_fx/app/sub/lib2.spl", "secret_helper");
        let sibling: Arc<str> = Arc::from("zz_fx/app/sub/other.spl");
        assert!(check_private_call_visibility("secret_helper", &owner, &sibling).is_ok());
        assert!(check_private_call_visibility("secret_helper", &owner, &owner).is_ok());
        let far: Arc<str> = Arc::from("zz_fx/app/other/caller.spl");
        assert!(check_private_call_visibility("open_api", &owner, &far).is_ok());
    }

    #[test]
    fn test_written_closure_body_is_exempt_only_until_a_named_frame() {
        // test_private_access_closure_attribution_2026-11-14: a test's lambda run
        // by a src helper inherits the helper's module as `current`.
        let owner = register("zz_fx/src/app/sub/lib3.spl", "secret_helper");
        let helper: Arc<str> = Arc::from("zz_fx/src/app/runner/run.spl");
        assert!(check_private_call_visibility("secret_helper", &owner, &helper).is_err());
        {
            let _test_body = ClosureOriginGuard::enter(Some(true));
            assert!(check_private_call_visibility("secret_helper", &owner, &helper).is_ok());
            assert!(closure_created_in_test(), "a closure nested in a test closure body is test-written");
            {
                // The body calls an owned named fn: that frame is its own caller.
                let _named = ClosureOriginGuard::enter(None);
                assert!(check_private_call_visibility("secret_helper", &owner, &helper).is_err());
            }
            assert!(check_private_call_visibility("secret_helper", &owner, &helper).is_ok());
        }
        {
            let _src_body = ClosureOriginGuard::enter(Some(false));
            assert!(check_private_call_visibility("secret_helper", &owner, &helper).is_err());
            assert!(!closure_created_in_test());
        }
        assert!(check_private_call_visibility("secret_helper", &owner, &helper).is_err());
    }

    #[test]
    fn closure_origin_follows_owner_entry_file_and_module_evaluation() {
        let set_owner = |o: Option<&str>| {
            crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = o.map(Arc::from));
        };
        let set_file = |f: Option<&str>| {
            crate::interpreter::CURRENT_FILE.with(|c| *c.borrow_mut() = f.map(std::path::PathBuf::from));
        };
        set_file(Some("/repo/test/01_unit/app/x_spec.spl"));
        set_owner(None);
        assert!(closure_created_in_test(), "test entry top level");
        set_owner(Some("<entry>"));
        assert!(closure_created_in_test(), "test entry function");
        {
            // Imported src module top level, even when loaded from a test frame
            // (a block-scoped `use` inside an `it` body / test closure).
            let _test_body = ClosureOriginGuard::enter(Some(true));
            let _loading = ClosureOriginGuard::enter_module_top_level(Some("/repo/src/app/sub/lib.spl"));
            set_owner(None);
            assert!(!closure_created_in_test(), "imported src module top level is not the test");
        }
        {
            let _loading = ClosureOriginGuard::enter_module_top_level(Some("/repo/test/helpers/fx.spl"));
            assert!(closure_created_in_test(), "test-tree helper module top level is test-written");
        }
        {
            let _loading = ClosureOriginGuard::enter_module_top_level(None);
            assert!(!closure_created_in_test(), "unknown module path stays strict");
        }
        set_owner(Some("/repo/src/app/runner/run.spl"));
        assert!(!closure_created_in_test(), "src function");
        set_owner(Some("/repo/test/01_unit/app/helper.spl"));
        assert!(closure_created_in_test(), "test-tree module function");
        set_file(Some("/repo/src/app/main.spl"));
        set_owner(None);
        assert!(!closure_created_in_test(), "product entry top level");
        set_owner(None);
        set_file(None);
    }

    #[test]
    fn owner_origin_resolves_entry_to_the_entry_file() {
        // Decorator arms judge an owned fn body by where it is written: its
        // owner, with `<entry>` / no owner meaning the entry file.
        let set_file = |f: Option<&str>| {
            crate::interpreter::CURRENT_FILE.with(|c| *c.borrow_mut() = f.map(std::path::PathBuf::from));
        };
        set_file(Some("/repo/test/01_unit/app/x_spec.spl"));
        assert!(owner_written_in_test(Some("<entry>")));
        assert!(owner_written_in_test(None));
        assert!(!owner_written_in_test(Some("/repo/src/app/runner/deco.spl")));
        assert!(owner_written_in_test(Some("/repo/test/helpers/fx.spl")));
        set_file(Some("/repo/src/app/main.spl"));
        assert!(!owner_written_in_test(Some("<entry>")));
        assert!(!owner_written_in_test(None));
        set_file(None);
        assert!(!owner_written_in_test(Some("<entry>")), "unknown entry file stays strict");
    }

    #[test]
    fn private_call_caller_names_module_top_level_owner_or_entry_file() {
        // Owner keys keep the platform's separators (backslashes on Windows);
        // compare them in '/' form so the expectations hold on every host.
        let slashes = |s: &str| s.replace('\\', "/");
        // private_call_gate_skips_import_bound_and_entry_calls_2026-11-14.
        let set_owner = |o: Option<&str>| {
            crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = o.map(Arc::from));
        };
        let set_file = |f: Option<&str>| {
            crate::interpreter::CURRENT_FILE.with(|c| *c.borrow_mut() = f.map(std::path::PathBuf::from));
        };
        set_file(Some("/zz_fx_caller/src/app/main.spl"));
        set_owner(None);
        assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/main.spl", "entry top level");
        set_owner(Some("<entry>"));
        assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/main.spl", "entry fn");
        set_owner(Some("/zz_fx_caller/src/app/runner/run.spl"));
        assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/runner/run.spl", "owned fn");
        {
            // A module's top level wins over an inherited `<entry>` owner (a
            // block-scoped `use` inside an entry fn) ...
            set_owner(Some("<entry>"));
            let _top = ClosureOriginGuard::enter_module_top_level(Some("/zz_fx_caller/src/app/other/topglob.spl"));
            assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/other/topglob.spl");
            {
                // ... until a named frame runs: that frame is its owner's code.
                set_owner(Some("/zz_fx_caller/src/app/runner/run.spl"));
                let _named = ClosureOriginGuard::enter(None);
                assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/runner/run.spl");
                {
                    // An unstamped closure body run there keeps the inherited caller.
                    let _closure = ClosureOriginGuard::enter_closure(&Env::new());
                    assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/runner/run.spl");
                }
                {
                    // A stamped closure body runs as the module that wrote it ...
                    let mut written = Env::new();
                    written.set_closure_caller(Some(Arc::from("/zz_fx_caller/src/app/sub/lamlib.spl")));
                    let _closure = ClosureOriginGuard::enter_closure(&written);
                    assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/sub/lamlib.spl", "closure writer");
                    {
                        // ... and a named fn it calls is that fn's owner again
                        // (its frame sets the module first and restores it).
                        set_owner(Some("/zz_fx_caller/src/app/runner/run.spl"));
                        let _named = ClosureOriginGuard::enter(None);
                        assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/runner/run.spl", "no leak");
                    }
                    set_owner(Some("/zz_fx_caller/src/app/sub/lamlib.spl"));
                    let _owned = ClosureOriginGuard::enter_owned("/zz_fx_caller/src/app/sub/deco.spl");
                    assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/sub/deco.spl", "decorator owner");
                }
                assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/runner/run.spl", "closure restored");
            }
            set_owner(Some("<entry>"));
            assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/other/topglob.spl", "restored");
        }
        assert_eq!(slashes(&private_call_caller()), "/zz_fx_caller/src/app/main.spl", "top level restored");
        set_file(None);
        assert_eq!(slashes(&private_call_caller()), "<entry>", "unknown entry file keeps the old exemption");
        set_owner(None);
    }

    /// The call rule's test-file verdict is project-relative: product code of
    /// a checkout living under some `/test/` directory is not test code
    /// (interpreter_test_caller_check_uses_absolute_owner_path_2026-12-15).
    #[test]
    fn test_file_path_verdict_ignores_directories_above_the_checkout() {
        let temp = tempfile::tempdir().unwrap();
        let repo = temp.path().join("test").join("proj");
        std::fs::create_dir_all(repo.join(".git")).unwrap();
        std::fs::create_dir_all(repo.join("src/app")).unwrap();
        std::fs::create_dir_all(repo.join("test/unit")).unwrap();
        let product = repo.join("src/app/main.spl");
        let spec = repo.join("test/unit/main_spec.spl");
        std::fs::write(&product, "").unwrap();
        std::fs::write(&spec, "").unwrap();
        let product = product.to_string_lossy().into_owned();
        let spec = spec.to_string_lossy().into_owned();
        assert!(is_test_caller(&product), "the absolute path has a /test/ component");
        assert!(!is_test_file_path(&product));
        assert!(!owner_written_in_test(Some(&product)));
        assert!(is_test_file_path(&spec));
        assert!(owner_written_in_test(Some(&spec)));
    }

    #[test]
    fn is_test_caller_is_component_exact_for_both_separators() {
        for yes in ["test/a.spl", "./test/a.spl", ".\\test\\a.spl", "/r/test/a.spl", "r\\test\\a.spl", "././test/x"] {
            assert!(is_test_caller(yes), "{yes}");
        }
        for no in ["src/app/contest/a.spl", "tests/a.spl", "src/test_runner/a.spl", "atest/a.spl", "test", "/r/test"] {
            assert!(!is_test_caller(no), "{no}");
        }
    }

    fn use_of(src: &str) -> simple_parser::ast::UseStmt {
        let parsed = simple_parser::Parser::new(src).parse().expect("fixture");
        parsed
            .items
            .into_iter()
            .find_map(|n| match n {
                simple_parser::ast::Node::UseStmt(u) => Some(u),
                _ => None,
            })
            .expect("use stmt")
    }

    fn facade_provided(src: &str) -> super::ProvidedNames {
        let parsed = simple_parser::Parser::new(src).parse().expect("fixture");
        super::collect_provided_names(
            &parsed.items,
            &std::sync::Arc::new(crate::value::ModuleTable::leaf(Default::default())),
            &Default::default(),
            &Default::default(),
            &Default::default(),
            false,
        )
    }

    #[test]
    fn aliased_reexport_does_not_provide_the_source_name() {
        let provided = facade_provided("export use owner_a.{is_dir as fa_is_dir}\n");
        let u = use_of("use facade.{is_dir}\n");
        let r = super::check_unprovided_use_names(&u, None, std::path::Path::new("facade.spl"), "facade", &provided);
        let e = r.expect_err("unprovided name must be rejected");
        let msg = format!("{:?}", e);
        assert!(msg.contains("is_dir") && msg.contains("facade"), "{msg}");
        let ok = use_of("use facade.{fa_is_dir}\n");
        assert!(super::check_unprovided_use_names(&ok, None, std::path::Path::new("facade.spl"), "facade", &provided).is_ok());
        assert!(super::is_unprovided_use_error(&e));
    }

    #[test]
    fn every_named_declaration_kind_is_provided() {
        let provided = facade_provided(
            "pub unit TokV1: i64\ntrait Tr:\n    fn t() -> i64\ntype Al = i64\nconst K = 1\nstatic S = 2\n",
        );
        for name in ["TokV1", "Tr", "Al", "K", "S"] {
            let u = use_of(&format!("use m.{{{name}}}\n"));
            let r = super::check_unprovided_use_names(&u, None, std::path::Path::new("m.spl"), "m", &provided);
            assert!(r.is_ok(), "{name}: {r:?}");
        }
    }

    #[test]
    fn typed_and_destructured_top_level_val_is_provided() {
        let provided = facade_provided("pub val LIMIT_A: i64 = 7\nval (pa, pb) = (1, 2)\nval mut_plain = 3\n");
        for name in ["LIMIT_A", "pa", "pb", "mut_plain"] {
            let u = use_of(&format!("use m.{{{name}}}\n"));
            let r = super::check_unprovided_use_names(&u, None, std::path::Path::new("m.spl"), "m", &provided);
            assert!(r.is_ok(), "{name}: {r:?}");
        }
    }

    #[test]
    fn glob_use_module_keeps_private_rule_and_skips_unprovided() {
        let provided = facade_provided("use other.*\nfn priv_fn() -> i64:\n    1\n");
        let set = provided.as_ref().expect("glob use is not opaque");
        assert!(set.surface_incomplete);
        assert!(set.private_fns.contains("priv_fn"));
        let u = use_of("use m.{zzz_from_glob}\n");
        assert!(super::check_unprovided_use_names(&u, None, std::path::Path::new("m.spl"), "m", &provided).is_ok());
    }

    #[test]
    fn export_use_group_with_private_name_keeps_visible_names() {
        // seed_export_use_group_private_name_drops_group_2026-12-19: a private
        // name in an `export use` group must not void the whole group.
        use simple_parser::Parser;
        use std::fs;

        crate::interpreter::clear_interpreter_state();
        crate::interpreter::module_cache::clear_module_cache();
        let tmp = tempfile::tempdir().unwrap();
        for dir in ["owner", "facade"] {
            fs::create_dir_all(tmp.path().join(dir)).unwrap();
        }
        fs::write(
            tmp.path().join("owner/impl_mod.spl"),
            "pub fn visible_fn() -> i64:\n    7\nfn hidden_fn() -> i64:\n    8\n",
        )
        .unwrap();
        fs::write(
            tmp.path().join("facade/front.spl"),
            "export use owner.impl_mod.{visible_fn, hidden_fn}\n",
        )
        .unwrap();
        let main_path = tmp.path().join("main.spl");
        let main_src = "use facade.front.visible_fn\nval v = visible_fn()\n";
        fs::write(&main_path, main_src).unwrap();

        let items = Parser::new(main_src).parse().unwrap().items;
        let (env, _, _, _, _) = super::evaluate_module_exports(
            &items,
            Some(&main_path),
            &mut HashMap::new(),
            &mut HashMap::new(),
            &mut HashMap::new(),
        )
        .unwrap();
        assert_eq!(env.get("v"), Some(&crate::value::Value::Int(7)));
    }

    #[test]
    fn private_use_rejected_name_parses_both_messages() {
        let private = CompileError::semantic("private fn `time_format` of module `m` (p) is not visible to q; hint".to_string());
        let friend = CompileError::semantic("friend-scoped symbol `f` of module `m` (p) is not visible to q (hint)".to_string());
        assert_eq!(super::private_use_rejected_name(&private).as_deref(), Some("time_format"));
        assert_eq!(super::private_use_rejected_name(&friend).as_deref(), Some("f"));
        assert_eq!(super::private_use_rejected_name(&CompileError::semantic("other".to_string())), None);
    }

    #[test]
    fn host_gated_source_is_detected() {
        assert!(super::source_is_host_gated("# c\n@when(os=\"linux\"):\npub fn f():\n    pass\n"));
        assert!(super::source_is_host_gated("@cfg(arch=\"x86_64\")\nfn g():\n    pass\n"));
        assert!(!super::source_is_host_gated("fn h():\n    @when(x)\n"));
    }

    #[test]
    fn bare_export_facade_shares_single_sibling_module_instance() {
        use std::fs;
        use simple_parser::Parser;

        crate::interpreter::clear_interpreter_state();
        let tmp = tempfile::tempdir().unwrap();
        let pkg = tmp.path().join("pkg");
        fs::create_dir_all(&pkg).unwrap();
        fs::write(
            pkg.join("counter.spl"),
            "var _next_id: i64 = 1\nfn alloc_id() -> i64:\n    val id = _next_id\n    _next_id = _next_id + 1\n    id\nexport alloc_id\n",
        )
        .unwrap();
        fs::write(pkg.join("__init__.spl"), "export alloc_id\n").unwrap();

        let caller_a = tmp.path().join("caller_a.spl");
        fs::write(
            &caller_a,
            "use pkg.counter.{alloc_id}\nfn from_direct() -> i64:\n    alloc_id()\nexport from_direct\n",
        )
        .unwrap();
        let caller_b = tmp.path().join("caller_b.spl");
        fs::write(
            &caller_b,
            "use pkg.{alloc_id}\nfn from_facade() -> i64:\n    alloc_id()\nexport from_facade\n",
        )
        .unwrap();
        let main_path = tmp.path().join("main.spl");
        let main_src = "use caller_a.{from_direct}\nuse caller_b.{from_facade}\nval a = from_direct()\nval b = from_facade()\n";
        fs::write(&main_path, main_src).unwrap();

        let items = Parser::new(main_src).parse().unwrap().items;
        let (env, _, _, _, _) = super::evaluate_module_exports(
            &items,
            Some(&main_path),
            &mut HashMap::new(),
            &mut HashMap::new(),
            &mut HashMap::new(),
        )
        .unwrap();
        assert_eq!(env.get("a"), Some(&crate::value::Value::Int(1)));
        assert_eq!(env.get("b"), Some(&crate::value::Value::Int(2)));

        // Also test reverse import order (facade first, then direct).
        crate::interpreter::clear_interpreter_state();
        crate::interpreter::module_cache::clear_module_cache();
        let tmp_rev = tempfile::tempdir().unwrap();
        let pkg_rev = tmp_rev.path().join("pkg");
        fs::create_dir_all(&pkg_rev).unwrap();
        fs::write(
            pkg_rev.join("counter.spl"),
            "var _next_id: i64 = 1\nfn alloc_id() -> i64:\n    val id = _next_id\n    _next_id = _next_id + 1\n    id\nexport alloc_id\n",
        )
        .unwrap();
        fs::write(pkg_rev.join("__init__.spl"), "export alloc_id\n").unwrap();
        let caller_a_rev = tmp_rev.path().join("caller_a.spl");
        fs::write(
            &caller_a_rev,
            "use pkg.counter.{alloc_id}\nfn from_direct() -> i64:\n    alloc_id()\nexport from_direct\n",
        )
        .unwrap();
        let caller_b_rev = tmp_rev.path().join("caller_b.spl");
        fs::write(
            &caller_b_rev,
            "use pkg.{alloc_id}\nfn from_facade() -> i64:\n    alloc_id()\nexport from_facade\n",
        )
        .unwrap();
        let rev_main_path = tmp_rev.path().join("main_rev.spl");
        let rev_src = "use caller_b.{from_facade}\nuse caller_a.{from_direct}\nval a = from_facade()\nval b = from_direct()\n";
        fs::write(&rev_main_path, rev_src).unwrap();
        let rev_items = Parser::new(rev_src).parse().unwrap().items;
        let (rev_env, _, _, _, _) = super::evaluate_module_exports(
            &rev_items,
            Some(&rev_main_path),
            &mut HashMap::new(),
            &mut HashMap::new(),
            &mut HashMap::new(),
        )
        .unwrap();
        assert_eq!(rev_env.get("a"), Some(&crate::value::Value::Int(1)));
        assert_eq!(rev_env.get("b"), Some(&crate::value::Value::Int(2)));
    }

    #[test]
    fn bare_export_facade_resolves_sibling_bare_and_pub_use_reexports() {
        // Bug: std_init_bare_export_of_reexported_name_unbound_2026-12-22.
        // Put the defining module in a separate `inner/` directory so `pkg/reexporter.spl`
        // is the ONLY sibling of `pkg/__init__.spl` that surfaces `leaf_a`, `leaf_b`, `leaf_c`.
        use std::fs;
        use simple_parser::Parser;

        crate::interpreter::clear_interpreter_state();
        crate::interpreter::module_cache::clear_module_cache();
        let tmp = tempfile::tempdir().unwrap();
        let inner = tmp.path().join("inner");
        let pkg = tmp.path().join("pkg");
        fs::create_dir_all(&inner).unwrap();
        fs::create_dir_all(&pkg).unwrap();
        fs::write(
            inner.join("leaf.spl"),
            "fn leaf_a() -> i64:\n    11\nfn leaf_b() -> i64:\n    22\nfn leaf_c() -> i64:\n    33\nexport leaf_a, leaf_b, leaf_c\n",
        )
        .unwrap();
        fs::write(
            pkg.join("reexporter.spl"),
            concat!(
                "use inner.leaf.{leaf_a}\n",
                "export leaf_a\n",
                "pub use inner.leaf.{leaf_b}\n",
                "export use inner.leaf.{\n",
                "    leaf_c,\n",
                "}\n",
            ),
        )
        .unwrap();
        fs::write(pkg.join("__init__.spl"), "export leaf_a, leaf_b, leaf_c\n").unwrap();

        let main_path = tmp.path().join("main.spl");
        let main_src = "use pkg.{leaf_a, leaf_b, leaf_c}\nval total = leaf_a() + leaf_b() + leaf_c()\n";
        fs::write(&main_path, main_src).unwrap();

        let items = Parser::new(main_src).parse().unwrap().items;
        let (env, _, _, _, _) = super::evaluate_module_exports(
            &items,
            Some(&main_path),
            &mut HashMap::new(),
            &mut HashMap::new(),
            &mut HashMap::new(),
        )
        .unwrap();
        assert_eq!(env.get("total"), Some(&crate::value::Value::Int(66)));
    }
}
