//! File compilation pipeline: parse, lower, codegen, parallel/sequential dispatch.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Duration;

use rayon::prelude::*;
use simple_common::target::TargetCpu;
use simple_parser::ast::{Block, Expr, FunctionDef, Node, ReturnStmt, Type, Visibility};

use crate::codegen::common_backend::{enum_runtime_module_name_from_path, module_prefix_from_path};
use crate::codegen::Codegen;
use crate::hir::Lowerer;
use crate::hir::dynamic_module_initializer_name;
use crate::module_resolver::ModuleResolver;

use super::{effective_target, is_entry_file, safe_canonicalize, source_root_for_file, ModuleImports, NativeProjectBuilder};
use super::aggregate_layout::resolve_owner_has_vtable;
use super::imports::{build_suffix_index, build_use_map_with_glob_ambiguities};
use super::mangle::{mangle_mir, qualify_enum_runtime_names};
use super::module_global_init::inject_freestanding_module_global_init;

fn llvm_diagnostic_artifact_stem(file_path: &Path, source_root: &Path) -> String {
    let logical = module_prefix_from_path(file_path, source_root);
    logical
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
                ch
            } else {
                '_'
            }
        })
        .collect()
}

fn assign_native_dynamic_initializer_identity(hir: &mut crate::hir::HirModule, module_prefix: &str) {
    let empty_identity_name = dynamic_module_initializer_name("");
    let stable_name = dynamic_module_initializer_name(module_prefix);
    hir.name = Some(module_prefix.to_string());
    for function in &mut hir.functions {
        if function.name == "__module_init_dynamic" || function.name == empty_identity_name {
            function.name = stable_name.clone();
            function.module_path = module_prefix.to_string();
        }
    }
}

#[cfg(test)]
mod dynamic_initializer_identity_tests {
    use super::*;

    #[test]
    fn empty_path_modules_receive_distinct_stable_native_identities() {
        let mut first = crate::hir::HirModule::new();
        let mut second = crate::hir::HirModule::new();
        assign_native_dynamic_initializer_identity(&mut first, "src__alpha__one");
        assign_native_dynamic_initializer_identity(&mut second, "src__beta__two");

        assert_eq!(first.name.as_deref(), Some("src__alpha__one"));
        assert_eq!(second.name.as_deref(), Some("src__beta__two"));
        assert_ne!(
            dynamic_module_initializer_name(first.name.as_deref().unwrap()),
            dynamic_module_initializer_name(second.name.as_deref().unwrap())
        );
        let source = include_str!("compiler.rs");
        let production = source.split("#[cfg(test)]").next().expect("production source");
        assert!(production.contains("function.name == empty_identity_name"));
        assert!(production.contains("function.module_path = module_prefix.to_string()"));
    }
}

#[cfg(test)]
mod llvm_diagnostic_tests {
    use super::llvm_diagnostic_artifact_stem;
    use std::path::Path;

    #[test]
    fn artifact_stem_is_stable_and_path_safe() {
        let stem = llvm_diagnostic_artifact_stem(
            Path::new("/repo/src/lib/nogc_async_mut/env/paths.spl"),
            Path::new("/repo/src/lib"),
        );
        assert_eq!(stem, "nogc_async_mut__env__paths");
        assert!(!stem.contains('/'));
        assert!(!stem.contains('.'));
    }
}

#[cfg(feature = "llvm")]
fn persist_llvm_codegen_failure(
    llvm: &crate::codegen::llvm::LlvmBackend,
    mir: &crate::mir::MirModule,
    file_path: &Path,
    source_root: &Path,
    error: &crate::error::CompileError,
) -> Result<PathBuf, String> {
    let raw_dir = std::env::var_os("SIMPLE_LLVM_DIAGNOSTIC_DIR")
        .filter(|value| !value.is_empty())
        .ok_or_else(|| "SIMPLE_LLVM_DIAGNOSTIC_DIR is not set".to_string())?;
    let output_dir = PathBuf::from(raw_dir);
    std::fs::create_dir_all(&output_dir)
        .map_err(|e| format!("create LLVM diagnostic directory {}: {e}", output_dir.display()))?;

    let stem = llvm_diagnostic_artifact_stem(file_path, source_root);
    let ll_path = output_dir.join(format!("{stem}.partial.ll"));
    let bitcode_path = output_dir.join(format!("{stem}.partial.bc"));
    let mir_path = output_dir.join(format!("{stem}.mir.txt"));
    let error_path = output_dir.join(format!("{stem}.error.txt"));

    let ir = llvm
        .get_ir()
        .map_err(|e| format!("render partial LLVM IR for {}: {e}", file_path.display()))?;
    std::fs::write(&ll_path, ir).map_err(|e| format!("write partial LLVM IR {}: {e}", ll_path.display()))?;
    llvm.write_bitcode_to_path(&bitcode_path)
        .map_err(|e| format!("write partial LLVM bitcode {}: {e}", bitcode_path.display()))?;
    std::fs::write(&mir_path, format!("{mir:#?}\n"))
        .map_err(|e| format!("write MIR diagnostic {}: {e}", mir_path.display()))?;
    std::fs::write(
        &error_path,
        format!(
            "source={}\nmodule={}\nerror={}\nllvm_ir={}\nllvm_bitcode={}\nmir={}\n",
            file_path.display(),
            module_prefix_from_path(file_path, source_root),
            error,
            ll_path.display(),
            bitcode_path.display(),
            mir_path.display()
        ),
    )
    .map_err(|e| format!("write LLVM diagnostic receipt {}: {e}", error_path.display()))?;

    eprintln!(
        "[llvm-diagnostic] codegen failed; partial_ir={} partial_bitcode={} mir={} error={}",
        ll_path.display(),
        bitcode_path.display(),
        mir_path.display(),
        error_path.display()
    );
    Ok(ll_path)
}

#[cfg(feature = "llvm")]
fn persist_llvm_codegen_success(
    llvm: &crate::codegen::llvm::LlvmBackend,
    mir: &crate::mir::MirModule,
    file_path: &Path,
    source_root: &Path,
) -> Result<(), String> {
    if std::env::var("SIMPLE_LLVM_DIAGNOSTIC_MODE").as_deref() != Ok("all") {
        return Ok(());
    }
    let raw_dir = std::env::var_os("SIMPLE_LLVM_DIAGNOSTIC_DIR")
        .filter(|value| !value.is_empty())
        .ok_or_else(|| "SIMPLE_LLVM_DIAGNOSTIC_DIR is not set".to_string())?;
    let output_dir = PathBuf::from(raw_dir);
    std::fs::create_dir_all(&output_dir)
        .map_err(|e| format!("create LLVM diagnostic directory {}: {e}", output_dir.display()))?;

    let stem = llvm_diagnostic_artifact_stem(file_path, source_root);
    let ll_path = output_dir.join(format!("{stem}.ll"));
    let bitcode_path = output_dir.join(format!("{stem}.bc"));
    let mir_path = output_dir.join(format!("{stem}.mir.txt"));
    let ir = llvm
        .get_ir()
        .map_err(|e| format!("render LLVM IR for {}: {e}", file_path.display()))?;
    std::fs::write(&ll_path, ir).map_err(|e| format!("write LLVM IR {}: {e}", ll_path.display()))?;
    llvm.write_bitcode_to_path(&bitcode_path)
        .map_err(|e| format!("write LLVM bitcode {}: {e}", bitcode_path.display()))?;
    std::fs::write(&mir_path, format!("{mir:#?}\n"))
        .map_err(|e| format!("write MIR diagnostic {}: {e}", mir_path.display()))?;
    eprintln!(
        "[llvm-diagnostic] module={} llvm_ir={} llvm_bitcode={} mir={}",
        module_prefix_from_path(file_path, source_root),
        ll_path.display(),
        bitcode_path.display(),
        mir_path.display()
    );
    Ok(())
}

pub(super) fn persist_compiled_object(cache_path: &Path, object: &[u8]) -> Result<(), String> {
    let parent = cache_path
        .parent()
        .ok_or_else(|| format!("cache object has no parent: {}", cache_path.display()))?;
    let mut temp = tempfile::NamedTempFile::new_in(parent).map_err(|e| format!("create cache temp: {e}"))?;
    temp.write_all(object).map_err(|e| format!("write cache temp: {e}"))?;
    match temp.persist(cache_path) {
        Ok(_) => Ok(()),
        Err(e) => match std::fs::read(cache_path) {
            Ok(existing) if existing == object => Ok(()),
            _ => Err(format!("persist cache object: {}", e.error)),
        },
    }
}

pub(super) fn persist_compiled_object_best_effort(cache_path: &Path, object: &[u8], source_path: &Path) -> bool {
    match persist_compiled_object(cache_path, object) {
        Ok(()) => true,
        Err(error) => {
            eprintln!(
                "[native-incremental] cache write skipped for {}: {error}",
                source_path.display()
            );
            false
        }
    }
}

fn is_script_statement(node: &Node) -> bool {
    matches!(
        node,
        Node::Let(_)
            | Node::Const(_)
            | Node::Static(_)
            | Node::Assignment(_)
            | Node::Return(_)
            | Node::If(_)
            | Node::Match(_)
            | Node::For(_)
            | Node::While(_)
            | Node::Loop(_)
            | Node::Break(_)
            | Node::Continue(_)
            | Node::Context(_)
            | Node::With(_)
            | Node::Expression(_)
    )
}

fn has_explicit_main(items: &[Node]) -> bool {
    items
        .iter()
        .any(|item| matches!(item, Node::Function(func) if func.name == "main"))
}

fn native_build_cpu_for_target(target: simple_common::target::Target) -> TargetCpu {
    let preference = std::env::var("SIMPLE_NATIVE_CPU").ok();
    native_build_cpu_from_preference(target, preference.as_deref())
}

fn native_build_cpu_from_preference(target: simple_common::target::Target, preference: Option<&str>) -> TargetCpu {
    match preference {
        Some(raw) if !raw.trim().is_empty() => match raw.parse::<TargetCpu>() {
            Ok(TargetCpu::Default) | Err(_) => TargetCpu::portable_artifact_default_for_arch(target.arch),
            Ok(cpu) => cpu,
        },
        _ => TargetCpu::portable_artifact_default_for_arch(target.arch),
    }
}

#[cfg(test)]
#[test]
fn native_project_cpu_defaults_to_portable_and_preserves_explicit_tuning() {
    use simple_common::target::{Target, TargetArch, TargetOS};
    let x64 = Target::new(TargetArch::X86_64, TargetOS::Linux);
    let arm = Target::new(TargetArch::Aarch64, TargetOS::Linux);
    for preference in [None, Some(""), Some("default")] {
        assert_eq!(native_build_cpu_from_preference(x64, preference), TargetCpu::X86_64V1);
        assert_eq!(native_build_cpu_from_preference(arm, preference), TargetCpu::Default);
    }
    for (preference, expected) in [
        ("native", TargetCpu::Native),
        ("x86-64-v1", TargetCpu::X86_64V1),
        ("x86-64-v3", TargetCpu::X86_64V3),
        ("x86-64-v4", TargetCpu::X86_64V4),
    ] {
        assert_eq!(native_build_cpu_from_preference(x64, Some(preference)), expected);
    }
}

fn is_const_global_initializer(expr: &Expr) -> bool {
    fn is_numeric_const(expr: &Expr) -> bool {
        match expr {
            Expr::Integer(_) | Expr::TypedInteger(_, _) | Expr::Float(_) | Expr::TypedFloat(_, _) => true,
            Expr::Binary { left, right, .. } => is_numeric_const(left) && is_numeric_const(right),
            Expr::Unary { operand, .. } => is_numeric_const(operand),
            _ => false,
        }
    }
    match expr {
        Expr::Bool(_) | Expr::String(_) => true,
        Expr::FString { parts, .. } => {
            parts.is_empty() || (parts.len() == 1 && matches!(parts[0], simple_parser::ast::FStringPart::Literal(_)))
        }
        expr => is_numeric_const(expr),
    }
}

fn is_simple_name_pattern(pattern: &simple_parser::Pattern) -> bool {
    match pattern {
        simple_parser::Pattern::Identifier(_) | simple_parser::Pattern::MutIdentifier(_) => true,
        simple_parser::Pattern::Typed { pattern, .. } => is_simple_name_pattern(pattern),
        _ => false,
    }
}

/// `use m.{f as g}` import-binding marker emitted by flattening. It is module
/// metadata, not a statement: HIR alias resolution
/// (`Lowerer::collect_flattened_import_aliases`) scans only top-level items, so
/// burying it in a synthesized `main` left every alias unresolved
/// (`Undefined("undefined identifier: g")`) whenever the entry had no `fn main`.
/// Position-independent (it names importer, alias and source), unlike the
/// global-owner marker, which tags the declaration that follows it and so must
/// stay where it is. The whole-module namespace marker (`use a.b as m`) is the
/// same kind of metadata and must stay top-level for the same reason.
fn is_import_binding_marker(node: &Node) -> bool {
    matches!(node, Node::Const(decl)
        if decl.name.starts_with(crate::interpreter::FLATTEN_IMPORT_BINDING_MARKER_PREFIX)
            || decl.name.starts_with(crate::interpreter::FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX))
}

fn is_liftable_global_decl(node: &Node) -> bool {
    match node {
        Node::Const(decl) => is_const_global_initializer(&decl.value),
        Node::Static(decl) => is_const_global_initializer(&decl.value),
        Node::Let(decl) => {
            is_simple_name_pattern(&decl.pattern)
                && decl.value.as_ref().map(is_const_global_initializer).unwrap_or(false)
        }
        _ => false,
    }
}

/// Name declared by a module-level `val`/`var`/`const`/`static`, if it is a
/// plain single-name binding.
fn module_level_decl_name(node: &Node) -> Option<String> {
    match node {
        Node::Const(decl) => Some(decl.name.clone()),
        Node::Static(decl) => Some(decl.name.clone()),
        Node::Let(decl) if is_simple_name_pattern(&decl.pattern) => pattern_root_name(&decl.pattern),
        _ => None,
    }
}

fn pattern_root_name(pattern: &simple_parser::Pattern) -> Option<String> {
    match pattern {
        simple_parser::Pattern::Identifier(name) | simple_parser::Pattern::MutIdentifier(name) => Some(name.clone()),
        simple_parser::Pattern::Typed { pattern, .. } => pattern_root_name(pattern),
        _ => None,
    }
}

/// Free reads performed by top-level items that are NOT script statements --
/// i.e. by the functions (and class/impl methods) that end up as *siblings* of
/// the synthesized `main`, not inside it.
///
/// This is the whole reason the wrapper cannot simply bury every
/// runtime-initialized module-level binding in `main`'s body: once it is a
/// statement of `main` it is a LOCAL of `main`, and a sibling function that
/// reads the name has nothing to resolve against. Under `compile` that
/// surfaces as `Undefined("undefined identifier: X")`; under `native-build`
/// there is no error at all and the sibling reads an uninitialized global,
/// which is strictly worse. Bindings read only by the script body itself stay
/// where they are, so a script's statement order -- including the side effects
/// of a call initializer -- is untouched.
fn names_read_by_sibling_items(items: &[Node]) -> std::collections::HashSet<String> {
    use crate::hir::lower::expr::control::collect_identifiers_function;
    let mut identifiers = std::collections::HashSet::new();
    let mut bound: Vec<String> = Vec::new();
    for item in items {
        match item {
            Node::Function(f) => collect_identifiers_function(f, &mut bound, &mut identifiers),
            Node::Class(c) => {
                for m in &c.methods {
                    collect_identifiers_function(m, &mut bound, &mut identifiers);
                }
            }
            Node::Impl(i) => {
                for m in &i.methods {
                    collect_identifiers_function(m, &mut bound, &mut identifiers);
                }
            }
            _ => {}
        }
    }
    identifiers
}

pub(crate) fn wrap_entry_script_as_main(
    mut module: simple_parser::ast::Module,
    is_freestanding: bool,
) -> simple_parser::ast::Module {
    if has_explicit_main(&module.items) {
        return module;
    }

    // Computed over the ORIGINAL item list, before anything is moved.
    let sibling_reads = names_read_by_sibling_items(&module.items);

    let mut lifted = Vec::new();
    let mut script_body = Vec::new();
    for item in module.items {
        let is_module_level_decl = matches!(item, Node::Let(_) | Node::Const(_) | Node::Static(_));
        let is_read_by_sibling = is_module_level_decl
            && module_level_decl_name(&item)
                .map(|name| sibling_reads.contains(&name))
                .unwrap_or(false);
        if is_liftable_global_decl(&item)
            || is_read_by_sibling
            || (is_freestanding && is_module_level_decl)
            || is_import_binding_marker(&item)
        {
            lifted.push(item);
        } else if is_script_statement(&item) {
            script_body.push(item);
        } else {
            lifted.push(item);
        }
    }

    if script_body.is_empty() {
        return simple_parser::ast::Module {
            name: module.name,
            items: lifted,
        };
    }

    let body_span = simple_parser::token::Span::new(0, 0, 0, 0);
    script_body.push(Node::Return(ReturnStmt {
        span: body_span,
        value: Some(Expr::Integer(0)),
    }));

    let main_fn = FunctionDef {
        span: body_span,
        name: "main".to_string(),
        generic_params: Vec::new(),
        params: Vec::new(),
        return_type: Some(Type::Simple("i64".to_string())),
        where_clause: Vec::new(),
        body: Block {
            span: body_span,
            statements: script_body,
        },
        visibility: Visibility::Private,
        effects: Vec::new(),
        decorators: Vec::new(),
        attributes: Vec::new(),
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
        type_bindings: std::collections::HashMap::new(),
    };
    lifted.push(Node::Function(main_fn));
    simple_parser::ast::Module {
        name: module.name,
        items: lifted,
    }
}

pub(crate) fn native_hir_resolver_roots(project_root: &Path, source_dirs: &[PathBuf]) -> Vec<PathBuf> {
    let mut roots: Vec<PathBuf> = Vec::new();
    for dir in source_dirs {
        let canonical = safe_canonicalize(dir);
        if !roots.iter().any(|existing| existing == &canonical) {
            roots.push(canonical);
        }
    }
    let project_src = safe_canonicalize(&project_root.join("src"));
    if project_src.is_dir() && !roots.iter().any(|existing| existing == &project_src) {
        roots.push(project_src);
    }
    roots
}

impl NativeProjectBuilder {
    /// Compile entries (index, path, source) in parallel using rayon.
    ///
    /// The rayon global thread pool is initialized once in `build()` (via
    /// `init_rayon_pool`) before this method is called. No per-call pool
    /// setup is needed here.
    pub(crate) fn compile_entries_parallel(
        &self,
        entries: &[(usize, PathBuf, std::sync::Arc<str>, Option<PathBuf>)],
        temp_dir: &Path,
        canonical_entry: &Option<PathBuf>,
        imports: &ModuleImports,
    ) -> Vec<Result<(usize, PathBuf), (PathBuf, String)>> {
        let project_root = self.project_root.clone();
        let source_dirs = self.source_dirs.clone();
        let fallback_root = self.source_root.clone();
        let file_timeout = self.config.file_timeout;
        let stack_size = self.config.stack_size;
        let verbose = self.config.verbose;
        let temp_dir = temp_dir.to_path_buf();
        let total = entries.len();
        let no_mangle = self.config.no_mangle;
        let backend = self.config.backend.clone();
        let opt_level = self.config.opt_level;
        let canonical_entry = canonical_entry.clone();
        let imports = imports.clone();
        // Whole-graph indexes: identical for every module, so build them
        // once per compile phase instead of once per compiled module.
        let global_suffix_index = shared_suffix_index(&imports, &backend, no_mangle);
        let global_ambiguous_fields = shared_ambiguous_field_names(&imports);
        let admission = NativeCompileAdmission::default();

        // Schedule contention-sensitive facades and largest files first (LPT)
        // with unit-sized stealing (`with_max_len(1)`) so heavy modules start
        // immediately in parallel across distinct workers instead of stalling 63
        // cores behind a serial facade queue or alphabetical tail stragglers.
        let mut scheduled: Vec<&(usize, PathBuf, std::sync::Arc<str>, Option<PathBuf>)> = entries.iter().collect();
        scheduled.sort_by(|a, b| {
            (is_contention_sensitive_entry(&b.2), b.2.len())
                .cmp(&(is_contention_sensitive_entry(&a.2), a.2.len()))
        });
        let completed_count = std::sync::atomic::AtomicUsize::new(0);

        scheduled
            .par_iter()
            .with_max_len(1)
            .map(|(idx, path, source, cache_path)| {
                let is_entry = is_entry_file(path, &canonical_entry);
                if verbose && is_entry {
                    eprintln!("  [entry] {}", path.display());
                }
                match compile_file_safe_to_path(
                    std::sync::Arc::clone(source),
                    path.clone(),
                    project_root.clone(),
                    source_dirs.clone(),
                    fallback_root.clone(),
                    file_timeout,
                    stack_size,
                    no_mangle,
                    backend.clone(),
                    opt_level,
                    is_entry,
                    imports.clone(),
                    global_suffix_index.clone(),
                    global_ambiguous_fields.clone(),
                    &admission,
                    temp_dir.clone(),
                    *idx,
                    cache_path.clone(),
                ) {
                    Ok(obj_path) => {
                        let done = completed_count.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
                        if verbose && done % 50 == 0 {
                            eprintln!("  [{}/{}] compiled", done, total);
                        }
                        Ok((*idx, obj_path))
                    }
                    Err(e) => Err((path.clone(), e)),
                }
            })
            .collect()
    }

    /// Compile entries sequentially (fallback).
    pub(crate) fn compile_entries_sequential(
        &self,
        entries: &[(usize, PathBuf, std::sync::Arc<str>, Option<PathBuf>)],
        temp_dir: &Path,
        canonical_entry: &Option<PathBuf>,
        imports: &ModuleImports,
    ) -> Vec<Result<(usize, PathBuf), (PathBuf, String)>> {
        self.compile_entries_sequential_with_admission(
            entries, temp_dir, canonical_entry, imports, &NativeCompileAdmission::default(),
        )
    }

    fn compile_entries_sequential_with_admission(
        &self,
        entries: &[(usize, PathBuf, std::sync::Arc<str>, Option<PathBuf>)],
        temp_dir: &Path,
        canonical_entry: &Option<PathBuf>,
        imports: &ModuleImports,
        admission: &NativeCompileAdmission,
    ) -> Vec<Result<(usize, PathBuf), (PathBuf, String)>> {
        let total = entries.len();
        // Same hoists as `compile_entries_parallel`: one whole-graph index for
        // the whole phase, not one per module.
        let global_suffix_index =
            shared_suffix_index(imports, &self.config.backend, self.config.no_mangle);
        let global_ambiguous_fields = shared_ambiguous_field_names(imports);
        entries
            .iter()
            .enumerate()
            .map(|(progress_i, (idx, path, source, cache_path))| {
                let is_entry = is_entry_file(path, canonical_entry);
                if self.config.verbose && is_entry {
                    eprintln!("  [entry] {}", path.display());
                }
                match compile_file_safe_to_path(
                    std::sync::Arc::clone(source),
                    path.clone(),
                    self.project_root.clone(),
                    self.source_dirs.clone(),
                    self.source_root.clone(),
                    self.config.file_timeout,
                    self.config.stack_size,
                    self.config.no_mangle,
                    self.config.backend.clone(),
                    self.config.opt_level,
                    is_entry,
                    imports.clone(),
                    global_suffix_index.clone(),
                    global_ambiguous_fields.clone(),
                    admission,
                    temp_dir.to_path_buf(),
                    *idx,
                    cache_path.clone(),
                ) {
                    Ok(obj_path) => {
                        if self.config.verbose && (progress_i + 1) % 10 == 0 {
                            eprintln!("  [{}/{}] compiled", progress_i + 1, total);
                        }
                        Ok((*idx, obj_path))
                    }
                    Err(e) => Err((path.clone(), e)),
                }
            })
            .collect()
    }
}

/// Persist a compiled object directly to `cache_path` when caching is enabled
/// so we do not write every `.o` twice (once in `temp_dir` and once in cache).
/// Falls back to `temp_dir/mod_{idx}.o` when uncached or if cache persist fails.
fn store_compiled_object(
    temp_dir: &Path,
    idx: usize,
    cache_path: Option<&Path>,
    obj_code: &[u8],
    source_path: &Path,
) -> Result<PathBuf, (PathBuf, String)> {
    if let Some(cache_path) = cache_path {
        if persist_compiled_object_best_effort(cache_path, obj_code, source_path) {
            return Ok(cache_path.to_path_buf());
        }
    }
    let obj_path = temp_dir.join(format!("mod_{}.o", idx));
    std::fs::write(&obj_path, obj_code).map_err(|e| (source_path.to_path_buf(), format!("write .o: {e}")))?;
    Ok(obj_path)
}

/// True for a source facade whose export-resolution cost is large enough that
/// competing LLVM workers can consume its entire wall-clock timeout budget.
/// This is deliberately structural rather than path-based so renamed/new
/// aggregation modules receive the same admission policy.
#[cfg_attr(not(test), allow(dead_code))]
fn is_contention_sensitive_entry(source: &str) -> bool {
    source
        .lines()
        .filter(|line| line.trim_start().starts_with("export "))
        .count()
        >= 256
}

/// Compute `ambiguous_field_names` once per compile phase instead of scanning
/// `imports.struct_defs` inside every compiled module.
fn shared_ambiguous_field_names(imports: &ModuleImports) -> Option<std::sync::Arc<std::collections::HashSet<String>>> {
    if !imports.populate_global_struct_defs {
        return None;
    }
    Some(std::sync::Arc::new(compute_ambiguous_field_names(imports)))
}

fn compute_ambiguous_field_names(imports: &ModuleImports) -> std::collections::HashSet<String> {
    use std::collections::{HashMap, HashSet};
    let mut field_indices: HashMap<&str, HashSet<usize>> = HashMap::new();
    for fields in imports.struct_defs.values() {
        for (idx, (fname, _)) in fields.iter().enumerate() {
            field_indices.entry(fname.as_str()).or_default().insert(idx);
        }
    }
    field_indices
        .into_iter()
        .filter_map(|(name, indices)| if indices.len() > 1 { Some(name.to_string()) } else { None })
        .collect()
}

/// The whole-graph suffix index shared by every module in the closure.
/// `None` when the compile will not consult it (mangling off, or the
/// non-LLVM backend), so non-LLVM phases pay nothing for the hoist.
fn shared_suffix_index(
    imports: &ModuleImports,
    backend: &str,
    no_mangle: bool,
) -> Option<std::sync::Arc<std::collections::HashMap<String, Vec<String>>>> {
    if no_mangle || backend != "llvm" {
        return None;
    }
    Some(std::sync::Arc::new(build_suffix_index(imports.all_mangled.as_ref())))
}

/// Per-file phase timer for `SIMPLE_NATIVE_FILE_TIMING=1`. Each `mark` prints
/// the time spent since the previous mark immediately, so a file that hits the
/// worker timeout still shows the last phase it finished.
pub(super) struct FilePhaseTimer<'a> {
    enabled: bool,
    file: &'a Path,
    last: std::time::Instant,
}

impl<'a> FilePhaseTimer<'a> {
    pub(super) fn new(file: &'a Path) -> Self {
        Self::with_enabled(file, std::env::var("SIMPLE_NATIVE_FILE_TIMING").as_deref() == Ok("1"))
    }

    pub(super) fn with_enabled(file: &'a Path, enabled: bool) -> Self {
        Self {
            enabled,
            file,
            last: std::time::Instant::now(),
        }
    }

    #[cfg(test)]
    pub(super) fn last_for_tests(&self) -> std::time::Instant {
        self.last
    }

    pub(super) fn mark(&mut self, phase: &str) {
        if !self.enabled {
            return;
        }
        let now = std::time::Instant::now();
        eprintln!("{}", phase_line(phase, now.duration_since(self.last).as_secs_f64(), self.file));
        self.last = now;
    }
}

pub(super) fn phase_line(phase: &str, secs: f64, file: &Path) -> String {
    format!("[native-file-phase] {phase}={secs:.2}s {}", file.display())
}

/// Compile a single .spl file to object code.
#[allow(clippy::too_many_arguments)] // reason: native compilation requires all project context
pub(crate) fn compile_file_to_object(
    source: &str,
    file_path: &Path,
    project_root: &Path,
    source_root: &Path,
    enum_runtime_root: &Path,
    source_dirs: &[PathBuf],
    no_mangle: bool,
    backend: &str,
    opt_level: crate::optimizations::NativeOptimizationLevel,
    is_entry: bool,
    imports: &ModuleImports,
    global_suffix_index: &Option<std::sync::Arc<std::collections::HashMap<String, Vec<String>>>>,
    global_ambiguous_fields: &Option<std::sync::Arc<std::collections::HashSet<String>>>,
) -> Result<Vec<u8>, String> {
    let mut phase_timer = FilePhaseTimer::new(file_path);
    // Bootstrap hack: normalize optional types that older lenient type resolver misses
    let is_bootstrap = std::env::var("SIMPLE_BOOTSTRAP").as_deref() == Ok("1");
    let target = effective_target();
    let (rewritten_source, pre_parsed_ast) = if is_bootstrap {
        bootstrap_rewrite_or_parse(
            source,
            matches!(
                target.os,
                simple_common::target::TargetOS::None | simple_common::target::TargetOS::SimpleOS
            ),
        )
    } else {
        normalize_text_opt_or_parse(source)
    };
    let filtered_source =
        crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(&rewritten_source, target.arch);

    // Reuse the AST produced during the parse-first check whenever the
    // `@cfg(<arch>)` strip left the source bytes unchanged.
    let mut ast = match pre_parsed_ast {
        Some(ast) if filtered_source == rewritten_source.as_ref() => ast,
        _ => {
            let mut parser = simple_parser::Parser::new(&filtered_source);
            parser
                .parse()
                .map_err(|e| format!("{}: parse: {e}", file_path.display()))?
        }
    };
    drop(filtered_source);
    drop(rewritten_source);
    phase_timer.mark("parse");
    // Drop `@cfg(<arch>)` function variants that do not match the effective
    // build target, before same-named variants collapse to a source-order
    // first-wins pick in codegen (bug
    // x64_freestanding_cfg_multivariant_misdispatch).
    super::discovery::strip_inactive_cfg_arch_fns(&mut ast, effective_target().arch);
    crate::pipeline::inexact_array_literal::report(&ast, source, file_path);
    // Same rule as the module loader: a nested fn / lambda must not assign a
    // captured enclosing local (closures are read-only by value).
    if let Some(write) = simple_parser::capture_write_check::find_captured_local_writes(&ast).into_iter().next() {
        return Err(format!("semantic: {}", write.located_message(&file_path.display().to_string())));
    }
    simple_parser::nil_outside_unsafe::report_nil_outside_unsafe(file_path, None);
    for line in simple_parser::capture_write_check::warnings(&ast) {
        eprintln!("{}: {line}", file_path.display());
    }
    let is_freestanding = matches!(
        target.os,
        simple_common::target::TargetOS::None | simple_common::target::TargetOS::SimpleOS
    );
    let mut ast = if is_entry {
        wrap_entry_script_as_main(ast, is_freestanding)
    } else {
        ast
    };
    if is_freestanding {
        let module_prefix = module_prefix_from_path(file_path, source_root);
        inject_freestanding_module_global_init(&mut ast, &module_prefix);
    }

    // Build per-module use_map from AST `use` statements, recording bare free
    // functions brought by multiple star imports with distinct definitions.
    let (use_map, glob_ambiguous) = build_use_map_with_glob_ambiguities(
        &ast,
        &imports.all_mangled,
        &imports.re_exports,
        &imports.free_fn_symbols,
        &imports.public_fn_symbols,
        &imports.global_data_symbols,
    );

    // HIR
    let resolver_roots = native_hir_resolver_roots(project_root, source_dirs);
    let hir_source_root = resolver_roots.first().cloned().unwrap_or_else(|| source_root.to_path_buf());
    let resolver =
        ModuleResolver::new(project_root.to_path_buf(), hir_source_root).with_extra_source_roots(resolver_roots);
    let mut lowerer = Lowerer::with_module_resolver(resolver, file_path.to_path_buf());
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    // Pass the global struct defs to the lowerer so cross-module field access
    // can resolve to a FieldGet instead of a dynamic method call.
    //
    // Historically this was filtered down to single-field wrappers only,
    // because the naive "pick the struct with the most fields" heuristic in
    // `get_field_info` would silently return the wrong byte offset when two
    // unrelated structs shared a field name (the BeDomNode/BeLayoutBox
    // `children` collision, cf800979c6). But that filter also broke every
    // multi-field struct that crosses a module boundary — e.g.
    // `McpToolEntry` in `src/app/mcp/` whose callers live in a sibling file
    // that doesn't explicitly `use` the type, so the HIR lowerer sees the
    // receiver as ANY and the resolution falls through to a method call
    // that links to nothing (`Function 'props_json' not found`).
    //
    // We now pass ALL multi-field struct defs through as well. To avoid the
    // BeDomNode ambiguity the lowerer also receives an `ambiguous_field_names`
    // set — any name defined by more than one struct is blacklisted and
    // falls back to a method call there, which is exactly what the old
    // single-field filter was protecting. Unambiguous fields get a real
    // byte-offset load, which is what McpToolEntry needs.
    //
    // Gated on `--entry-closure` to avoid any risk to self-host bootstrap.
    if imports.populate_global_struct_defs {
        let ambiguous = match global_ambiguous_fields {
            Some(shared) => std::sync::Arc::clone(shared),
            None => std::sync::Arc::new(compute_ambiguous_field_names(imports)),
        };
        // These maps are read-only during per-module lowering; share the Arc
        // instead of deep-cloning the whole graph's maps for every module
        // (O(graph^2) copies on wide closures).
        lowerer.set_global_struct_defs(std::sync::Arc::clone(&imports.struct_defs));
        lowerer.set_global_struct_field_defaults(std::sync::Arc::clone(&imports.struct_field_defaults));
        lowerer.set_unique_global_struct_owners(std::sync::Arc::clone(&imports.unique_struct_owners));
        lowerer.set_struct_module_owners(std::sync::Arc::clone(&imports.struct_module_owners));
        lowerer.set_duplicate_global_struct_defs(std::sync::Arc::clone(&imports.duplicate_struct_defs));
        lowerer.set_ambiguous_field_names(ambiguous);
    } else {
        lowerer.set_global_struct_defs(std::sync::Arc::new(std::collections::HashMap::new()));
        lowerer.set_unique_global_struct_owners(std::sync::Arc::new(std::collections::HashMap::new()));
        lowerer.set_struct_module_owners(std::sync::Arc::new(std::collections::HashMap::new()));
        lowerer.set_duplicate_global_struct_defs(std::sync::Arc::new(std::collections::HashMap::new()));
        lowerer.set_ambiguous_field_names(std::sync::Arc::new(std::collections::HashSet::new()));
    }
    // Give the lowerer the whole-program function return-type map so calls
    // reached via the global import map (no `use` import) get a real result
    // type instead of ANY (Pass 0.5c in module_pass.rs resolves them).
    lowerer.set_global_fn_return_types(std::sync::Arc::clone(&imports.fn_return_types));
    lowerer.set_project_borrowed_params(std::sync::Arc::clone(&imports.borrowed_params));
    lowerer.set_project_readonly_params(std::sync::Arc::clone(&imports.readonly_params));
    lowerer.set_global_method_param_defaults(std::sync::Arc::clone(&imports.method_param_defaults));
    lowerer.set_qualified_import_functions(std::sync::Arc::new(use_map.clone()));
    lowerer.set_inherited_default_symbols(std::sync::Arc::clone(&imports.inherited_default_symbols));
    // W15-H: seed the lowerer with the project-wide enum table and
    // eagerly register every entry into `module.types` + `self.globals`
    // before `lower_module(&ast)` runs. Pass 0 of `module_pass.rs`
    // overrides this for any locally-defined enum (we lookup-guard with
    // `is_none()`), so the only effect is to fill in cross-module enum
    // names that the per-`use_stmt` `preregister_imported_type_names`
    // pass misses when an enum reaches this file via re-export rather
    // than a direct `use` chain (W13-F class 1: 29 stage4 sites where
    // `expr/access.rs::lower_field_access` was emitting
    // `Global(EnumName)` with `ty=ANY`).
    if imports.populate_global_enum_defs {
        lowerer.set_global_enum_defs(std::sync::Arc::clone(&imports.enum_defs));
        lowerer.set_merged_global_enum_names(std::sync::Arc::clone(&imports.duplicate_enum_names));
        lowerer.register_global_enums();
    }
    phase_timer.mark("pre_hir");
    let (mut hir, function_return_types) = lowerer
        .lower_module_with_return_types(&ast)
        .map_err(|e| format!("{}: hir: {e}", file_path.display()))?;
    drop(ast);
    phase_timer.mark("hir");
    let module_prefix = module_prefix_from_path(file_path, source_root);
    assign_native_dynamic_initializer_identity(&mut hir, &module_prefix);
    let pipeline =
        crate::pipeline::CompilerPipeline::new().map_err(|e| format!("{}: pipeline: {e}", file_path.display()))?;
    pipeline.rewrite_hir_simd_loops(&mut hir);
    drop(pipeline);

    // MIR
    let (signed_word_lane, array_push_returns_header) = crate::mir::target_lowering_abi(&target);
    let coverage_enabled = crate::coverage::is_coverage_enabled();
    let file_for_coverage = Some(file_path.display().to_string());
    let mut mir = crate::mir::lower_to_mir_with_global_trait_impls_and_coverage(
        &hir,
        imports.trait_impls.as_ref(),
        array_push_returns_header,
        signed_word_lane,
        coverage_enabled,
        file_for_coverage,
    )
    .map_err(|e| format!("{}: mir: {e}", file_path.display()))?;
    drop(hir);
    super::mangle::reject_ambiguous_glob_call_targets(&mir, &glob_ambiguous, &module_prefix)
        .map_err(|e| format!("{}: {e}", file_path.display()))?;
    if !imports.runtime_shadow_exports.is_empty() {
        let declared: std::collections::HashSet<_> = mir.functions.iter().map(|f| &f.name).collect();
        let shadows: std::collections::HashMap<_, _> = use_map.iter()
            .filter(|(name, symbol)| !declared.contains(name) && !mir.extern_fn_names.contains(*name)
                && imports.runtime_shadow_exports.contains(*symbol))
            .map(|(name, symbol)| (name.clone(), symbol.clone())).collect();
        crate::mir::extern_alias::rewrite_symbol_references(&mut mir, &shadows, &Default::default());
    }
    phase_timer.mark("mir");
    qualify_native_struct_layouts(
        &mut mir,
        &module_prefix,
        &use_map,
        imports.import_map.as_ref(),
        imports.ambiguous_names.as_ref(),
        imports.all_mangled.as_ref(),
        imports.vtable_type_owners.as_ref(),
        imports.vtable_symbols.as_ref(),
    )
    .map_err(|e| format!("{}: {e}", file_path.display()))?;
    let enum_runtime_module_name = enum_runtime_module_name_from_path(file_path, enum_runtime_root);
    qualify_enum_runtime_names(
        &mut mir,
        &enum_runtime_module_name,
        &use_map,
        imports.import_map.as_ref(),
        imports.enum_runtime_names.as_ref(),
    )
    .map_err(|e| format!("{}: mir enum identity: {e}", file_path.display()))?;
    phase_timer.mark("mir_qualify");

    // Trampoline: when the entry file has no local `main` but re-exports one
    // via `use`, inject a synthetic MIR function that forwards to the resolved
    // mangled name.  The mangler renames this "main" → "spl_main" while the
    // call target (already mangled) passes through untouched.
    if is_entry && !mir.functions.iter().any(|f| f.name == "main") {
        if let Some(resolved_main) = use_map.get("main") {
            let mut trampoline = crate::mir::MirFunction::new(
                "main".to_string(),
                crate::hir::TypeId::I64,
                simple_parser::Visibility::Public,
            );
            let dest = trampoline.new_vreg();
            let entry = trampoline.block_mut(crate::mir::BlockId(0)).unwrap();
            entry.instructions.push(crate::mir::MirInst::Call {
                dest: Some(dest),
                target: crate::mir::CallTarget::from_name(resolved_main),
                args: vec![],
            });
            entry.terminator = crate::mir::Terminator::Return(Some(dest));
            mir.functions.push(trampoline);
        }
    }

    if std::env::var("SIMPLE_TRACE_MIR_FUNCTIONS").is_ok() {
        let path_text = file_path.display().to_string();
        if std::env::var("SIMPLE_TRACE_MIR_FUNCTIONS_FILTER")
            .map(|filter| path_text.contains(&filter))
            .unwrap_or(true)
        {
            let selected = [
                "CompilerDriver.lower_and_check_impl",
                "CompilerDriver.resolve_methods_impl",
                "resolve_methods",
                "HirExpr.int_lit",
                "parser_function_new",
            ]
            .iter()
            .map(|name| {
                let found = mir.functions.iter().any(|func| func.name == *name);
                format!("{name}={found}")
            })
            .collect::<Vec<_>>()
            .join(", ");
            let preview = mir
                .functions
                .iter()
                .take(32)
                .map(|func| func.name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            eprintln!(
                "[mir-functions] file={} count={} selected=[{}] preview=[{}]",
                file_path.display(),
                mir.functions.len(),
                selected,
                preview
            );
        }
    }
    if std::env::var("SIMPLE_TRACE_MIR_GLOBALS").is_ok() {
        let path_text = file_path.display().to_string();
        if std::env::var("SIMPLE_TRACE_MIR_GLOBALS_FILTER")
            .map(|filter| path_text.contains(&filter))
            .unwrap_or(true)
        {
            let globals_preview = mir
                .globals
                .iter()
                .take(24)
                .map(|(name, ty, is_mut)| format!("{name}:{ty:?}:mut={is_mut}"))
                .collect::<Vec<_>>()
                .join(", ");
            let local_preview = mir
                .local_globals
                .iter()
                .take(24)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            let selected = [
                "decl_tag",
                "decl_field_names",
                "module_decl_slots",
                "DECL_FN",
                "resolve_methods",
            ]
            .iter()
            .map(|name| {
                let in_globals = mir.globals.iter().any(|(global_name, _, _)| global_name == *name);
                let in_local = mir.local_globals.contains(*name);
                format!("{name}:globals={in_globals}:local={in_local}")
            })
            .collect::<Vec<_>>()
            .join(", ");
            eprintln!(
                "[mir-globals] file={} globals={} [{}] local_globals={} [{}] selected=[{}]",
                file_path.display(),
                mir.globals.len(),
                globals_preview,
                mir.local_globals.len(),
                local_preview,
                selected
            );
        }
    }

    let use_llvm = backend == "llvm";

    if use_llvm {
        #[cfg(feature = "llvm")]
        {
            use crate::codegen::backend_trait::NativeBackend;
            use crate::codegen::llvm::LlvmBackend;

            let mut mir = mir;
            // Renaming the calls leaves the table's source names behind.
            let result_types = super::mangle::callee_result_types(&mir, &function_return_types);

            if !no_mangle {
                let prefix = module_prefix.clone();
                // Fall back to building the index only when the caller did not
                // hoist one (keeps this function correct for any caller).
                let global_suffix_index = match global_suffix_index {
                    Some(index) => std::borrow::Cow::Borrowed(index.as_ref()),
                    None => std::borrow::Cow::Owned(build_suffix_index(imports.all_mangled.as_ref())),
                };
                let unresolved = mangle_mir(
                    &mut mir,
                    &prefix,
                    is_entry,
                    imports.import_map.as_ref(),
                    imports.ambiguous_names.as_ref(),
                    &use_map,
                    &global_suffix_index,
                );
                super::mangle::reject_leaked_ambiguous_private_call_targets(&mir, imports.ambiguous_names.as_ref())
                    .map_err(|e| format!("{}: mir mangle: {e}", file_path.display()))?;
                if unresolved > 0 && std::env::var("SIMPLE_BOOTSTRAP").as_deref() != Ok("1") {
                    eprintln!(
                        "[llvm-entry-closure] {} unresolved call(s) in module `{}` before codegen; continuing so normal stub/link closure can resolve what bootstrap export discovery cannot",
                        unresolved,
                        module_prefix_from_path(file_path, source_root)
                    );
                }
            } else {
                super::mangle::apply_abi_symbol_overrides(&mut mir, is_entry);
            }

            let target = effective_target();
            let mut llvm =
                LlvmBackend::new_with_opt_level_and_cpu(target, opt_level, native_build_cpu_for_target(target))
                    .map_err(|e| format!("{}: llvm init: {e}", file_path.display()))?;
            llvm.set_import_map(imports.import_map.clone());
            llvm.set_fn_arities(imports.fn_arities.clone());
            llvm.set_function_return_types(super::mangle::result_types_by_callee(&mir, result_types));
            llvm.set_data_exports(imports.data_exports.clone());
            llvm.set_vtable_trait_redirects(imports.vtable_trait_redirects.clone());
            llvm.set_runtime_shadow_exports(imports.runtime_shadow_exports.clone());
            llvm.set_use_map(use_map);
            if !no_mangle {
                llvm.set_module_prefix(module_prefix.clone());
            }
            phase_timer.mark("mangle");
            let obj = match llvm.compile(&mir) {
                Ok(object) => object,
                Err(error) => {
                    if std::env::var_os("SIMPLE_LLVM_DIAGNOSTIC_DIR").is_some() {
                        if let Err(dump_error) =
                            persist_llvm_codegen_failure(&llvm, &mir, file_path, source_root, &error)
                        {
                            eprintln!(
                                "[llvm-diagnostic] failed to preserve artifacts for {}: {}",
                                file_path.display(),
                                dump_error
                            );
                        }
                    }
                    return Err(format!("{}: llvm codegen: {error}", file_path.display()));
                }
            };
            phase_timer.mark("codegen");
            if let Err(dump_error) = persist_llvm_codegen_success(&llvm, &mir, file_path, source_root) {
                return Err(format!(
                    "{}: LLVM diagnostic emission: {dump_error}",
                    file_path.display()
                ));
            }
            drop(mir);

            if is_entry && std::env::var("SIMPLE_DEBUG_LLVM").is_ok() {
                if let Ok(ir) = llvm.get_ir() {
                    let ir_path = file_path.with_extension("ll");
                    let _ = std::fs::write(&ir_path, &ir);
                    eprintln!("[llvm] IR dumped to {}", ir_path.display());
                }
            }
            drop(llvm);

            return Ok(obj);
        }
        #[cfg(not(feature = "llvm"))]
        return Err(format!(
            "{}: LLVM backend requested but 'llvm' feature not enabled",
            file_path.display()
        ));
    }

    // Cranelift backend
    phase_timer.mark("mir_post");
    let mut mir = mir;
    super::mangle::apply_abi_symbol_overrides(&mut mir, false);
    // Cranelift declares definitions directly. Give the isolated HIR definition
    // its public native spelling, which the project's import inventory records.
    let runtime_targets: Vec<_> = mir.functions.iter()
        .filter_map(crate::mir::extern_alias::bodied_runtime_symbol).map(str::to_owned).collect();
    for target_name in runtime_targets {
        let isolated = crate::interpreter::flatten_owner_mangled_name("<entry>", &target_name);
        if let Some(def) = mir.functions.iter_mut().find(|f| f.name == isolated && !f.blocks.is_empty()) {
            if def.attributes.iter().any(|a| a.starts_with("export_c_name=")) { continue; }
            let link_name = if no_mangle || def.attributes.iter().any(|a| a == "export" || a == "global") {
                target_name
            } else {
                format!("{module_prefix}__{target_name}")
            };
            def.attributes.push(format!("export_c_name={link_name}"));
        }
    }
    let target = effective_target();
    let mut codegen =
        Codegen::for_target_with_opt_level_and_cpu(target, opt_level, native_build_cpu_for_target(target))
            .map_err(|e| format!("{}: codegen init: {e}", file_path.display()))?;
    codegen.set_entry_module(is_entry);
    codegen.set_import_map(imports.import_map.clone());
    codegen.set_ambiguous_names(imports.ambiguous_names.clone());
    codegen.set_use_map(use_map);
    codegen.set_data_exports(imports.data_exports.clone());
    codegen.set_fn_arities(imports.fn_arities.clone());
    codegen.set_function_return_types(function_return_types);
    codegen.set_enum_defs(imports.enum_defs.clone());
    codegen.set_vtable_trait_redirects(imports.vtable_trait_redirects.clone());
    // rt_pool_join returns the task's raw i64 result (the C pool unboxes a
    // boxed closure's tagged return), so native-project builds no longer tag it.
    codegen.set_tag_runtime_pool_join_result(false);
    if !no_mangle {
        codegen.set_module_prefix(module_prefix);
    }
    let obj = codegen
        .compile_module(&mir)
        .map_err(|e| format!("{}: codegen: {e}", file_path.display()))?;
    phase_timer.mark("codegen");

    Ok(obj)
}

/// Stop replacement admission after a timeout: dropping a Rust JoinHandle
/// cannot cancel its worker. Already admitted files retain bounded waits, and
/// normal compiler errors still allow the remaining files to be attempted.
#[derive(Default)]
pub(crate) struct NativeCompileAdmission(std::sync::atomic::AtomicBool);

impl NativeCompileAdmission {
    fn run<T>(&self, compile: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
        use std::sync::atomic::Ordering;
        if self.0.load(Ordering::SeqCst) {
            return Err("NOT_ATTEMPTED: previous native worker timed out; refusing replacement admission".into());
        }
        let result = compile();
        if let Err(error) = &result {
            if error.starts_with("timeout (") && error.ends_with("s)") {
                // Publish before this scheduler slot can accept another file.
                self.0.store(true, Ordering::SeqCst);
            }
        }
        result
    }
}

/// Clear thread-local compile caches and return freed heap pages to the OS.
pub(super) fn clear_thread_local_compile_caches() {
    crate::interpreter::clear_parsed_source_cache();
    crate::interpreter::clear_probe_source_cache();
    crate::fs_probe::clear_fs_probe_cache();
    crate::module_resolver::clear_numbered_dir_cache();
    crate::mem_trace::release_thread_heap();
}

/// Apply compile-phase retention limits to the calling thread's loader caches.
/// Safe to invoke repeatedly; idempotent once set on a persistent worker thread.
pub(super) fn init_compile_worker_cache_limits() {
    crate::interpreter::parsed_source_cache_set_limit(crate::interpreter::parsed_source_cache_compile_max());
    crate::interpreter::probe_source_cache_set_limit(crate::interpreter::probe_source_cache_compile_max());
}

/// Drop any persistent timed-compile worker parked in calling thread's TLS so
/// worker stacks and `PARSED_SOURCE_CACHE` entries are released before linking.
pub(super) fn clear_thread_local_compile_worker() {
    PERSISTENT_COMPILE_WORKER.with(|slot| {
        slot.borrow_mut().take();
    });
}

type CompileWorkerJob = Box<dyn FnOnce() + Send>;

struct PersistentCompileWorker {
    stack_size: usize,
    tx: Option<std::sync::mpsc::Sender<CompileWorkerJob>>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl PersistentCompileWorker {
    fn spawn(stack_size: usize) -> Result<Self, String> {
        let (tx, rx) = std::sync::mpsc::channel::<CompileWorkerJob>();
        let handle = std::thread::Builder::new()
            .name("compile-worker".to_string())
            .stack_size(stack_size)
            .spawn(move || {
                while let Ok(job) = rx.recv() {
                    job();
                }
                clear_thread_local_compile_caches();
            })
            .map_err(|e| format!("spawn: {e}"))?;
        Ok(Self {
            stack_size,
            tx: Some(tx),
            handle: Some(handle),
        })
    }

    fn run<T: Send + 'static>(
        &self,
        job: impl FnOnce() -> Result<T, String> + Send + 'static,
        timeout_secs: u64,
    ) -> Result<T, String> {
        let (reply_tx, reply_rx) = std::sync::mpsc::channel();
        let tx = self.tx.as_ref().ok_or_else(|| "compile worker closed".to_string())?;
        tx.send(Box::new(move || {
            let result = job();
            let _ = reply_tx.send(result);
        }))
        .map_err(|_| "compile worker disconnected".to_string())?;
        if timeout_secs == 0 {
            return reply_rx.recv().map_err(|_| "thread join error".to_string())?;
        }
        match reply_rx.recv_timeout(Duration::from_secs(timeout_secs)) {
            Ok(result) => result,
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => Err(format!("timeout ({}s)", timeout_secs)),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => Err("thread join error".to_string()),
        }
    }
}

impl Drop for PersistentCompileWorker {
    fn drop(&mut self) {
        self.tx.take();
        if let Some(handle) = self.handle.take() {
            if !handle.is_finished() {
                // Only join if the worker isn't wedged on a timed-out job;
                // Wait briefly so normal cleanup tears down cleanly without hanging.
                for _ in 0..50 {
                    if handle.is_finished() {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
            }
            if handle.is_finished() {
                let _ = handle.join();
            }
        }
    }
}

thread_local! {
    static PERSISTENT_COMPILE_WORKER: std::cell::RefCell<Option<PersistentCompileWorker>> =
        const { std::cell::RefCell::new(None) };
    static COMPILE_CACHE_LIMIT_INIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[allow(clippy::too_many_arguments)]
fn execute_compile_file_job(
    source: &str,
    file_path: &Path,
    project_root: &Path,
    source_dirs: &[PathBuf],
    fallback_root: &Path,
    no_mangle: bool,
    backend: &str,
    opt_level: crate::optimizations::NativeOptimizationLevel,
    is_entry: bool,
    imports: &ModuleImports,
    global_suffix_index: &Option<std::sync::Arc<std::collections::HashMap<String, Vec<String>>>>,
    global_ambiguous_fields: &Option<std::sync::Arc<std::collections::HashSet<String>>>,
) -> Result<Vec<u8>, String> {
    // Bound this worker's parsed-source and probe-source memos once per
    // persistent thread so they stay warm across files without growing unboundedly.
    COMPILE_CACHE_LIMIT_INIT.with(|init| {
        if !init.get() {
            init_compile_worker_cache_limits();
            init.set(true);
        }
    });
    let timing_wall = std::time::Instant::now();
    let timing_cpu = current_thread_cpu_time();
    let source_root = source_root_for_file(file_path, source_dirs, fallback_root);
    let result = if std::env::var("SIMPLE_NO_CATCH").is_ok() {
        compile_file_to_object(
            source,
            file_path,
            project_root,
            &source_root,
            fallback_root,
            source_dirs,
            no_mangle,
            backend,
            opt_level,
            is_entry,
            imports,
            global_suffix_index,
            global_ambiguous_fields,
        )
    } else {
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            compile_file_to_object(
                source,
                file_path,
                project_root,
                &source_root,
                fallback_root,
                source_dirs,
                no_mangle,
                backend,
                opt_level,
                is_entry,
                imports,
                global_suffix_index,
                global_ambiguous_fields,
            )
        })) {
            Ok(r) => r,
            Err(e) => {
                let msg = if let Some(s) = e.downcast_ref::<String>() {
                    format!("panic: {s}")
                } else if let Some(s) = e.downcast_ref::<&str>() {
                    format!("panic: {s}")
                } else {
                    "panic: unknown".to_string()
                };
                Err(msg)
            }
        }
    };
    if std::env::var("SIMPLE_NATIVE_FILE_TIMING").as_deref() == Ok("1") {
        let cpu = match (timing_cpu, current_thread_cpu_time()) {
            (Some(a), Some(b)) => format!("{:.1}s", b.saturating_sub(a).as_secs_f64()),
            _ => "?".to_string(),
        };
        eprintln!(
            "[native-file-timing] wall={:.1}s cpu={} {}",
            timing_wall.elapsed().as_secs_f64(),
            cpu,
            file_path.display()
        );
    }
    if crate::mem_trace::enabled() {
        crate::mem_trace::snapshot(&format!("native-build: after file {}", file_path.display()));
    }
    thread_local! {
        static FILES_SINCE_HEAP_RELEASE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    }
    let count = FILES_SINCE_HEAP_RELEASE.with(|c| {
        let next = c.get().wrapping_add(1);
        c.set(next);
        next
    });
    if count % 16 == 0 || timing_wall.elapsed() >= Duration::from_millis(500) {
        crate::mem_trace::release_thread_heap();
    }
    result
}

/// Compile a file and stream its emitted `.o` bytes to disk on the worker
/// thread itself, dropping the object buffer on its allocating thread so only
/// the resulting `PathBuf` crosses back to the parent/rayon thread.
#[allow(clippy::too_many_arguments)]
fn compile_file_safe_to_path(
    source: std::sync::Arc<str>,
    file_path: PathBuf,
    project_root: PathBuf,
    source_dirs: Vec<PathBuf>,
    fallback_root: PathBuf,
    timeout_secs: u64,
    stack_size: usize,
    no_mangle: bool,
    backend: String,
    opt_level: crate::optimizations::NativeOptimizationLevel,
    is_entry: bool,
    imports: ModuleImports,
    global_suffix_index: Option<std::sync::Arc<std::collections::HashMap<String, Vec<String>>>>,
    global_ambiguous_fields: Option<std::sync::Arc<std::collections::HashSet<String>>>,
    admission: &NativeCompileAdmission,
    temp_dir: PathBuf,
    idx: usize,
    cache_path: Option<PathBuf>,
) -> Result<PathBuf, String> {
    let run_and_store = move || -> Result<PathBuf, String> {
        let obj_code = execute_compile_file_job(
            &source,
            &file_path,
            &project_root,
            &source_dirs,
            &fallback_root,
            no_mangle,
            &backend,
            opt_level,
            is_entry,
            &imports,
            &global_suffix_index,
            &global_ambiguous_fields,
        )
        .map_err(|e| format!("{}: {}", file_path.display(), e))?;
        let obj_path = store_compiled_object(&temp_dir, idx, cache_path.as_deref(), &obj_code, &file_path)
            .map_err(|(_, msg)| msg)?;
        drop(obj_code);
        Ok(obj_path)
    };
    admission.run(|| {
        let on_compile_pool = std::thread::current()
            .name()
            .is_some_and(|name| name.starts_with("spl-compile-"));
        if timeout_secs == 0 && on_compile_pool {
            return run_and_store();
        }
        PERSISTENT_COMPILE_WORKER.with(|slot| {
            let mut slot_ref = slot.borrow_mut();
            let needs_respawn = match slot_ref.as_ref() {
                Some(worker) => worker.stack_size < stack_size,
                None => true,
            };
            if needs_respawn {
                *slot_ref = Some(PersistentCompileWorker::spawn(stack_size)?);
            }
            let result = slot_ref
                .as_ref()
                .expect("worker initialized")
                .run(run_and_store, timeout_secs);
            if let Err(err) = &result {
                if (err.starts_with("timeout (") && err.ends_with(')')) || err == "compile worker disconnected" {
                    if let Some(mut wedged) = slot_ref.take() {
                        wedged.tx.take();
                        wedged.handle.take();
                    }
                }
            }
            result
        })
    })
}

/// Compile a file with panic catching and timeout.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
#[allow(dead_code)]
pub(crate) fn compile_file_safe(
    source: std::sync::Arc<str>,
    file_path: PathBuf,
    project_root: PathBuf,
    source_dirs: Vec<PathBuf>,
    fallback_root: PathBuf,
    timeout_secs: u64,
    stack_size: usize,
    no_mangle: bool,
    backend: String,
    opt_level: crate::optimizations::NativeOptimizationLevel,
    is_entry: bool,
    imports: ModuleImports,
    global_suffix_index: Option<std::sync::Arc<std::collections::HashMap<String, Vec<String>>>>,
    global_ambiguous_fields: Option<std::sync::Arc<std::collections::HashSet<String>>>,
    admission: &NativeCompileAdmission,
) -> Result<Vec<u8>, String> {
    admission.run(|| {
        // Fast path: when no per-file timeout is armed and we are already
        // executing on a `spl-compile-*` rayon worker (initialized with
        // `stack_size`), run directly in-thread with zero thread spawn or
        // channel overhead while keeping worker TLS caches warm across files.
        let on_compile_pool = std::thread::current()
            .name()
            .is_some_and(|name| name.starts_with("spl-compile-"));
        if timeout_secs == 0 && on_compile_pool {
            return execute_compile_file_job(
                &source,
                &file_path,
                &project_root,
                &source_dirs,
                &fallback_root,
                no_mangle,
                &backend,
                opt_level,
                is_entry,
                &imports,
                &global_suffix_index,
                &global_ambiguous_fields,
            );
        }

        // Timed / small-stack path: reuse one persistent worker per caller
        // thread so we spawn at most `N_threads` workers instead of one 16 MiB
        // OS thread per file, preserving `PARSED_SOURCE_CACHE` across jobs.
        PERSISTENT_COMPILE_WORKER.with(|slot| {
            let mut slot_ref = slot.borrow_mut();
            let needs_respawn = match slot_ref.as_ref() {
                Some(worker) => worker.stack_size < stack_size,
                None => true,
            };
            if needs_respawn {
                *slot_ref = Some(PersistentCompileWorker::spawn(stack_size)?);
            }
            let job: Box<dyn FnOnce() -> Result<Vec<u8>, String> + Send> = Box::new(move || {
                execute_compile_file_job(
                    &source,
                    &file_path,
                    &project_root,
                    &source_dirs,
                    &fallback_root,
                    no_mangle,
                    &backend,
                    opt_level,
                    is_entry,
                    &imports,
                    &global_suffix_index,
                    &global_ambiguous_fields,
                )
            });
            let result = slot_ref
                .as_ref()
                .expect("worker initialized")
                .run(job, timeout_secs);
            if let Err(err) = &result {
                if (err.starts_with("timeout (") && err.ends_with(')')) || err == "compile worker disconnected" {
                    // Detach wedged worker so it is never reused.
                    if let Some(mut wedged) = slot_ref.take() {
                        wedged.tx.take();
                        wedged.handle.take();
                    }
                }
            }
            result
        })
    })
}

/// CPU time consumed so far by the calling thread.
#[cfg(windows)]
fn current_thread_cpu_time() -> Option<Duration> {
    use windows_sys::Win32::Foundation::FILETIME;
    use windows_sys::Win32::System::Threading::{GetCurrentThread, GetThreadTimes};
    let zero = FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };
    let (mut c, mut e, mut k, mut u) = (zero, zero, zero, zero);
    // SAFETY: GetCurrentThread is a pseudo-handle; all out-pointers are valid.
    if unsafe { GetThreadTimes(GetCurrentThread(), &mut c, &mut e, &mut k, &mut u) } == 0 {
        return None;
    }
    let ticks = |t: FILETIME| ((t.dwHighDateTime as u64) << 32) | t.dwLowDateTime as u64;
    Some(Duration::from_nanos((ticks(k) + ticks(u)) * 100))
}

/// CPU time consumed so far by the calling thread.
#[cfg(unix)]
fn current_thread_cpu_time() -> Option<Duration> {
    let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: valid out-pointer; CLOCK_THREAD_CPUTIME_ID is per-thread.
    if unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut ts) } != 0 {
        return None;
    }
    Some(Duration::new(ts.tv_sec as u64, ts.tv_nsec as u32))
}

#[cfg(not(any(windows, unix)))]
fn current_thread_cpu_time() -> Option<Duration> {
    None
}

/// Wait for one native compilation worker.
///
/// A zero timeout is the documented spelling for an unbounded native build.
/// Calling `recv_timeout(Duration::ZERO)` would instead fail immediately, so
/// keep the disabled and bounded paths explicit here.
#[cfg(test)]
fn wait_for_compiler_thread(
    rx: std::sync::mpsc::Receiver<()>,
    handle: std::thread::JoinHandle<Result<Vec<u8>, String>>,
    timeout_secs: u64,
) -> Result<Vec<u8>, String> {
    if timeout_secs == 0 {
        return handle.join().unwrap_or_else(|_| Err("thread join error".to_string()));
    }

    let started = std::time::Instant::now();
    match rx.recv_timeout(Duration::from_secs(timeout_secs)) {
        Ok(()) => {
            handle.join().unwrap_or_else(|_| Err("thread join error".to_string()))
        }
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
            // A sender can be dropped before its worker exits. Preserve the
            // positive deadline instead of joining that worker indefinitely.
            while !handle.is_finished() {
                if started.elapsed() >= Duration::from_secs(timeout_secs) {
                    return Err(format!("timeout ({}s)", timeout_secs));
                }
                std::thread::sleep(Duration::from_millis(1));
            }
            handle.join().unwrap_or_else(|_| Err("thread join error".to_string()))
        }
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            Err(format!("timeout ({}s)", timeout_secs))
        }
    }
}

#[cfg(test)]
mod native_compile_admission_tests {
    use super::{NativeCompileAdmission, wait_for_compiler_thread};
    use std::sync::{Arc, Barrier, mpsc};
    use std::time::Duration;

    #[test]
    fn timeout_stops_replacement_but_normal_errors_continue() {
        let admission = NativeCompileAdmission::default();
        assert_eq!(admission.run::<()>(|| Err("invalid input".into())), Err("invalid input".into()));
        assert_eq!(admission.run(|| Ok(7)), Ok(7));
        let (tx, rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();
        let (done_tx, done_rx) = mpsc::channel();
        let worker = std::thread::spawn(move || {
            release_rx.recv().unwrap();
            let _ = tx.send(());
            done_tx.send(()).unwrap();
            Ok(Vec::new())
        });
        let result = admission.run(|| wait_for_compiler_thread(rx, worker, 1));
        // Release and drain even if the following regression assertion fails.
        release_tx.send(()).unwrap();
        done_rx.recv_timeout(Duration::from_secs(3)).unwrap();
        assert_eq!(result, Err("timeout (1s)".into()));
        let mut attempted = false;
        let result = admission.run(|| { attempted = true; Ok(()) });
        assert!(!attempted);
        assert!(result.unwrap_err().starts_with("NOT_ATTEMPTED:"));
    }

    #[test]
    fn already_admitted_workers_have_bounded_waits_without_replacements() {
        let admission = Arc::new(NativeCompileAdmission::default());
        let barrier = Arc::new(Barrier::new(2));
        let (result_tx, result_rx) = mpsc::channel();
        let mut releases = Vec::new();
        let mut completions = Vec::new();
        let mut schedulers = Vec::new();
        for _ in 0..2 {
            let admission = admission.clone();
            let barrier = barrier.clone();
            let result_tx = result_tx.clone();
            let (release_tx, release_rx) = mpsc::channel();
            let (done_tx, done_rx) = mpsc::channel();
            releases.push(release_tx);
            completions.push(done_rx);
            schedulers.push(std::thread::spawn(move || {
                let result = admission.run(|| {
                    let (tx, rx) = mpsc::channel();
                    let worker = std::thread::spawn(move || {
                        release_rx.recv().unwrap();
                        let _ = tx.send(());
                        done_tx.send(()).unwrap();
                        Ok(Vec::new())
                    });
                    barrier.wait();
                    wait_for_compiler_thread(rx, worker, 1)
                });
                result_tx.send(result).unwrap();
            }));
        }
        let first = result_rx.recv_timeout(Duration::from_secs(3));
        let second = result_rx.recv_timeout(Duration::from_secs(3));
        for release in releases { release.send(()).unwrap(); }
        for completion in completions { completion.recv_timeout(Duration::from_secs(3)).unwrap(); }
        for scheduler in schedulers { scheduler.join().unwrap(); }
        assert_eq!(first.unwrap(), Err("timeout (1s)".into()));
        assert_eq!(second.unwrap(), Err("timeout (1s)".into()));
        let mut attempted = false;
        assert!(admission.run(|| { attempted = true; Ok(()) }).is_err());
        assert!(!attempted);
    }
}

#[cfg(test)]
mod native_compile_timeout_tests {
    use super::{is_contention_sensitive_entry, wait_for_compiler_thread};
    use std::sync::mpsc;
    use std::time::Duration;

    #[test]
    fn zero_timeout_waits_until_worker_completes() {
        let (tx, rx) = mpsc::channel();
        let handle = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(20));
            tx.send(()).unwrap();
            Ok(vec![1, 2, 3])
        });

        assert_eq!(wait_for_compiler_thread(rx, handle, 0).unwrap(), vec![1, 2, 3]);
    }

    #[test]
    fn positive_timeout_still_rejects_slow_worker() {
        let (tx, rx) = mpsc::channel();
        let handle = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(1_100));
            let _ = tx.send(());
            Ok(Vec::new())
        });

        assert_eq!(wait_for_compiler_thread(rx, handle, 1), Err("timeout (1s)".to_string()));
    }

    #[test]
    fn disconnected_worker_reports_join_error_instead_of_timeout() {
        let (tx, rx) = mpsc::channel::<()>();
        let handle = std::thread::spawn(move || -> Result<Vec<u8>, String> {
            drop(tx);
            panic!("worker exited before signaling completion");
        });

        assert_eq!(
            wait_for_compiler_thread(rx, handle, 1),
            Err("thread join error".to_string())
        );
    }

    #[test]
    fn disconnected_live_worker_keeps_positive_deadline() {
        let (tx, rx) = mpsc::channel::<()>();
        let (done_tx, done_rx) = mpsc::channel();
        let handle = std::thread::spawn(move || -> Result<Vec<u8>, String> {
            drop(tx);
            std::thread::sleep(Duration::from_millis(1_100));
            done_tx.send(()).unwrap();
            Ok(Vec::new())
        });

        assert_eq!(
            wait_for_compiler_thread(rx, handle, 1),
            Err("timeout (1s)".to_string())
        );
        done_rx.recv_timeout(Duration::from_secs(3)).unwrap();
    }

    #[test]
    fn export_heavy_facades_are_admitted_before_parallel_fanout() {
        let below = "export value\n".repeat(255);
        let boundary = "export value\n".repeat(256);
        assert!(!is_contention_sensitive_entry(&below));
        assert!(is_contention_sensitive_entry(&boundary));
        assert!(!is_contention_sensitive_entry(&format!(
            "{}{}",
            "# export comment\n".repeat(300),
            "fn main(): 0\n"
        )));
    }

    #[test]
    fn persistent_compile_worker_reuses_thread_and_handles_timeout() {
        let worker = super::PersistentCompileWorker::spawn(2 * 1024 * 1024).unwrap();
        let first_tid = worker
            .run(
                Box::new(|| {
                    let bytes = format!("{:?}", std::thread::current().id()).into_bytes();
                    Ok(bytes)
                }),
                0,
            )
            .unwrap();
        let second_tid = worker
            .run(
                Box::new(|| {
                    let bytes = format!("{:?}", std::thread::current().id()).into_bytes();
                    Ok(bytes)
                }),
                0,
            )
            .unwrap();
        assert_eq!(first_tid, second_tid, "persistent worker must reuse OS thread across jobs");

        let timed_out = worker.run(
            Box::new(|| {
                std::thread::sleep(Duration::from_millis(1_100));
                Ok(Vec::<u8>::new())
            }),
            1,
        );
        assert_eq!(timed_out, Err("timeout (1s)".to_string()));
    }

    #[test]
    fn store_compiled_object_writes_only_cache_path_when_caching_enabled() {
        let dir = tempfile::tempdir().unwrap();
        let temp_dir = dir.path().join("staging");
        let cache_dir = dir.path().join("cache");
        std::fs::create_dir_all(&temp_dir).unwrap();
        std::fs::create_dir_all(&cache_dir).unwrap();
        let cache_path = cache_dir.join("deadbeef.o");
        let source_path = std::path::PathBuf::from("src/mod.spl");
        let payload = b"ELF_OBJ_BYTES";

        let returned = super::store_compiled_object(&temp_dir, 42, Some(&cache_path), payload, &source_path).unwrap();
        assert_eq!(returned, cache_path);
        assert_eq!(std::fs::read(&cache_path).unwrap(), payload);
        assert!(
            !temp_dir.join("mod_42.o").exists(),
            "cached object must not be duplicated into temp staging directory"
        );
    }

    #[test]
    fn parse_once_helper_returns_ast_when_source_is_valid() {
        let valid = "fn add(a: i64, b: i64) -> i64:\n    a + b\n";
        let (cow, ast) = super::bootstrap_rewrite_or_parse(valid, false);
        assert!(matches!(cow, std::borrow::Cow::Borrowed(_)));
        assert!(ast.is_some(), "valid source must keep pre-parsed AST");

        let legacy = "fn f() -> text?:\n    ?\n";
        let (cow, ast) = super::bootstrap_rewrite_or_parse(legacy, false);
        assert!(matches!(cow, std::borrow::Cow::Owned(_)));
        assert!(ast.is_none());
    }

    #[test]
    fn compile_worker_bounds_and_clears_probe_and_parsed_caches() {
        let dir = tempfile::tempdir().unwrap();
        let probe_limit = crate::interpreter::probe_source_cache_compile_max();
        assert!(probe_limit > 0 && probe_limit <= 64, "unexpected compile probe limit: {probe_limit}");
        super::init_compile_worker_cache_limits();

        let total = probe_limit + 12;
        for idx in 0..total {
            let path = dir.path().join(format!("mod_{idx}.spl"));
            std::fs::write(&path, format!("fn f_{idx}() -> i64:\n    {idx}\n")).unwrap();
            let _ = crate::interpreter::probe_source_cached(&path, u64::MAX);
        }
        assert!(
            crate::interpreter::probe_source_cache_len() <= probe_limit,
            "probe cache exceeded compile-worker cap: {} > {}",
            crate::interpreter::probe_source_cache_len(),
            probe_limit
        );

        let sample = dir.path().join("mod_0.spl");
        let _ = crate::interpreter::shared_source(&sample);
        assert!(crate::interpreter::parsed_source_cache_len() > 0);
        assert!(crate::interpreter::probe_source_cache_len() > 0);

        super::clear_thread_local_compile_caches();
        assert_eq!(crate::interpreter::parsed_source_cache_len(), 0);
        assert_eq!(crate::interpreter::probe_source_cache_len(), 0);
    }

    #[test]
    fn compile_worker_streams_object_to_disk_and_returns_only_path() {
        let dir = tempfile::tempdir().unwrap();
        let temp_dir = dir.path().join("staging");
        let cache_dir = dir.path().join("cache");
        std::fs::create_dir_all(&temp_dir).unwrap();
        std::fs::create_dir_all(&cache_dir).unwrap();
        let cache_path = cache_dir.join("streamed.o");
        let source_path = std::path::PathBuf::from("src/streamed.spl");
        let payload = b"STREAMED_OBJ_BYTES".to_vec();

        let worker = super::PersistentCompileWorker::spawn(2 * 1024 * 1024).unwrap();
        let worker_tid = worker
            .run(|| Ok(std::thread::current().id()), 0)
            .unwrap();
        let caller_tid = std::thread::current().id();
        assert_ne!(worker_tid, caller_tid);

        let cache_path_clone = cache_path.clone();
        let returned_path = worker
            .run(
                move || {
                    let stored = super::store_compiled_object(
                        &temp_dir,
                        7,
                        Some(&cache_path_clone),
                        &payload,
                        &source_path,
                    )
                    .map_err(|(_, msg)| msg)?;
                    drop(payload);
                    Ok(stored)
                },
                0,
            )
            .unwrap();

        assert_eq!(returned_path, cache_path);
        assert_eq!(std::fs::read(&cache_path).unwrap(), b"STREAMED_OBJ_BYTES");
        assert!(!dir.path().join("staging").join("mod_7.o").exists());
    }
}

/// Find the matching `>` for a string starting with `<...>`, handling nested `<>`.
fn find_balanced_gt(s: &str) -> Option<usize> {
    if !s.starts_with('<') {
        return None;
    }
    let mut depth = 0i32;
    for (i, c) in s.char_indices() {
        if c == '<' {
            depth += 1;
        } else if c == '>' {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// Apply bootstrap source rewriting for the Rust seed compiler.
///
/// Handles: `?` stripping, `.?` -> `!= nil`, `fn()` types -> `any`,
/// `impl<>` stripping, `cli` block commenting, etc.
/// Bootstrap source normalization, applied ONLY when the pristine source
/// does not parse.
///
/// `apply_bootstrap_rewrite` is textual and cannot distinguish an optional
/// TYPE suffix (`[u8]?`) from the TRY OPERATOR on a variable or index
/// (`r?`, `xs[i]?`) — it deletes both, making `?` a silent no-op at those
/// sites. Gating on a real parse attempt sidesteps the ambiguity entirely:
/// modern sources (which parse) are passed through byte-for-byte, and only
/// genuinely-unparseable legacy sources get the lenient rewrite.
///
/// See doc/08_tracking/bug/
/// bootstrap_strip_optionals_eats_try_operator_2026-07-30.md.
fn bootstrap_rewrite_or_parse<'a>(
    source: &'a str,
    preserve_module_global_optional_calls: bool,
) -> (std::borrow::Cow<'a, str>, Option<simple_parser::ast::Module>) {
    if let Ok(ast) = simple_parser::Parser::new(source).parse() {
        return (std::borrow::Cow::Borrowed(source), Some(ast));
    }
    (
        std::borrow::Cow::Owned(apply_bootstrap_rewrite_for_target(
            source,
            preserve_module_global_optional_calls,
        )),
        None,
    )
}

#[cfg_attr(not(test), allow(dead_code))]
fn bootstrap_rewrite_if_unparseable(source: &str, preserve_module_global_optional_calls: bool) -> String {
    bootstrap_rewrite_or_parse(source, preserve_module_global_optional_calls)
        .0
        .into_owned()
}

fn apply_bootstrap_rewrite(source: &str) -> String {
    apply_bootstrap_rewrite_for_target(source, false)
}

fn apply_bootstrap_rewrite_for_target(source: &str, preserve_module_global_optional_calls: bool) -> String {
    // Protect `?` inside string literals from being stripped
    let mut s = crate::pipeline::module_loader::protect_question_marks_in_strings(source);

    // The freestanding module-global init pass runs after this rewrite and
    // needs the Optional type marker to split every `T? = function_call()`
    // declaration into its own startup symbol. Preserve only that top-level
    // shape; bootstrap normalization still strips Optional markers elsewhere.
    if preserve_module_global_optional_calls {
        s = s
            .split_inclusive('\n')
            .map(|chunk| {
                let (line, newline) = chunk.strip_suffix('\n').map_or((chunk, ""), |line| (line, "\n"));
                let is_module_global = !line.chars().next().is_some_and(char::is_whitespace)
                    && matches!(line.split_whitespace().next(), Some("var" | "val" | "static" | "const"));
                if !is_module_global {
                    return chunk.to_string();
                }
                let Some((declaration, initializer)) = line.split_once('=') else {
                    return chunk.to_string();
                };
                let initializer_trimmed = initializer.trim_start();
                let is_function_call = initializer_trimmed.find('(').is_some_and(|open| {
                    open > 0
                        && initializer_trimmed[..open]
                            .chars()
                            .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.' | ':'))
                });
                let declaration_trimmed = declaration.trim_end();
                if !declaration_trimmed.ends_with('?') || !is_function_call {
                    return chunk.to_string();
                }
                let type_without_optional = &declaration_trimmed[..declaration_trimmed.len() - 1];
                let spacing_before_equals = &declaration[declaration_trimmed.len()..];
                format!(
                    "{}\x00GLOBAL_OPTIONAL\x00{}={}{}",
                    type_without_optional, spacing_before_equals, initializer, newline
                )
            })
            .collect();
    }

    // Protect ?? (null coalesce) before stripping ? from types
    s = s.replace("??", "\x00COALESCE\x00");

    // Handle `.?` (optional chaining / nil-check) before general ? stripping.
    for pat in [".?:", ".?\n", ".?\r\n", ".? ", ".?\t", ".?)", ".?,", ".?]", ".?;"] {
        s = s.replace(pat, &format!(" != nil{}", &pat[2..]));
    }
    s = s.replace(".? =", " != nil =");
    if s.ends_with(".?") {
        let len = s.len();
        s.replace_range(len - 2.., " != nil");
    }

    // Strip `?` suffix from nullable types (Type? -> Type).
    //
    // ROOT FIX (bug simpleos_native_build_bare_len_dynamic_dispatch_symbol_collision,
    // 2026-07-16): this used to be a blind `s.replace(pat, &pat[1..])` over
    // every `"?" + terminator` pattern, with NO way to distinguish a genuine
    // optional-type suffix (`Type?`, `[T]?`) from the `?` TRY OPERATOR on a
    // call result (`f(args)?`). Under SIMPLE_BOOTSTRAP=1 (required for
    // --entry-closure/freestanding native-build) this silently ate the `?`
    // off of every `some_call(...)?` whose closing paren was immediately
    // followed by a stripped terminator (most commonly newline) — e.g.
    // `val resp = _vfs_request(VFS_READDIR, path)?` became
    // `val resp = _vfs_request(VFS_READDIR, path)`, so `resp` kept the raw
    // `Result<text,text>` wrapper instead of the unwrapped `text` payload.
    // `resp.len()` then qualified against the wrapper's own type name
    // ("Result.len", a method that doesn't exist) and fell through to
    // suffix-based symbol resolution, binding to an unrelated `.len()` in
    // the link (e.g. `BinaryWriter.len`) and crashing at runtime.
    //
    // A `?` immediately preceded by `)` is (in this grammar) always the Try
    // operator on a call/index result — a bare optional TUPLE type ending in
    // `)?` is not a supported/used pattern here — so skip stripping in that
    // one case and leave every other terminator pattern's behavior
    // unchanged (this still strips `Type?`, `[T]?`, etc.).
    {
        let terminators: &[&str] = &[" ", "\n", "\r\n", "\t", ",", ")", "]", ">", ":", "=", ";"];
        let bytes = s.as_bytes();
        // Operate on raw bytes (never re-encoding through `char`) so
        // multi-byte UTF-8 content (unicode identifiers, comments, string
        // literals) passes through untouched — only ASCII '?' bytes are
        // ever inspected or dropped below.
        let mut result: Vec<u8> = Vec::with_capacity(bytes.len());
        let mut i = 0;
        while i < bytes.len() {
            let c = bytes[i];
            if c == b'?' {
                let preceded_by_call_close = result.last() == Some(&b')');
                let matched_terminator = terminators.iter().any(|t| s[i + 1..].starts_with(*t));
                if matched_terminator && !preceded_by_call_close {
                    // Strip: drop the '?', keep the terminator for the next iteration.
                    i += 1;
                    continue;
                }
            }
            result.push(c);
            i += 1;
        }
        s = String::from_utf8(result).expect("byte-preserving rewrite stays valid UTF-8");
    }
    if s.ends_with('?') && !s.ends_with(")?") {
        s.pop();
    }

    // Restore ?? (null coalesce) operator
    s = s.replace("\x00COALESCE\x00", "??");

    // Restore module-global Optional markers after general type normalization.
    s = s.replace("\x00GLOBAL_OPTIONAL\x00", "?");

    // Restore `?` inside string literals
    s = s.replace("\x00QMARK\x00", "?");

    s = s.replace("/* complex expr */", "0");
    s = s.replace(" ~> ", " |> ");

    // Function-type parameters not yet supported in Rust parser.
    // Replace `fn(...)` type annotations with `any`.
    {
        let mut result = String::new();
        let bytes = s.as_bytes();
        let mut i = 0;
        let mut in_triple_quote = false;
        let mut in_single_quote = false;
        let mut in_comment = false;
        while i < bytes.len() {
            if !in_single_quote
                && !in_comment
                && i + 2 < bytes.len()
                && bytes[i] == b'"'
                && bytes[i + 1] == b'"'
                && bytes[i + 2] == b'"'
            {
                in_triple_quote = !in_triple_quote;
                result.push('"');
                result.push('"');
                result.push('"');
                i += 3;
                continue;
            }
            if in_triple_quote {
                result.push(bytes[i] as char);
                i += 1;
                continue;
            }
            if !in_comment && !in_single_quote && bytes[i] == b'"' {
                in_single_quote = true;
                result.push('"');
                i += 1;
                continue;
            }
            if in_single_quote {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    result.push(bytes[i] as char);
                    result.push(bytes[i + 1] as char);
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    in_single_quote = false;
                }
                result.push(bytes[i] as char);
                i += 1;
                continue;
            }
            if bytes[i] == b'#' {
                in_comment = true;
            }
            if in_comment {
                if bytes[i] == b'\n' {
                    in_comment = false;
                }
                result.push(bytes[i] as char);
                i += 1;
                continue;
            }
            let is_fn_type = i + 5 < bytes.len()
                && (bytes[i] == b':' || bytes[i] == b'=')
                && bytes[i + 1] == b' '
                && bytes[i + 2] == b'f'
                && bytes[i + 3] == b'n'
                && bytes[i + 4] == b'(';
            if !is_fn_type {
                result.push(bytes[i] as char);
                i += 1;
                continue;
            }
            result.push(bytes[i] as char);
            result.push(' ');
            let fn_start = i + 2;
            let mut depth = 0i32;
            let mut j = fn_start + 2;
            depth += 1;
            j += 1;
            while j < bytes.len() && depth > 0 {
                if bytes[j] == b'(' || bytes[j] == b'[' {
                    depth += 1;
                } else if bytes[j] == b')' || bytes[j] == b']' {
                    depth -= 1;
                }
                j += 1;
            }
            // End of the `fn(...)` parameter list (one past the closing paren).
            let params_end = j;
            if j + 4 <= bytes.len() && &s[j..j + 4] == " -> " {
                j += 4;
                let mut type_depth = 0i32;
                while j < bytes.len() {
                    let c = bytes[j];
                    if c == b'<' || c == b'(' || c == b'[' {
                        type_depth += 1;
                    } else if c == b'>' || c == b')' || c == b']' {
                        if type_depth > 0 {
                            type_depth -= 1;
                        } else {
                            break;
                        }
                    } else if type_depth == 0
                        && (c == b',' || c == b':' || c == b'\n' || c == b'\r' || c == b'#' || c == b' ')
                    {
                        break;
                    }
                    j += 1;
                }
            }
            if j < bytes.len() && bytes[j] == b':' {
                // `fn(...)` directly followed by `:` is a lambda EXPRESSION
                // (`run_fn: fn(m): body`, `val f = fn(m): body`), not a
                // function-type annotation. Preserve its parameter list —
                // emitting `fn()` here stripped lambda params, so the body's
                // param reads lowered to `GlobalLoad` (= nil/0 at runtime):
                // the stage4 `CompileContext.create_outlined_*` SIGSEGV.
                // Any ` -> Type` return annotation is still dropped (the
                // seed parser does not accept it in lambda headers).
                result.push_str(&s[fn_start..params_end]);
            } else {
                result.push_str("any");
            }
            i = j;
        }
        s = result;
    }
    // Bare `fn` as field type
    s = s.replace(": fn\n", ": any\n");
    s = s.replace(": fn\r\n", ": any\r\n");

    // `cli Name:` blocks are not supported -- comment out the entire block
    {
        let mut result = String::new();
        let mut in_cli_block = false;
        let mut cli_indent: Option<usize> = None;
        for line in s.lines() {
            let trimmed = line.trim_start();
            if trimmed.starts_with("cli ") && trimmed.contains(':') && !trimmed.starts_with('#') {
                in_cli_block = true;
                cli_indent = Some(line.len() - trimmed.len());
                result.push_str("# ");
                result.push_str(line);
                result.push('\n');
                continue;
            }
            if in_cli_block {
                let line_indent = line.len() - line.trim_start().len();
                if trimmed.is_empty() || line_indent > cli_indent.unwrap_or(0) {
                    result.push_str("# ");
                    result.push_str(line);
                    result.push('\n');
                    continue;
                } else {
                    in_cli_block = false;
                    cli_indent = None;
                }
            }
            result.push_str(line);
            result.push('\n');
        }
        if !s.ends_with('\n') && result.ends_with('\n') {
            result.pop();
        }
        s = result;
    }

    // Generic impl blocks: `impl<T, E> Type<T, E>:` -> `impl Type:`
    {
        let mut result = String::new();
        for line in s.lines() {
            let trimmed = line.trim_start();
            if trimmed.starts_with("impl<") {
                let indent = &line[..line.len() - trimmed.len()];
                let rest = &trimmed[4..];
                let after_generic = if let Some(gt) = find_balanced_gt(rest) {
                    &rest[gt + 1..]
                } else {
                    rest
                };
                let after_generic = after_generic.trim_start();
                let clean_type = if let Some(lt_pos) = after_generic.find('<') {
                    if let Some(rest_after) = after_generic.get(lt_pos..) {
                        if let Some(gt) = find_balanced_gt(rest_after) {
                            format!("{}{}", &after_generic[..lt_pos], &rest_after[gt + 1..])
                        } else {
                            after_generic.to_string()
                        }
                    } else {
                        after_generic.to_string()
                    }
                } else {
                    after_generic.to_string()
                };
                let clean_type = if let Some(w) = clean_type.find(" where ") {
                    format!("{}:", &clean_type[..w])
                } else {
                    clean_type
                };
                result.push_str(indent);
                result.push_str("impl ");
                result.push_str(&clean_type);
                result.push('\n');
            } else {
                result.push_str(line);
                result.push('\n');
            }
        }
        if !s.ends_with('\n') && result.ends_with('\n') {
            result.pop();
        }
        s = result;
    }

    s
}

#[cfg(test)]
mod bootstrap_rewrite_try_operator_tests {
    use super::{apply_bootstrap_rewrite, bootstrap_rewrite_if_unparseable};

    /// All three try-operator forms must survive the bootstrap path for a
    /// source the parser accepts. Regression test for the native-build half
    /// of doc/08_tracking/bug/
    /// bootstrap_strip_optionals_eats_try_operator_2026-07-30.md: the
    /// 2026-07-16 fix taught the textual rewrite to keep `f(x)?`, but `r?`
    /// and `xs[i]?` were still deleted, so `?` was a silent NO-OP there.
    #[test]
    fn parseable_source_keeps_all_try_operator_forms() {
        let call = "fn f() -> Result<i64, text>:\n    val v = call(1)?\n    Ok(v)\n";
        assert!(
            bootstrap_rewrite_if_unparseable(call, false).contains(")?"),
            "call form eaten"
        );

        let var = "fn f() -> Result<i64, text>:\n    val r = mk()\n    val h = r?\n    Ok(h)\n";
        assert!(
            bootstrap_rewrite_if_unparseable(var, false).contains("r?"),
            "var form eaten"
        );

        let index = "fn f() -> Result<i64, text>:\n    val v = xs[0]?\n    Ok(v)\n";
        assert!(
            bootstrap_rewrite_if_unparseable(index, false).contains("]?"),
            "index form eaten"
        );
    }

    /// Vacuity anchor: the RAW textual rewrite really does eat the var and
    /// index forms. If this ever starts passing, the gate above is no longer
    /// load-bearing and the test above could pass vacuously.
    #[test]
    fn raw_textual_rewrite_still_eats_var_and_index_forms() {
        let var = "fn f() -> Result<i64, text>:\n    val h = r?\n    Ok(h)\n";
        assert!(
            !apply_bootstrap_rewrite(var).contains("r?"),
            "raw rewrite unexpectedly preserved the var form — re-check whether the parse-first gate is still needed"
        );
        let index = "fn f() -> i64:\n    val v = xs[0]?\n    v\n";
        assert!(
            !apply_bootstrap_rewrite(index).contains("]?"),
            "raw rewrite unexpectedly preserved the index form"
        );
    }

    /// The behavior the rewrite EXISTS for must keep working: a source the
    /// current parser rejects still gets the lenient normalization, and
    /// legitimate optional TYPE suffixes are still stripped.
    #[test]
    fn unparseable_legacy_source_still_gets_optional_type_stripping() {
        // `fn f(x: i64) -> text?:` — optional return type the seed parser
        // cannot handle; must be normalized (and `[u8]?` fields with it).
        let legacy = "class C:\n    object_code: [u8]?\n\nfn f() -> text?:\n    ?\n";
        let out = bootstrap_rewrite_if_unparseable(legacy, false);
        assert!(
            simple_parser::Parser::new(legacy).parse().is_err(),
            "fixture must be unparseable for this test to exercise the fallback"
        );
        assert!(
            !out.contains("[u8]?"),
            "optional type suffix not stripped in fallback: {out}"
        );
    }
}

#[cfg(test)]
mod bootstrap_rewrite_tests {
    use super::{apply_bootstrap_rewrite, apply_bootstrap_rewrite_for_target};

    /// Lambda EXPRESSIONS (`fn(...)` followed by `:`) must keep their
    /// parameter list. Regression test for the stage4
    /// `CompileContext.create_outlined_*` SIGSEGV: `run_fn: fn(m): ...`
    /// was rewritten to `run_fn: fn(): ...`, so `m` lowered to a
    /// GlobalLoad (nil) instead of a parameter read.
    #[test]
    fn lambda_expr_in_named_struct_field_keeps_params() {
        let src = "val p = BackendPort(name: \"interp\", run_fn: fn(m): impl.process_module(m))\n";
        let out = apply_bootstrap_rewrite(src);
        assert!(out.contains("run_fn: fn(m): impl.process_module(m)"), "got: {out}");
    }

    #[test]
    fn lambda_expr_in_let_binding_keeps_params() {
        let src = "val f = fn(m): impl.process_module(m)\n";
        let out = apply_bootstrap_rewrite(src);
        assert!(out.contains("= fn(m): impl.process_module(m)"), "got: {out}");
    }

    #[test]
    fn lambda_expr_with_return_type_keeps_params_drops_ret() {
        let src = "val f = fn(m) -> i64: m + 1\n";
        let out = apply_bootstrap_rewrite(src);
        assert!(out.contains("= fn(m): m + 1"), "got: {out}");
    }

    /// Function-TYPE annotations (not followed by `:`) must still
    /// collapse to `any` for the seed parser.
    #[test]
    fn fn_type_annotation_still_becomes_any() {
        let src = "struct P:\n    run_fn: fn(Module) -> any\n    done: bool\n";
        let out = apply_bootstrap_rewrite(src);
        assert!(out.contains("run_fn: any\n"), "got: {out}");
    }

    /// Regression for 610b4572a32: a `?` immediately preceded by `)` is
    /// always the Try operator on a call result and must survive the
    /// nullable-type-suffix stripping pass. Table-driven over the shapes
    /// that previously lost their `?` (BinaryWriter.len fault repro:
    /// `val resp = _vfs_request(...)?` silently became
    /// `val resp = _vfs_request(...)`).
    #[test]
    fn try_operator_after_call_close_paren_survives_rewrite() {
        let cases: &[(&str, &str)] = &[
            ("fn g():\n    val r = f(x)?\n", "f(x)?"),
            ("fn g():\n    val r = f()?\n", "f()?"),
            ("fn g():\n    val r = obj.method(a, b)?\n", "obj.method(a, b)?"),
            // Nested call still ends in `)`, so the Try `?` right after it
            // must also survive.
            ("fn g():\n    val r = f(g(x))?\n", "f(g(x))?"),
            // `?` followed by other terminator characters (not just newline).
            ("fn g():\n    val items = [f(x)?, 1]\n", "f(x)?,"),
            ("fn g():\n    if f(x)?:\n        pass\n", "f(x)?:"),
        ];
        for (src, expect_contains) in cases {
            let out = apply_bootstrap_rewrite(src);
            assert!(
                out.contains(expect_contains),
                "Try operator after `)` must survive for {src:?}, got: {out}"
            );
        }
    }

    /// Unchanged behavior: optional-type suffix `?` (e.g. `[T]?`, `Type?`)
    /// is NOT preceded by `)`, so it must still be stripped exactly as
    /// before the 610b4572a32 fix.
    #[test]
    fn optional_type_suffix_still_stripped_when_not_preceded_by_call_close() {
        let cases: &[(&str, &str, &str)] = &[
            ("fn g() -> [T]?:\n    return []\n", "-> [T]:\n", "[T]?"),
            ("struct S:\n    field: Widget?\n", "field: Widget\n", "Widget?"),
        ];
        for (src, expect_contains, must_not_contain) in cases {
            let out = apply_bootstrap_rewrite(src);
            assert!(out.contains(expect_contains), "case {src:?} got: {out}");
            assert!(!out.contains(must_not_contain), "case {src:?} got: {out}");
        }
    }

    #[test]
    fn module_global_optional_call_type_survives_for_freestanding_init_split() {
        let src = "var first: Mutex? = mutex_new(0)\nfn use_local():\n    var local: Mutex? = mutex_new(0)\nvar second: Mutex? = mutex_new(0)\n";
        let out = apply_bootstrap_rewrite_for_target(src, true);
        assert!(out.contains("var first: Mutex? = mutex_new(0)"), "got: {out}");
        assert!(out.contains("var second: Mutex? = mutex_new(0)"), "got: {out}");
        assert!(out.contains("    var local: Mutex = mutex_new(0)"), "got: {out}");
        let hosted = apply_bootstrap_rewrite(src);
        assert!(
            !hosted.contains("Mutex?"),
            "hosted bootstrap behavior changed: {hosted}"
        );
    }

    /// Documents CURRENT (not necessarily desired) behavior: index-Try
    /// `dict[k]?` is preceded by `]`, not `)`, so it is NOT covered by the
    /// 610b4572a32 `)`-preceded special case and its `?` is still silently
    /// stripped today -- the same bug class as the fixed call-Try case, left
    /// open. Pin this so a future fix (or further regression) is caught by
    /// an intentional test update, not a silent behavior change.
    #[test]
    fn dict_index_try_operator_currently_stripped_documented_gap() {
        let src = "fn g():\n    val r = dict[k]?\n";
        let out = apply_bootstrap_rewrite(src);
        assert!(
            !out.contains("dict[k]?"),
            "current behavior: index-Try `?` (preceded by `]`) is still stripped: got {out}"
        );
        assert!(out.contains("dict[k]\n"), "got: {out}");
    }
}
fn qualify_native_struct_layouts(
    mir: &mut crate::mir::MirModule,
    module_prefix: &str,
    use_map: &std::collections::HashMap<String, String>,
    import_map: &std::collections::HashMap<String, String>,
    ambiguous_names: &std::collections::HashSet<String>,
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    vtable_type_owners: &std::collections::HashSet<String>,
    vtable_symbols: &std::collections::HashMap<String, String>,
) -> Result<(), String> {
    use crate::mir::MirInst;

    let local_names = mir.local_globals.clone();
    let resolve_exact_owner = |name: &str| -> Option<(String, bool)> {
        if local_names.contains(name) {
            return Some((format!("{module_prefix}__{name}"), true));
        }
        if let Some(owner) = use_map.get(name) {
            return Some((owner.clone(), false));
        }
        import_map.get(name).cloned().map(|owner| (owner, false))
    };

    // The backend's local vtable map and local StructInit must use the same
    // collision-free owner key as imported field accesses. Exported data names
    // include that owner so independently compiled providers cannot collide.
    for (_, owner_name, vtable_symbol, _, export_symbol) in &mut mir.vtable_impls {
        let bare_owner = owner_name.clone();
        // Primitive/generic impl targets (`impl Hash for text`/`i32`/`[T]`)
        // resolve to no local struct or import; keep the legacy
        // `{module_prefix}__{name}` ownership so the key matches the
        // consumer-side fallback in imports.rs pending_vtable_impls.
        let (owner, _) =
            resolve_exact_owner(&bare_owner).unwrap_or_else(|| (format!("{module_prefix}__{bare_owner}"), true));
        let trait_name = vtable_symbol
            .rsplit_once("__for__")
            .map(|(_, trait_name)| trait_name)
            .ok_or_else(|| format!("native object layout: malformed vtable symbol `{vtable_symbol}`"))?;
        *vtable_symbol = format!("__vtable__{owner}__for__{trait_name}").replace('.', "_dot_");
        *owner_name = owner;
        *export_symbol = true;
    }
    // A runtime struct type test `rt_struct_check_type(v, id)` compares with
    // the id the allocating `StructInit` hashes from its owner NAME, and that
    // name is qualified to `{module}__Name` below. Qualify the tested id the
    // same way, or every test of a native object misses: a class pattern on
    // an erased value, and the erased-receiver method dispatch
    // (doc/08_tracking/bug/erased_receiver_class_get_routed_to_rt_get_2026-12-09.md).
    let qualified_type_ids: std::collections::HashMap<i64, i64> = local_names
        .iter()
        .chain(use_map.keys())
        .chain(import_map.keys())
        .filter_map(|name| {
            resolve_exact_owner(name).map(|(owner, _)| {
                (
                    crate::codegen::shared::struct_runtime_type_id(name),
                    crate::codegen::shared::struct_runtime_type_id(&owner),
                )
            })
        })
        .collect();
    // The erased-receiver dispatch reads `rt_struct_type_id(v)` once and
    // compares it with each owner id (`BinOp::Eq`): those ids are qualified
    // the same way.
    for function in &mut mir.functions {
        let instructions = || function.blocks.iter().flat_map(|block| block.instructions.iter());
        let read_id_regs: std::collections::HashSet<crate::mir::VReg> = instructions()
            .filter_map(|instruction| match instruction {
                MirInst::Call {
                    dest: Some(dest),
                    target,
                    args,
                } if target.name() == "rt_struct_type_id" && args.len() == 1 => Some(*dest),
                _ => None,
            })
            .collect();
        let tested_id_regs: std::collections::HashSet<crate::mir::VReg> = instructions()
            .filter_map(|instruction| match instruction {
                MirInst::Call { target, args, .. } if target.name() == "rt_struct_check_type" && args.len() == 2 => {
                    Some(args[1])
                }
                MirInst::BinOp {
                    op: crate::hir::BinOp::Eq,
                    left,
                    right,
                    ..
                } if read_id_regs.contains(left) => Some(*right),
                _ => None,
            })
            .collect();
        if tested_id_regs.is_empty() {
            continue;
        }
        for block in &mut function.blocks {
            for instruction in &mut block.instructions {
                if let MirInst::ConstInt { dest, value } = instruction {
                    if tested_id_regs.contains(dest) {
                        if let Some(qualified) = qualified_type_ids.get(value) {
                            *value = *qualified;
                        }
                    }
                }
            }
        }
    }
    for init in mir.global_init_structs.values_mut() {
        if let Some(name) = init.struct_name.as_mut() {
            if let Some((owner, _)) = resolve_exact_owner(name) {
                if let Some(kind) = mir.type_value_kinds.get(name).copied() {
                    mir.type_value_kinds.entry(owner.clone()).or_insert(kind);
                }
                *name = owner;
            }
        }
    }
    for function in &mut mir.functions {
        for block in &mut function.blocks {
            for instruction in &mut block.instructions {
                match instruction {
                    MirInst::StructInit {
                        struct_name: Some(name),
                        vtable_symbol,
                        ..
                    } => {
                        if let Some((owner, _)) = resolve_exact_owner(name) {
                            if let Some(kind) = mir.type_value_kinds.get(name).copied() {
                                mir.type_value_kinds.entry(owner.clone()).or_insert(kind);
                            }
                            if vtable_type_owners.contains(&owner) {
                                let selected_symbol = vtable_symbols.get(&owner).cloned().ok_or_else(|| {
                                    format!(
                                        "native object layout: vtable-bearing type `{name}` has no provider vtable symbol"
                                    )
                                })?;
                                *vtable_symbol = Some(selected_symbol);
                            }
                            *name = owner;
                        } else if ambiguous_names.contains(name) {
                            let suffix = format!("__{name}");
                            let mut owners: Vec<String> = all_mangled
                                .get(name)
                                .into_iter()
                                .flatten()
                                .filter(|candidate| candidate.ends_with(&suffix))
                                .cloned()
                                .collect();
                            owners.sort();
                            owners.dedup();
                            if owners.len() > 1 {
                                return Err(format!(
                                    "native object layout: ambiguous constructor `{name}` has multiple providers; import it from an explicit module"
                                ));
                            }
                        }
                    }
                    MirInst::FieldGet {
                        owner_name: Some(name),
                        owner_has_vtable,
                        ..
                    }
                    | MirInst::FieldSet {
                        owner_name: Some(name),
                        owner_has_vtable,
                        ..
                    } => {
                        let base_name = name.split('<').next().unwrap_or(name.as_str()).to_string();
                        if let Some((owner, _)) =
                            resolve_exact_owner(name).or_else(|| resolve_exact_owner(&base_name))
                        {
                            *owner_has_vtable = Some(vtable_type_owners.contains(&owner));
                            *name = owner;
                        } else {
                            let suffix = format!("__{base_name}");
                            let mut matched_owners: Vec<String> = all_mangled
                                .get(&base_name)
                                .into_iter()
                                .flatten()
                                .filter(|candidate| candidate.ends_with(&suffix))
                                .cloned()
                                .collect();
                            matched_owners.sort();
                            matched_owners.dedup();
                            if matched_owners.is_empty() && !ambiguous_names.contains(&base_name) {
                                // The project-wide scan is exhaustive for trait
                                // implementations. An unresolved builtin/generic
                                // owner therefore has no native object header.
                                *owner_has_vtable = Some(false);
                            } else {
                                let mut candidate_layouts: Vec<bool> = matched_owners
                                    .iter()
                                    .map(|candidate| vtable_type_owners.contains(candidate))
                                    .collect();
                                candidate_layouts.sort_unstable();
                                candidate_layouts.dedup();
                                match candidate_layouts.as_slice() {
                                    [has_vtable] => *owner_has_vtable = Some(*has_vtable),
                                    [] => *owner_has_vtable = Some(false),
                                    _ => {
                                        return Err(format!(
                                            "native object layout: ambiguous owner `{name}` has incompatible header layouts; import it from an explicit module"
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    MirInst::FieldGet {
                        owner_name: None,
                        owner_has_vtable,
                        ..
                    }
                    | MirInst::FieldSet {
                        owner_name: None,
                        owner_has_vtable,
                        ..
                    } => {
                        // Do not fall back to the per-module numeric TypeId in
                        // whole-project native codegen. Erased/ANY accesses
                        // have no proof of a header; preserve legacy raw layout
                        // while making the decision authoritative and
                        // collision-free.
                        *owner_has_vtable = Some(false);
                    }
                    MirInst::AggregateCopy {
                        type_name,
                        owner_has_vtable,
                        deep_fields,
                        ..
                    } => {
                        *owner_has_vtable = Some(resolve_owner_has_vtable(
                            type_name.as_deref(),
                            &resolve_exact_owner,
                            ambiguous_names,
                            all_mangled,
                            vtable_type_owners,
                        )?);
                        if let Some(name) = type_name.as_mut() {
                            if let Some((owner, _)) = resolve_exact_owner(name) {
                                *name = owner;
                            }
                            mir.type_value_kinds.insert(name.clone(), true);
                        }
                        resolve_deep_field_vtables(
                            deep_fields,
                            &mut mir.type_value_kinds,
                            &resolve_exact_owner,
                            ambiguous_names,
                            all_mangled,
                            vtable_type_owners,
                        )?;
                    }
                    _ => {}
                }
            }
        }
    }

    Ok(())
}

/// Recursively resolve `owner_has_vtable` for every `AggregateFieldCopy` in
/// a deep-copy descriptor tree, using each field's OWN `type_name` — a
/// field's header-bearing-ness is a property of its own declared type, not
/// of the enclosing struct.
fn resolve_deep_field_vtables(
    deep_fields: &mut [crate::mir::AggregateFieldCopy],
    type_value_kinds: &mut std::collections::HashMap<String, bool>,
    resolve_exact_owner: &impl Fn(&str) -> Option<(String, bool)>,
    ambiguous_names: &std::collections::HashSet<String>,
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    vtable_type_owners: &std::collections::HashSet<String>,
) -> Result<(), String> {
    for field in deep_fields.iter_mut() {
        field.owner_has_vtable = Some(resolve_owner_has_vtable(
            field.type_name.as_deref(),
            resolve_exact_owner,
            ambiguous_names,
            all_mangled,
            vtable_type_owners,
        )?);
        if let Some(name) = field.type_name.as_mut() {
            if let Some((owner, _)) = resolve_exact_owner(name) {
                *name = owner;
            }
            type_value_kinds.insert(name.clone(), true);
        }
        resolve_deep_field_vtables(
            &mut field.nested,
            type_value_kinds,
            resolve_exact_owner,
            ambiguous_names,
            all_mangled,
            vtable_type_owners,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod aggregate_layout_tests {
    use super::*;
    use crate::mir::{AggregateFieldCopy, MirFunction, MirInst, MirModule, VReg};
    use std::collections::{HashMap, HashSet};

    #[test]
    fn shorthand_trait_inventory_preserves_receiver_header_in_copies() {
        let root = std::path::PathBuf::from("/tmp/shorthand-trait-layout/src");
        let sources = vec![
            (root.join("provider.spl"), concat!(
                "trait Probe:\n    fn read() -> i64\n\n",
                "struct Value(Probe):\n    first: i64\n    second: i64\n",
                "    fn read() -> i64:\n        self.second\n"
            ).to_string()),
            (root.join("plain.spl"), "struct Value:\n    first: i64\n    second: i64\n".to_string()),
        ];
        // Parse independently so a silently skipped malformed fixture cannot pass.
        for (_, source) in &sources {
            simple_parser::Parser::new(source).parse().unwrap();
        }
        let inventory = super::super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root);
        assert!(inventory.vtable_type_owners.contains("provider__Value"));
        assert!(!inventory.vtable_type_owners.contains("plain__Value"));
        assert_eq!(inventory.vtable_symbols.get("provider__Value").map(String::as_str),
                   Some("__vtable__provider__Value__for__Probe"));
        let mut mir = MirModule::new();
        mir.local_globals.insert("Value".to_string());
        let mut function = MirFunction::new("read".to_string(), crate::hir::TypeId::I64,
                                           simple_parser::ast::Visibility::Public);
        function.blocks[0].instructions.push(MirInst::AggregateCopy {
            dest: VReg(1), src: VReg(0), byte_size: 16,
            type_name: Some("Value".to_string()), owner_has_vtable: None, deep_fields: vec![],
        });
        mir.functions.push(function);
        qualify_native_struct_layouts(&mut mir, "provider", &HashMap::new(), &HashMap::new(),
            &HashSet::new(), &HashMap::new(), &inventory.vtable_type_owners,
            &inventory.vtable_symbols).unwrap();
        let MirInst::AggregateCopy { byte_size, owner_has_vtable, .. } =
            &mir.functions[0].blocks[0].instructions[0] else { panic!("expected copy") };
        assert_eq!(*byte_size, 16, "user payload size remains two words");
        assert_eq!(*owner_has_vtable, Some(true), "backend must retain the additional header word");
    }

    fn field(name: &str, nested: Vec<AggregateFieldCopy>) -> AggregateFieldCopy {
        AggregateFieldCopy {
            word_index: 0,
            byte_size: 8,
            type_name: Some(name.to_string()),
            owner_has_vtable: None,
            nested,
        }
    }

    #[test]
    fn aggregate_layout_resolves_local_and_imported_nested_headers() {
        let mut mir = MirModule::new();
        mir.local_globals.extend(["Outer".to_string(), "Plain".to_string()]);
        let mut function = MirFunction::new(
            "copy_receiver".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        function.blocks[0].instructions.push(MirInst::AggregateCopy {
            dest: VReg(1),
            src: VReg(0),
            byte_size: 8,
            type_name: Some("Outer".to_string()),
            owner_has_vtable: None,
            deep_fields: vec![field("Plain", vec![field("Inner", vec![])])],
        });
        mir.functions.push(function);
        let imports = HashMap::from([("Inner".to_string(), "provider__Inner".to_string())]);
        let owners = HashSet::from(["fixture__Outer".to_string(), "provider__Inner".to_string()]);
        qualify_native_struct_layouts(
            &mut mir,
            "fixture",
            &imports,
            &HashMap::new(),
            &HashSet::new(),
            &HashMap::new(),
            &owners,
            &HashMap::new(),
        )
        .unwrap();
        let MirInst::AggregateCopy {
            owner_has_vtable,
            deep_fields,
            ..
        } = &mir.functions[0].blocks[0].instructions[0]
        else {
            panic!("expected aggregate copy")
        };
        assert_eq!(*owner_has_vtable, Some(true));
        assert_eq!(deep_fields[0].owner_has_vtable, Some(false));
        assert_eq!(deep_fields[0].nested[0].owner_has_vtable, Some(true));
        assert_eq!(deep_fields[0].word_index, 0, "lowered field offsets stay unshifted");
    }

    /// The allocation's runtime type id is hashed from the qualified owner
    /// (`fixture__Bag`), so the id a type test compares with must be
    /// qualified the same way; an unrelated constant that equals the bare id
    /// is left alone.
    #[test]
    fn struct_type_test_id_is_qualified_like_the_allocation() {
        use crate::codegen::shared::struct_runtime_type_id;
        let mut mir = MirModule::new();
        mir.local_globals.insert("Bag".to_string());
        let mut function = MirFunction::new(
            "is_bag".to_string(),
            crate::hir::TypeId::BOOL,
            simple_parser::ast::Visibility::Public,
        );
        let bare = struct_runtime_type_id("Bag");
        let imported = struct_runtime_type_id("Tool");
        let insts = &mut function.blocks[0].instructions;
        insts.push(MirInst::ConstInt { dest: VReg(1), value: bare });
        insts.push(MirInst::Call {
            dest: Some(VReg(2)),
            target: crate::mir::CallTarget::from_name("rt_struct_check_type"),
            args: vec![VReg(0), VReg(1)],
        });
        // The erased-receiver dispatch shape: one id read, inline compares.
        insts.push(MirInst::Call {
            dest: Some(VReg(7)),
            target: crate::mir::CallTarget::from_name("rt_struct_type_id"),
            args: vec![VReg(0)],
        });
        insts.push(MirInst::ConstInt { dest: VReg(3), value: imported });
        insts.push(MirInst::BinOp {
            dest: VReg(4),
            op: crate::hir::BinOp::Eq,
            left: VReg(7),
            right: VReg(3),
        });
        insts.push(MirInst::ConstInt { dest: VReg(5), value: bare });
        insts.push(MirInst::StructInit {
            dest: VReg(6),
            type_id: crate::hir::TypeId::ANY,
            struct_name: Some("Bag".to_string()),
            vtable_symbol: None,
            struct_size: 8,
            field_offsets: vec![0],
            field_types: vec![crate::hir::TypeId::I64],
            field_values: vec![VReg(5)],
        });
        mir.functions.push(function);
        let imports = HashMap::from([("Tool".to_string(), "provider__Tool".to_string())]);
        qualify_native_struct_layouts(
            &mut mir,
            "fixture",
            &imports,
            &HashMap::new(),
            &HashSet::new(),
            &HashMap::new(),
            &HashSet::new(),
            &HashMap::new(),
        )
        .unwrap();
        let insts = &mir.functions[0].blocks[0].instructions;
        let const_value = |at: usize| match &insts[at] {
            MirInst::ConstInt { value, .. } => *value,
            other => panic!("expected ConstInt, got {other:?}"),
        };
        assert_eq!(const_value(0), struct_runtime_type_id("fixture__Bag"), "local owner id");
        assert_eq!(const_value(3), struct_runtime_type_id("provider__Tool"), "imported owner id, compared inline");
        assert_eq!(const_value(5), bare, "a constant that is not a tested id is untouched");
        let MirInst::StructInit { struct_name, .. } = &insts[6] else { panic!("expected StructInit") };
        assert_eq!(struct_name.as_deref(), Some("fixture__Bag"), "allocation is hashed from this name");
    }

    #[test]
    fn aggregate_layout_propagates_nested_ambiguity_errors() {
        let mut fields = vec![field("Plain", vec![field("Shared", vec![])])];
        let resolve = |name: &str| (name == "Plain").then(|| ("local__Plain".to_string(), true));
        let ambiguous = HashSet::from(["Shared".to_string()]);
        let candidates = HashMap::from([(
            "Shared".to_string(),
            vec!["a__Shared".to_string(), "b__Shared".to_string()],
        )]);
        let owners = HashSet::from(["a__Shared".to_string()]);
        let mut kinds = HashMap::new();
        let error =
            resolve_deep_field_vtables(&mut fields, &mut kinds, &resolve, &ambiguous, &candidates, &owners).unwrap_err();
        assert!(error.contains("Shared"));
        assert_eq!(fields[0].owner_has_vtable, Some(false));
        assert_eq!(fields[0].nested[0].owner_has_vtable, None);
    }
}

fn normalize_text_opt_or_parse<'a>(
    source: &'a str,
) -> (std::borrow::Cow<'a, str>, Option<simple_parser::ast::Module>) {
    if let Ok(ast) = simple_parser::Parser::new(source).parse() {
        (std::borrow::Cow::Borrowed(source), Some(ast))
    } else {
        (std::borrow::Cow::Owned(source.replace("text?", "text")), None)
    }
}

/// Non-bootstrap `text?` normalisation: keep the pristine source whenever it
/// parses; only fall back to the legacy `text?` -> `text` rewrite on failure.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn normalize_text_opt_if_unparseable(source: &str) -> String {
    normalize_text_opt_or_parse(source).0.into_owned()
}
