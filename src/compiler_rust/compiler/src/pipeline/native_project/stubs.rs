//! Stub object generation for unresolved symbols during linking.

use std::path::{Path, PathBuf};

use object::{Object, ObjectKind, ObjectSymbol};
use rayon::prelude::*;
use simple_common::target::TargetOS;

use super::{effective_target, ModuleImports};
use super::tools::{
    archive_create_command, find_archive_tool, find_c_compiler, find_runtime_library,
    external_tool_path, is_compiler_rt_builtin_symbol, is_system_symbol, is_system_symbol_for_target,
    nm_command, target_c_compiler, windows_gnu_target_flag,
};

pub(crate) fn is_inline_asm_symbol(symbol: &str) -> bool {
    symbol.trim_start_matches('_').starts_with("simple_asm_")
}

fn is_linker_provided_symbol(sym: &str, defined: &std::collections::HashSet<String>) -> bool {
    matches!(
        sym,
        "_sbss"
            | "_ebss"
            | "__bss_start"
            | "__bss_end"
            | "_stack_top"
            | "_stack_bottom"
            | "_kernel_start"
            | "_kernel_end"
            | "__heap_start"
            | "__heap_end"
            | "__global_pointer$"
    ) || (sym == "spl_start"
        && defined.iter().any(|defined_sym| {
            defined_sym == "spl_start" || defined_sym.ends_with("__spl_start") || defined_sym.ends_with("___start")
        }))
}

fn has_equivalent_defined_symbol(sym: &str, defined: &std::collections::HashSet<String>) -> bool {
    if defined.contains(sym) {
        return true;
    }
    if sym.contains("_dot_") {
        return defined.contains(&sym.replace("_dot_", "."));
    }
    if sym.contains('.') {
        return defined.contains(&sym.replace('.', "_dot_"));
    }
    false
}

fn is_optional_weak_hook_symbol(sym: &str) -> bool {
    let bare = sym.strip_prefix('_').unwrap_or(sym);
    matches!(
        sym,
        "spl_main"
            | "rt_set_args"
            | "__simple_runtime_init"
            | "__simple_runtime_shutdown"
            | "__simple_call_module_inits"
    ) || matches!(
        bare,
        // Optional C runtime weak / weak_import hooks guarded by NULL checks
        // and linked with `-Wl,-U,_<name>` on Mach-O (see linker.rs
        // MACOS_OPTIONAL_WEAK_RUNTIME_HOOKS). Never fabricate nil stubs for them.
        "worker_loop_entry"
            | "simple_note_user_threads_started"
            | "spl_immortal_registry_freeze_for_fork_child_v1"
            | "rt_heap_set_external_ptr_checker"
    )
}

/// Return true for runtime-lifecycle symbols emitted by the compiler's own
/// generated link objects rather than by external libraries.
///
/// `__simple_call_module_inits` is emitted with a real body by the init-caller
/// object (see `generate_init_caller`), and `__simple_runtime_init` /
/// `__simple_runtime_shutdown` are declared `__attribute__((weak))` in the
/// generated `_main_stub` and called only behind `if (sym) sym();` null-guards.
/// All three become resolvable (or safely NULL) at the final link, but the
/// stub-classification pass runs before those generated objects are in the link
/// set, so they appear undefined here. Exempt them so they are not counted as
/// "needs stub".
///
/// Mach-O prepends an extra leading underscore (`___simple_runtime_init`), so we
/// also check the once-stripped form (matching `is_system_symbol`'s convention).
fn is_compiler_provided_runtime_symbol(sym: &str) -> bool {
    fn matches_bare(name: &str) -> bool {
        name.starts_with("__simple_runtime_") || name == "__simple_call_module_inits"
    }
    let stripped = sym.strip_prefix('_').unwrap_or(sym);
    matches_bare(sym) || matches_bare(stripped)
}

fn is_runtime_owned_symbol(sym: &str) -> bool {
    sym.trim_start_matches('_').starts_with("rt_")
}

/// Escape hatch for the undefined-runtime-symbol verdict below. Named
/// separately from `linker/native_binary/stubs.rs`'s `SIMPLE_ALLOW_UNRESOLVED_RT`
/// so the two linker lanes can be bypassed independently.
pub(crate) const ALLOW_UNRESOLVED_RUNTIME_ENV: &str = "SIMPLE_ALLOW_UNRESOLVED_RUNTIME";

/// True for a symbol owned by the runtime rather than by application code.
///
/// `src/runtime/runtime.h` exports exactly two prefixes: `rt_` (802 declarations)
/// and `spl_` (99). Both are runtime property; an undefined reference to either
/// is a missing runtime implementation, never an optional application function.
/// Mach-O's extra leading underscore is stripped, matching `is_system_symbol`.
fn is_runtime_prefixed_symbol(sym: &str) -> bool {
    let bare = sym.trim_start_matches('_');
    bare.starts_with("rt_") || bare.starts_with("spl_")
}

/// Runtime symbols that are GENUINELY optional -- a build may legitimately link
/// without them because every call site is null-guarded or the symbol is a hook
/// supplied only by some hosts.
///
/// This is the allowlist mechanism for the fail-closed check. Adding a name here
/// is a claim that a NULL definition is CORRECT, not merely tolerable. Names that
/// are simply not implemented yet do NOT belong here -- implement them, or run
/// the bootstrap lane, which is exempt wholesale.
const RT_OPTIONAL_SYMBOLS: &[&str] = &[
    // Set only by hosts that pass argv through; call sites are `if (sym) sym();`.
    "rt_set_args",
];

/// Runtime symbols whose C ABI returns 0 on success (or mode fallback), so a
/// fabricated weak zero-returning stub would silently report success or corrupt
/// file permissions (`status_zero_callers_left_alone_2026-12-23`). Never stub.
fn is_status_zero_refused_rt_symbol(sym: &str) -> bool {
    let bare = sym.trim_start_matches('_');
    matches!(
        bare,
        "rt_snapshot_symlink_create_nofollow_v1"
            | "rt_snapshot_symlink_match_nofollow_v1"
            | "rt_snapshot_readonly_nofollow_v1"
            | "rt_linux_group_cancel_v1"
            | "rt_linux_group_parent_release_v1"
            | "rt_linux_group_stream_admit_v2"
            | "rt_linux_group_stream_release_inherited_v2"
            | "rt_linux_group_stream_collect_no_child_v2"
            | "rt_linux_group_stream_admit_profiled_v3"
            | "rt_linux_group_stream_verify_broker_profiled_v3"
            | "rt_process_validate_piped_ref_v1"
            | "rt_process_validate_piped_owned_v2"
            | "rt_process_validate_byte_endpoint_v1"
            | "rt_windows_private_publish_v1"
            | "rt_windows_private_file_write_v1"
            | "rt_sosix_directory_pair_revalidate_v1"
            | "rt_sosix_directory_pair_check_v1"
            | "rt_sosix_directory_pair_close_v1"
            | "rt_sosix_directory_pair_snapshot_v1"
            | "rt_file_mode"
    )
}

/// Core runtime symbols a bootstrap/stub-missing link must never weak-stub: a
/// fabricated body returns 0, which silently corrupts every value that flows
/// through it (e.g. a stale archive without `rt_option_float_bits` would make
/// every typed `f64?` read 0.0 or a denormal). Refuse the link instead.
fn is_unstubbable_core_runtime_symbol(sym: &str) -> bool {
    if is_status_zero_refused_rt_symbol(sym) {
        return true;
    }
    matches!(
        sym,
        "rt_enum_new"
            | "rt_enum_new_none"
            | "rt_enum_new_raw_f64"
            | "rt_is_none_variant"
            | "rt_enum_check_discriminant"
            | "rt_enum_check_variant"
            | "rt_try_is_absent"
            | "rt_enum_id"
            | "rt_enum_discriminant"
            | "rt_enum_payload"
            | "rt_enum_payload_tagged"
            | "rt_unwrap_or_trap_tagged"
            | "rt_enum_box_free"
            | "rt_option_release_local"
            | "rt_enum_release_fresh"
            | "rt_allocation_owner_identity_v1"
            | "rt_option_float_bits"
            | "rt_option_float_pack"
            | "rt_option_float_tag"
            | "rt_option_float_tagged"
            | "rt_float_option_release_word"
            | "rt_box_flat_i64_option_for_any"
            | "rt_box_flat_bool_option_for_any"
            | "rt_box_flat_f64_option_for_any"
            | "rt_box_tagged_option_for_any"
            | "rt_opt_f64_value_to_string"
            | "rt_mut_param_set"
            | "rt_mut_param_take"
    )
}

fn is_runtime_optional_symbol(sym: &str) -> bool {
    let bare = sym.trim_start_matches('_');
    RT_OPTIONAL_SYMBOLS.contains(&bare)
}

fn alias_gc_prelude(os: TargetOS) -> &'static str {
    if os == TargetOS::MacOS {
        ".subsections_via_symbols\n"
    } else {
        ""
    }
}

fn alias_gc_section(os: TargetOS, index: usize) -> String {
    match os {
        TargetOS::MacOS => String::new(),
        TargetOS::Windows => format!(".section .text$stub_{index},\"xr\"\n"),
        _ => format!(".section .text.stub_{index},\"ax\",@progbits\n"),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FreestandingUnresolvedMode {
    DeferToLinker,
    StrictPrecheck,
    EmitStubs,
}

fn freestanding_unresolved_mode() -> FreestandingUnresolvedMode {
    let no_stub_fallback = std::env::var("SIMPLE_NO_STUB_FALLBACK").as_deref() == Ok("1");
    let strict_precheck = std::env::var("SIMPLE_STRICT_FREESTANDING_PRECHECK").as_deref() == Ok("1");

    // The strict no-fallback contract is authoritative. Some legacy OS build
    // profiles still export SIMPLE_ALLOW_FREESTANDING_STUBS=1; allowing that
    // opt-in to win here silently fabricated weak return-zero definitions even
    // when the caller explicitly required a stub-free build. Defer by default
    // so section GC can discard dead references, or preserve the explicitly
    // requested eager precheck, but never enter EmitStubs.
    if no_stub_fallback {
        if strict_precheck {
            FreestandingUnresolvedMode::StrictPrecheck
        } else {
            FreestandingUnresolvedMode::DeferToLinker
        }
    } else if std::env::var("SIMPLE_ALLOW_FREESTANDING_STUBS").as_deref() == Ok("1") {
        FreestandingUnresolvedMode::EmitStubs
    } else if strict_precheck {
        FreestandingUnresolvedMode::StrictPrecheck
    } else {
        FreestandingUnresolvedMode::DeferToLinker
    }
}

// ---------------------------------------------------------------------------
// Fabricated-stub ratchet
//
// This guards ONE of the TWO fabrication sites: the FREESTANDING one
// (`generate_stub_object_freestanding`). The hosted twin `generate_stub_object`
// is a separate site that this ratchet has never seen -- it emits ASSEMBLY, not
// C, and its bodies return the TAGGED-NIL sentinel 3, not 0 (see
// `asm_helpers::asm_ret_nil`: `movq $3, %rax; retq`). Do not read the wording
// below as covering that path. It is now fail-closed on its own terms via
// SIMPLE_ALLOW_INTERNAL_STUBS.
//
// The weak nil-returning C bodies emitted below in THIS freestanding path
// (`__attribute__((weak)) __stub_i64 {wrap}(void) { return 0; }`) are the mechanism that once shipped a
// nil-returning `rt_array_copy` into a guest and silently shredded every array
// copy nine steps downstream.
//
// Unlike a post-link disassembly guard, this channel needs no classifier and
// can produce no false positives: it does not decide whether a body looks
// fabricated, it reports exactly the set of symbols this function is itself
// about to fabricate.
//
// The ratchet is per-entry and NEW-ONLY: existing debt is recorded in
// `config/freestanding_fabricated_stub_baseline.sdn` and does not fail the
// build, because the production freestanding link currently cannot link
// without these stubs. A symbol that is NOT in the entry's baseline fails the
// link.
// ---------------------------------------------------------------------------

/// Default location of the fabricated-stub baseline, overridable for tests.
fn fabricated_stub_baseline_path(project_root: &Path) -> PathBuf {
    if let Ok(p) = std::env::var("SIMPLE_FABRICATED_STUB_BASELINE") {
        if !p.is_empty() {
            return PathBuf::from(p);
        }
    }
    project_root.join("config/freestanding_fabricated_stub_baseline.sdn")
}

/// Per-entry baseline key: the output binary's basename.
///
/// Deliberately identical to `simpleos_entry_key` in
/// `src/compiler/70.backend/backend/llvm_native_link.spl`, so the two baseline
/// files key their rows the same way.
fn fabricated_stub_entry_key(output: &Path) -> String {
    output
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| output.to_string_lossy().to_string())
}

/// Parse `<entry-key> <symbol>` rows. `#` starts a comment; blank lines are
/// skipped. A malformed row is a hard error -- silently degrading to an empty
/// baseline would be a fail-open on the exact channel this file gates.
fn parse_fabricated_stub_baseline(text: &str) -> Result<std::collections::BTreeSet<(String, String)>, String> {
    let mut rows = std::collections::BTreeSet::new();
    for (lineno, raw) in text.lines().enumerate() {
        let line = match raw.find('#') {
            Some(i) => &raw[..i],
            None => raw,
        };
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() != 2 {
            return Err(format!(
                "fabricated-stub baseline line {}: expected `<entry-key> <symbol>`, got {:?}",
                lineno + 1,
                line
            ));
        }
        rows.insert((parts[0].to_string(), parts[1].to_string()));
    }
    Ok(rows)
}

/// Rewrite the rows for one entry, preserving comments and every other entry.
///
/// This IS the documented regeneration procedure
/// (`SIMPLE_FABRICATED_STUB_BASELINE_WRITE=1`), so the procedure recorded in
/// the baseline file cannot drift from what the code does.
fn rewrite_fabricated_stub_baseline(existing: &str, entry_key: &str, symbols: &[String]) -> String {
    let mut out = String::new();
    for raw in existing.lines() {
        let code = match raw.find('#') {
            Some(i) => &raw[..i],
            None => raw,
        };
        let first = code.split_whitespace().next();
        if first == Some(entry_key) {
            continue; // replaced below
        }
        out.push_str(raw);
        out.push('\n');
    }
    if !out.ends_with("\n\n") && !out.is_empty() {
        out.push('\n');
    }
    for sym in symbols {
        out.push_str(entry_key);
        out.push(' ');
        out.push_str(sym);
        out.push('\n');
    }
    out
}

/// Split the fabricated set into (already-baselined, NEW) for one entry.
fn partition_fabricated_against_baseline(
    rows: &std::collections::BTreeSet<(String, String)>,
    entry_key: &str,
    fabricated: &[String],
) -> (Vec<String>, Vec<String>) {
    let mut known = Vec::new();
    let mut new_syms = Vec::new();
    for sym in fabricated {
        if rows.contains(&(entry_key.to_string(), sym.clone())) {
            known.push(sym.clone());
        } else {
            new_syms.push(sym.clone());
        }
    }
    (known, new_syms)
}

/// Functions the compiler calls to release an object it proved dead, or to ask
/// whether it may. A body that returns 0 is a silent leak of every such object.
const RELEASE_FUNCTIONS: &[&str] = &[
    "rt_array_free",
    "rt_closure_release_fresh",
    "rt_closure_unscoped",
    "rt_enum_box_free",
    "rt_enum_release_fresh",
    "rt_float_option_release_word",
    "rt_float_release_fresh",
    "rt_float_release_fresh_unless_returned",
    "rt_float_unscoped_token",
    "rt_free",
    "rt_object_release_ok",
    "rt_object_unscoped",
    "rt_option_release_local",
    "rt_rc_release",
    "rt_string_builder_free",
    "rt_string_free",
    "rt_string_release_fresh",
    "rt_string_unscoped",
];

/// The text for a link that fabricates release functions, baselined or not.
fn fabricated_release_report(entry_key: &str, fabricated: &[String]) -> Option<String> {
    let names: Vec<&str> = fabricated
        .iter()
        .map(String::as_str)
        .filter(|name| RELEASE_FUNCTIONS.contains(name))
        .collect();
    (!names.is_empty()).then(|| {
        format!(
            "[E-FABRICATED-RELEASE]: '{}' has no {} -- the compiler calls these to free objects; \
             a stub that returns 0 leaks every one of them. Implement them in the target's runtime.",
            entry_key,
            names.join(", ")
        )
    })
}

/// Report every symbol about to be weak-stubbed, and fail on NEW ones.
///
/// Reporting is unconditional and names every symbol: silence is the defect
/// this guard exists to remove.
fn check_fabricated_stub_ratchet(project_root: &Path, output: &Path, fabricated: &[String]) -> Result<(), String> {
    let entry_key = fabricated_stub_entry_key(output);
    let baseline_path = fabricated_stub_baseline_path(project_root);
    let existing = std::fs::read_to_string(&baseline_path).unwrap_or_default();
    let rows = parse_fabricated_stub_baseline(&existing).map_err(|e| format!("{} ({})", e, baseline_path.display()))?;
    let entry_baselined = rows.iter().any(|(k, _)| k == &entry_key);
    let (known, new_syms) = partition_fabricated_against_baseline(&rows, &entry_key, fabricated);

    eprintln!(
        "Fabricated freestanding stubs: {} symbol(s) for entry '{}' -- weak bodies that RETURN 0 \
         (baseline {}: {} known, {} new)",
        fabricated.len(),
        entry_key,
        baseline_path.display(),
        known.len(),
        new_syms.len()
    );
    for sym in &known {
        eprintln!("  FABRICATED     {} {}", entry_key, sym);
    }
    for sym in &new_syms {
        eprintln!("  FABRICATED-NEW {} {}", entry_key, sym);
    }

    // A warning, never a verdict: the rules below decide, and they already fail
    // a new symbol on a baselined entry and any symbol on an unbaselined strict one.
    if let Some(msg) = fabricated_release_report(&entry_key, fabricated) {
        eprintln!("warning{}", msg);
    }

    if std::env::var("SIMPLE_FABRICATED_STUB_BASELINE_WRITE").as_deref() == Ok("1") {
        let updated = rewrite_fabricated_stub_baseline(&existing, &entry_key, fabricated);
        if let Some(parent) = baseline_path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        std::fs::write(&baseline_path, updated)
            .map_err(|e| format!("write fabricated-stub baseline {}: {e}", baseline_path.display()))?;
        eprintln!(
            "Fabricated-stub baseline REWRITTEN for entry '{}': {} row(s) -> {}",
            entry_key,
            fabricated.len(),
            baseline_path.display()
        );
        return Ok(());
    }

    if !entry_baselined {
        // A never-measured entry has no debt record. Failing here would break
        // every freestanding entry that has not been baselined yet, so this
        // reports loudly instead -- escalate with the strict env var.
        let msg = format!(
            "fabricated-stub baseline has NO rows for entry '{}'; {} symbol(s) fabricated unmeasured. \
             Baseline it with SIMPLE_FABRICATED_STUB_BASELINE_WRITE=1 on this exact build.",
            entry_key,
            fabricated.len()
        );
        if std::env::var("SIMPLE_STRICT_FABRICATED_STUB_RATCHET").as_deref() == Ok("1") {
            return Err(msg);
        }
        eprintln!("WARNING: {}", msg);
        return Ok(());
    }

    if !new_syms.is_empty() {
        return Err(format!(
            "freestanding link would FABRICATE {} symbol(s) not in the baseline for entry '{}': {}. \
             These get weak bodies that return 0 on this freestanding path (the hosted \
             path returns the tagged-nil sentinel 3 instead), which silently corrupts every caller. \
             Implement them, or -- only if nil is genuinely the correct answer -- re-baseline with \
             SIMPLE_FABRICATED_STUB_BASELINE_WRITE=1 and justify it in {}.",
            new_syms.len(),
            entry_key,
            new_syms.join(", "),
            baseline_path.display()
        ));
    }
    Ok(())
}

/// Platform C symbols that must never be satisfied by a same-named Simple
/// function.
///
/// `resolve_defined_suffix_alias`'s last fallback matches a BARE symbol (one
/// with no `__`, i.e. a plain C identifier) against any defined Simple symbol
/// ending in `__<name>`. That is right for an undecorated Simple symbol and
/// catastrophic for a libc/winsock one, because the names collide by
/// coincidence and the suffix match cannot tell them apart.
///
/// Measured 2026-09-27 on the Windows Stage 2 link: an undefined reference to
/// winsock's `select` resolved to
/// `lib__nogc_async_mut__async__combinators__select`, and the generated alias
///
/// ```asm
/// .globl select
/// select:
///   jmp lib__nogc_async_mut__async__combinators__select
/// ```
///
/// crashed ld.lld 23.1.0 in `checkAndSetWeakAlias` against ws2_32's own
/// `select`. The crash was the lucky outcome: had it linked, every socket
/// `select()` call would have jumped into an async combinator.
///
/// These names must come from the platform's import library. Returning `None`
/// here leaves the reference unresolved for the real provider to satisfy,
/// which is the correct outcome, not a regression.
const PLATFORM_C_SYMBOLS: &[&str] = &[
    // winsock / POSIX sockets -- the family that produced the measured bug
    "select", "accept", "bind", "connect", "listen", "send", "recv", "sendto",
    "recvfrom", "shutdown", "socket", "getsockopt", "setsockopt", "poll",
    // libc names a Simple module could plausibly also define
    "read", "write", "open", "close", "seek", "flush", "abort", "exit",
    "malloc", "free", "realloc", "calloc", "signal", "raise", "time", "clock",
    "remove", "rename", "system", "getenv", "sleep", "wait", "kill", "pipe",
    "fork", "exec", "stat", "link", "unlink", "chmod", "chown", "access",
];

pub(crate) fn resolve_defined_suffix_alias(sym: &str, defined: &std::collections::HashSet<String>) -> Option<String> {
    if is_runtime_owned_symbol(sym) {
        return None;
    }
    if PLATFORM_C_SYMBOLS.contains(&sym) {
        return None;
    }

    let sanitized = sym.replace('.', "_dot_");
    let unique_suffix = |suffix: &str| {
        let mut matches = defined
            .iter()
            .filter(|candidate| candidate.as_str() != sym)
            // Reserved C/platform symbols (notably libc __assert) are not
            // Simple module owners, even when their tail matches a bare call.
            .filter(|candidate| !candidate.starts_with("__"))
            .filter(|candidate| {
                let normalized = candidate.replace('.', "_dot_");
                normalized.strip_suffix(suffix).is_some_and(|owner| !owner.is_empty())
            });
        let first = matches.next().cloned();
        if matches.next().is_none() {
            first
        } else {
            None
        }
    };

    if sanitized.contains("__") {
        if let Some(exact_module_match) = unique_suffix(&format!("__{}", sanitized)) {
            return Some(exact_module_match);
        }
        if let Some(decorated) = sanitized.strip_prefix('_') {
            return unique_suffix(&format!("__{}", decorated));
        }
        return None;
    }

    let tail = sanitized.rsplit("__").next().unwrap_or(sanitized.as_str());
    unique_suffix(&format!("__{}", tail)).or_else(|| {
        tail.strip_prefix('_')
            .and_then(|decorated| unique_suffix(&format!("__{}", decorated)))
    })
}

/// A bare undefined name has no provenance: it may be a C import even when a
/// Simple function with the same tail exists. Windows linking must fail closed
/// instead of manufacturing an alias for that ambiguous name.
pub(crate) fn resolve_windows_compat_alias(sym: &str, defined: &std::collections::HashSet<String>) -> Option<String> {
    if !sym.contains("__") {
        return None;
    }
    resolve_defined_suffix_alias(sym, defined)
}

/// The bare Simple function name of a mangled pure-Simple module symbol.
///
/// Pure-Simple symbols are mangled `<module_prefix>__<fn_name>` where the module
/// prefix itself uses `__` as its path separator (`lib__common__text__trim`), so
/// the function name is everything after the LAST `__`. Returns `None` for any
/// symbol that is not a pure-Simple module symbol (notably every `rt_*` extern,
/// which this check must not disturb).
pub(crate) fn simple_module_symbol_tail(sym: &str) -> Option<&str> {
    if !(sym.starts_with("lib__") || sym.starts_with("os__")) {
        return None;
    }
    let tail = sym.rsplit("__").next()?;
    if tail.is_empty() {
        None
    } else {
        Some(tail)
    }
}

/// Report undefined pure-Simple module symbols that are defined in the same link
/// under a different module prefix — the stale-object-cache signature.
///
/// Low false positive by construction: a dangling `lib__A__f` reference is a
/// defect in every case (it can only ever become a fabricated nil stub), and the
/// presence of a live `lib__B__f` in the same link names the module it moved to.
fn stale_module_move_report(needs_stub: &[String], defined: &std::collections::HashSet<String>) -> Option<String> {
    use std::collections::HashMap;

    // tail -> defined mangled symbols sharing that bare function name.
    let mut defined_by_tail: HashMap<&str, Vec<&str>> = HashMap::new();
    for sym in defined {
        if let Some(tail) = simple_module_symbol_tail(sym) {
            defined_by_tail.entry(tail).or_default().push(sym.as_str());
        }
    }

    let mut findings: Vec<String> = Vec::new();
    for sym in needs_stub {
        let Some(tail) = simple_module_symbol_tail(sym) else {
            continue;
        };
        let Some(providers) = defined_by_tail.get(tail) else {
            continue;
        };
        let mut elsewhere: Vec<&str> = providers
            .iter()
            .copied()
            .filter(|candidate| *candidate != sym.as_str())
            .collect();
        if elsewhere.is_empty() {
            continue;
        }
        elsewhere.sort_unstable();
        findings.push(format!("  {sym}\n      moved to: {}", elsewhere.join(", ")));
    }

    if findings.is_empty() {
        return None;
    }
    findings.sort();
    Some(format!(
        "stale object cache detected: {} undefined pure-Simple module symbol(s) are \
defined in this same link under a different module prefix.\n{}\n\
This means a cached object compiled against the OLD provider module was reused \
after the function moved modules. Linking it would fabricate a weak nil stub for \
the dead name and every call site would silently return nil (0 on the freestanding \
path, the tagged-nil sentinel 3 on the hosted path)/false.\n\
Fix: rebuild with a clean object cache (--clean, or delete the native cache \
objects directory). If this survives a clean build the reference is genuinely \
dangling and the source must be repaired.",
        findings.len(),
        findings.join("\n")
    ))
}

/// Refuse a freestanding weak stub for every unresolved pure-Simple module
/// symbol. A missing `lib__*` or `os__*` provider is a closure failure, not a
/// runtime compatibility symbol: fabricating a nil-returning body would turn a
/// deterministic link error into silent kernel behavior.
fn unresolved_simple_module_closure_report(
    needs_stub: &[String],
    defined: &std::collections::HashSet<String>,
) -> Option<String> {
    if let Some(report) = stale_module_move_report(needs_stub, defined) {
        return Some(report);
    }
    let mut missing: Vec<&str> = needs_stub
        .iter()
        .filter_map(|symbol| simple_module_symbol_tail(symbol).map(|_| symbol.as_str()))
        .collect();
    if missing.is_empty() {
        return None;
    }
    missing.sort_unstable();
    Some(format!(
        "freestanding link refused: {} pure-Simple module closure symbol(s) are undefined:\n  {}\n\
A `lib__*` or `os__*` symbol must be supplied by the kernel closure; refusing to \
fabricate a weak nil-returning stub.",
        missing.len(),
        missing.join("\n  ")
    ))
}

/// Emit freestanding C trap definitions for unresolved symbols.
///
/// A missing runtime function must never answer 0/nil silently (decision of
/// 2026-12-04): each weak stub records its exact symbol name and halts via
/// `rt_panic` (when defined in the link set), `serial_puts` (when defined in
/// the link set), and `__builtin_trap()` + an infinite halt loop.
pub(crate) fn freestanding_unresolved_stub_source(
    unresolved: &[String],
    defined: &std::collections::HashSet<String>,
) -> String {
    if unresolved.is_empty() {
        return String::new();
    }
    let has_rt_panic = defined.contains("rt_panic");
    let has_serial_puts = !has_rt_panic && defined.contains("serial_puts");
    let mut code = String::new();
    code.push_str("volatile const char *__simple_freestanding_missing_symbol = 0;\n");
    if has_rt_panic {
        code.push_str("extern void rt_panic(const char *msg, __stub_i64 len);\n");
    } else if has_serial_puts {
        code.push_str("extern void serial_puts(const char *msg);\n");
    }
    code.push_str(
        "static __attribute__((noreturn, cold, noinline)) void __simple_freestanding_missing_trap(\n\
         \x20   const char *msg,\n\
         \x20   __stub_i64 msg_len,\n\
         \x20   const char *name\n\
         ) {\n\
         \x20   (void)msg;\n\
         \x20   (void)msg_len;\n\
         \x20   __simple_freestanding_missing_symbol = name;\n",
    );
    if has_rt_panic {
        code.push_str("    rt_panic(msg, msg_len);\n");
    } else if has_serial_puts {
        code.push_str("    serial_puts(\"[PANIC] \");\n    serial_puts(msg);\n    serial_puts(\"\\n\");\n");
    }
    code.push_str("    __builtin_trap();\n    for (;;) {}\n}\n\n");
    for (i, sym) in unresolved.iter().enumerate() {
        let wrapper = format!("__stub_fs_{}", i);
        let msg = format!("freestanding target has no {sym}");
        let msg_len = msg.len();
        code.push_str(&format!(
            "__attribute__((weak)) __stub_i64 {wrap}(void) __asm__(\"{sym}\");\n\
             __attribute__((weak)) __stub_i64 {wrap}(void) {{\n\
             \x20   __simple_freestanding_missing_trap(\"{msg}\", {msg_len}, \"{sym}\");\n\
             }}\n\n",
            wrap = wrapper,
            sym = sym,
            msg = msg,
            msg_len = msg_len
        ));
    }
    code
}

/// Generate a legacy stub object file for a FREESTANDING (cross) target.
///
/// Unlike `generate_stub_object`, this does not emit asm using host instructions
/// and does not scan host system libraries. It discovers unresolved symbols across
/// the provided `object_paths` (and any boot objects), filters out symbols defined
/// elsewhere in that same object set. By default this now defers unresolved
/// enforcement to the real linker, which can apply section GC and report only
/// live failures. Set `SIMPLE_STRICT_FREESTANDING_PRECHECK=1` to restore the old
/// eager-failure mode, or `SIMPLE_ALLOW_FREESTANDING_STUBS=1` to emit weak
/// legacy stubs while debugging incomplete ports.
pub(crate) fn generate_stub_object_freestanding(
    temp_dir: &Path,
    object_paths: &[PathBuf],
    boot_objects: &[PathBuf],
    triple: &str,
    march: &str,
    mabi: &str,
    project_root: &Path,
    output: &Path,
) -> Result<Option<PathBuf>, String> {
    use std::collections::{BTreeSet, HashSet};

    fn scan_nm_defined_undefined(path: &Path) -> Option<(HashSet<String>, BTreeSet<String>)> {
        let output = nm_command().ok()?.arg("-g").arg("-p").arg(external_tool_path(path)).output().ok()?;
        if !output.status.success() {
            return None;
        }
        let mut defined = HashSet::new();
        let mut undefined = BTreeSet::new();
        let stdout = String::from_utf8_lossy(&output.stdout);
        for line in stdout.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            match parts.as_slice() {
                [sym_type, name] if *sym_type == "U" => {
                    undefined.insert((*name).to_string());
                }
                [_addr, sym_type, name] if *sym_type != "U" => {
                    defined.insert((*name).to_string());
                }
                _ => {}
            }
        }
        Some((defined, undefined))
    }

    let mut defined: HashSet<String> = HashSet::new();
    let mut undefined: BTreeSet<String> = BTreeSet::new();

    // Scan both Simple object_paths AND any boot_objects (boot .c/.s may define
    // or reference symbols that must not be stubbed over).
    let scan_paths: Vec<PathBuf> = object_paths.iter().chain(boot_objects.iter()).cloned().collect();
    let worker_count = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    if worker_count <= 1 || scan_paths.len() < 16 {
        for path in &scan_paths {
            if let Some((local_defined, local_undefined)) = scan_nm_defined_undefined(path) {
                defined.extend(local_defined);
                undefined.extend(local_undefined);
            }
        }
    } else {
        let chunk_size = scan_paths.len().div_ceil(worker_count);
        let mut handles = Vec::new();
        for chunk in scan_paths.chunks(chunk_size.max(1)) {
            let chunk_paths = chunk.to_vec();
            handles.push(std::thread::spawn(move || {
                let mut local_defined = HashSet::new();
                let mut local_undefined = BTreeSet::new();
                for path in &chunk_paths {
                    if let Some((defined, undefined)) = scan_nm_defined_undefined(path) {
                        local_defined.extend(defined);
                        local_undefined.extend(undefined);
                    }
                }
                (local_defined, local_undefined)
            }));
        }
        for handle in handles {
            if let Ok((local_defined, local_undefined)) = handle.join() {
                defined.extend(local_defined);
                undefined.extend(local_undefined);
            }
        }
    }

    // Only stub symbols that are genuinely unresolved in the link set.
    // Exclude obvious system/dyld/C++ runtime mangled names.
    let needs_stub: Vec<String> = undefined
        .into_iter()
        .filter(|s| !has_equivalent_defined_symbol(s, &defined))
        .filter(|s| !s.is_empty())
        .filter(|s| {
            s.chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$' || c == '.')
        })
        .filter(|s| !s.starts_with("_dyld_"))
        .filter(|s| !s.starts_with("_ZSt") && !s.starts_with("_ZNSt"))
        .filter(|s| !is_system_symbol(s))
        .filter(|s| !is_compiler_rt_builtin_symbol(s))
        .filter(|s| !is_linker_provided_symbol(s, &defined))
        .filter(|s| s != "main" && s != "_main")
        .collect();

    // Pure-Simple closure consistency check (runs BEFORE the unresolved-mode
    // match, so `DeferToLinker` / `EmitStubs` cannot swallow it).
    //
    // An undefined `lib__*` / `os__*` symbol whose bare function name IS defined
    // in this very same link under a DIFFERENT module prefix is unambiguous
    // evidence that a cached object compiled against the OLD provider module
    // survived a cross-module symbol move. Left alone, the stub generator
    // fabricates an 8-byte weak nil body for the dead name and every call site
    // in the stale object silently receives 0/false with no link error — the
    // same fail-open shape as a nil-returning `rt_*` stub.
    //
    // This is a cheap backstop for the dependency-aware object cache key
    // (`cross_module_layout_fingerprint` in `native_project::mod`): it catches
    // the class even if a future key change regresses. It deliberately does NOT
    // touch the `rt_*` channels.
    if let Some(report) = unresolved_simple_module_closure_report(&needs_stub, &defined) {
        return Err(report);
    }

    let mut compat_symbols = BTreeSet::new();
    let mut unresolved = Vec::new();
    for sym in needs_stub {
        match sym.as_str() {
            "i64.max" | "i64.min" | "str.repeat" | "bytes_to_u16_le" | "bytes_to_u16_be" | "bytes_to_u32_le"
            | "bytes_to_u32_be" | "rt_str_hash" | "rt_range" | "rt_value_bool" | "rt_unwrap_or_self" | "rt_is_none"
            | "rt_is_some" => {
                compat_symbols.insert(sym);
            }
            _ => unresolved.push(sym),
        }
    }

    eprintln!(
        "Freestanding unresolved symbol check: {} unexpected symbol(s)",
        unresolved.len() + compat_symbols.len()
    );
    if std::env::var("SIMPLE_TRACE_STUBS").is_ok() {
        for s in unresolved.iter().chain(compat_symbols.iter()).take(20) {
            eprintln!("  STUB: {}", s);
        }
        let total = unresolved.len() + compat_symbols.len();
        if total > 20 {
            eprintln!("  ... ({} more)", total - 20);
        }
    }

    if unresolved.is_empty() && compat_symbols.is_empty() {
        return Ok(None);
    }
    let unresolved_mode = freestanding_unresolved_mode();
    match unresolved_mode {
        FreestandingUnresolvedMode::DeferToLinker => {
            eprintln!(
                "Freestanding unresolved precheck deferred to linker: {} candidate symbol(s)",
                unresolved.len()
            );
            if compat_symbols.is_empty() {
                return Ok(None);
            }
        }
        FreestandingUnresolvedMode::StrictPrecheck => {
            if unresolved.is_empty() {
                // Only compatibility aliases remain; emit them below rather than
                // failing the precheck on an empty unresolved set.
            } else {
                return Err(format!(
                    "freestanding link has unexpected unresolved symbol(s): {}",
                    unresolved.join(", ")
                ));
            }
        }
        FreestandingUnresolvedMode::EmitStubs => {}
    }

    let stub_c = temp_dir.join("_stubs_freestanding.c");
    let mut code = String::from(
        "/* Auto-generated freestanding stubs — weak trap definitions stop and name the missing function */\n",
    );
    code.push_str("typedef long long __stub_i64;\n\n");
    if compat_symbols.contains("str.repeat") {
        code.push_str(
            "__stub_i64 lib__common__string_core__str_repeat(__stub_i64, __stub_i64);\n\
             __stub_i64 __stub_compat_str_repeat(__stub_i64 s, __stub_i64 count) __asm__(\"str.repeat\");\n\
             __stub_i64 __stub_compat_str_repeat(__stub_i64 s, __stub_i64 count) {\n\
                 return lib__common__string_core__str_repeat(s, count);\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("i64.max") {
        code.push_str(
            "__stub_i64 __stub_compat_i64_max(__stub_i64 a, __stub_i64 b) __asm__(\"i64.max\");\n\
             __stub_i64 __stub_compat_i64_max(__stub_i64 a, __stub_i64 b) {\n\
                 return a >= b ? a : b;\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("i64.min") {
        code.push_str(
            "__stub_i64 __stub_compat_i64_min(__stub_i64 a, __stub_i64 b) __asm__(\"i64.min\");\n\
             __stub_i64 __stub_compat_i64_min(__stub_i64 a, __stub_i64 b) {\n\
                 return a <= b ? a : b;\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("bytes_to_u16_le") {
        code.push_str(
            "unsigned short __stub_compat_bytes_to_u16_le(unsigned char b0, unsigned char b1) __asm__(\"bytes_to_u16_le\");\n\
             unsigned short __stub_compat_bytes_to_u16_le(unsigned char b0, unsigned char b1) {\n\
                 return (unsigned short)(((unsigned short)b1 << 8) | (unsigned short)b0);\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("bytes_to_u16_be") {
        code.push_str(
            "unsigned short __stub_compat_bytes_to_u16_be(unsigned char b0, unsigned char b1) __asm__(\"bytes_to_u16_be\");\n\
             unsigned short __stub_compat_bytes_to_u16_be(unsigned char b0, unsigned char b1) {\n\
                 return (unsigned short)(((unsigned short)b0 << 8) | (unsigned short)b1);\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("bytes_to_u32_le") {
        code.push_str(
            "unsigned int __stub_compat_bytes_to_u32_le(unsigned char b0, unsigned char b1, unsigned char b2, unsigned char b3) __asm__(\"bytes_to_u32_le\");\n\
             unsigned int __stub_compat_bytes_to_u32_le(unsigned char b0, unsigned char b1, unsigned char b2, unsigned char b3) {\n\
                 return ((unsigned int)b0) | ((unsigned int)b1 << 8) | ((unsigned int)b2 << 16) | ((unsigned int)b3 << 24);\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("bytes_to_u32_be") {
        code.push_str(
            "unsigned int __stub_compat_bytes_to_u32_be(unsigned char b0, unsigned char b1, unsigned char b2, unsigned char b3) __asm__(\"bytes_to_u32_be\");\n\
             unsigned int __stub_compat_bytes_to_u32_be(unsigned char b0, unsigned char b1, unsigned char b2, unsigned char b3) {\n\
                 return ((unsigned int)b3) | ((unsigned int)b2 << 8) | ((unsigned int)b1 << 16) | ((unsigned int)b0 << 24);\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("rt_str_hash") {
        code.push_str(
            "__stub_i64 __stub_compat_rt_str_hash(__stub_i64 s) __asm__(\"rt_str_hash\");\n\
             __stub_i64 __stub_compat_rt_str_hash(__stub_i64 s) {\n\
                 const unsigned long long offset = 14695981039346656037ULL;\n\
                 const unsigned long long prime = 1099511628211ULL;\n\
                 const unsigned char* p = (const unsigned char*)(unsigned long long)s;\n\
                 unsigned long long h = offset;\n\
                 if (!p) {\n\
                     return (__stub_i64)h;\n\
                 }\n\
                 while (*p) {\n\
                     h ^= (unsigned long long)(*p++);\n\
                     h *= prime;\n\
                 }\n\
                 return (__stub_i64)h;\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("rt_range") {
        code.push_str(
            "__stub_i64 rt_array_new(__stub_i64 cap);\n\
             signed char rt_array_push(__stub_i64 arr, __stub_i64 val);\n\
             __stub_i64 __stub_compat_rt_range(__stub_i64 start, __stub_i64 end) __asm__(\"rt_range\");\n\
             __stub_i64 __stub_compat_rt_range(__stub_i64 start, __stub_i64 end) {\n\
                 if (end <= start) return rt_array_new(0);\n\
                 __stub_i64 result = rt_array_new(end - start);\n\
                 if (result == 3) return result;\n\
                 for (__stub_i64 value = start; value < end; value++) {\n\
                     (void)rt_array_push(result, value << 3);\n\
                 }\n\
                 return result;\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("rt_value_bool") {
        code.push_str(
            "__stub_i64 __stub_compat_rt_value_bool(unsigned char b) __asm__(\"rt_value_bool\");\n\
             __stub_i64 __stub_compat_rt_value_bool(unsigned char b) {\n\
                return b ? 11 : 19;\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("rt_unwrap_or_self") {
        code.push_str(
            "__stub_i64 rt_enum_id(__stub_i64 val);\n\
             __stub_i64 rt_enum_discriminant(__stub_i64 val);\n\
             __stub_i64 rt_enum_payload(__stub_i64 val);\n\
             __stub_i64 __stub_compat_rt_unwrap_or_self(__stub_i64 val) __asm__(\"rt_unwrap_or_self\");\n\
             __stub_i64 __stub_compat_rt_unwrap_or_self(__stub_i64 val) {\n\
                 if (rt_enum_id(val) != 1) return val;\n\
                 return rt_enum_discriminant(val) >= 0 ? rt_enum_payload(val) : val;\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("rt_is_none") || compat_symbols.contains("rt_is_some") {
        code.push_str(
            "__stub_i64 rt_enum_id(__stub_i64 val);\n\
             __stub_i64 rt_enum_discriminant(__stub_i64 val);\n\
             static __stub_i64 __stub_compat_rt_is_none_value(__stub_i64 val) {\n\
                 if (val == 3) return 1;\n\
                 return rt_enum_id(val) == 1 && rt_enum_discriminant(val) == 1;\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("rt_is_none") {
        code.push_str(
            "__stub_i64 __stub_compat_rt_is_none(__stub_i64 val) __asm__(\"rt_is_none\");\n\
             __stub_i64 __stub_compat_rt_is_none(__stub_i64 val) {\n\
                 return __stub_compat_rt_is_none_value(val);\n\
             }\n\n",
        );
    }
    if compat_symbols.contains("rt_is_some") {
        code.push_str(
            "__stub_i64 __stub_compat_rt_is_some(__stub_i64 val) __asm__(\"rt_is_some\");\n\
             __stub_i64 __stub_compat_rt_is_some(__stub_i64 val) {\n\
                 return __stub_compat_rt_is_none_value(val) ? 0 : 1;\n\
             }\n\n",
        );
    }
    if matches!(unresolved_mode, FreestandingUnresolvedMode::EmitStubs) {
        // Guard at the fabrication site: report every symbol about to get a
        // weak trap body, and fail on any that is not baselined debt.
        check_fabricated_stub_ratchet(project_root, output, &unresolved)?;
        code.push_str(&freestanding_unresolved_stub_source(&unresolved, &defined));
    }

    std::fs::write(&stub_c, &code).map_err(|e| format!("write freestanding stubs: {e}"))?;

    let stub_o = temp_dir.join("_stubs_freestanding.o");
    let cc = find_c_compiler();
    let compilers: Vec<String> = {
        let mut v = vec![];
        #[cfg(target_os = "macos")]
        for p in [
            "/opt/homebrew/opt/llvm@18/bin/clang",
            "/opt/homebrew/opt/llvm/bin/clang",
            "/usr/local/opt/llvm/bin/clang",
        ] {
            if std::path::Path::new(p).exists() && !v.contains(&p.to_string()) {
                v.push(p.to_string());
            }
        }
        if !v.contains(&cc) {
            v.push(cc.clone());
        }
        v
    };

    let mut last_stderr = String::new();
    for compiler in &compilers {
        let mut cmd = std::process::Command::new(compiler);
        cmd.args(["-c", "-ffreestanding", "-nostdlib", "-fno-pie"])
            .arg("-ffunction-sections")
            .arg("-fdata-sections")
            .arg("-o")
            .arg(&stub_o)
            .arg(&stub_c)
            .arg(format!("--target={}", triple));
        if triple.contains("x86_64") {
            cmd.arg("-mno-red-zone");
        }
        if !march.is_empty() {
            cmd.arg(march);
        }
        if !mabi.is_empty() {
            cmd.arg(mabi);
        }
        // For RISC-V, medany needed for freestanding.
        if march.contains("rv") {
            cmd.arg("-mcmodel=medany");
        }

        let output = cmd
            .output()
            .map_err(|e| format!("compile freestanding stubs ({compiler}): {e}"))?;
        if output.status.success() {
            return Ok(Some(stub_o));
        }
        last_stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    }
    Err(format!("failed to compile freestanding stubs: {}", last_stderr))
}

/// Read defined and undefined global symbol names from an object file or archive.
///
/// ELF relocatable objects are parsed in-process so Linux/FreeBSD links do not
/// fork `nm` serially once per module object (~1,700 subprocesses); archives
/// and other formats fall back to `nm -g -p`.
fn scan_object_or_archive_symbols(path: &std::path::Path) -> Result<(Vec<String>, Vec<String>), String> {
    if cfg!(any(target_os = "linux", target_os = "freebsd")) {
        use std::io::Read;
        if let Ok(mut file) = std::fs::File::open(path) {
            let mut magic = [0u8; 4];
            if file.read_exact(&mut magic).is_ok() && magic == *b"\x7fELF" {
                drop(file);
                if let Ok(bytes) = std::fs::read(path) {
                    if let Ok(parsed) = object::File::parse(bytes.as_slice()) {
                        if parsed.kind() == ObjectKind::Relocatable {
                            let mut defined = Vec::new();
                            let mut undefined = Vec::new();
                            for symbol in parsed.symbols().filter(|s| s.is_global()) {
                                if let Ok(name) = symbol.name() {
                                    if name.is_empty() {
                                        continue;
                                    }
                                    if symbol.is_undefined() {
                                        // Match `nm -g -p`: weak undefined symbols are
                                        // emitted as `w sym` (not `U sym`) and ignored here.
                                        if !symbol.is_weak() {
                                            undefined.push(name.to_string());
                                        }
                                    } else {
                                        defined.push(name.to_string());
                                    }
                                }
                            }
                            return Ok((defined, undefined));
                        }
                    }
                }
            }
        }
    }

    let output = nm_command()?
        .arg("-g")
        .arg("-p")
        .arg(external_tool_path(path))
        .output()
        .map_err(|e| format!("nm: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut defined = Vec::new();
    let mut undefined = Vec::new();
    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        match parts.as_slice() {
            [sym_type, name] if *sym_type == "U" => {
                undefined.push(name.to_string());
            }
            [_addr, sym_type, name] if *sym_type != "U" => {
                defined.push(name.to_string());
            }
            _ => {}
        }
    }
    Ok((defined, undefined))
}

/// Generate a stub object file that provides weak definitions for all unresolved symbols.
#[cfg(any(
    target_os = "android",
    target_os = "ios",
    target_os = "macos",
    target_os = "freebsd",
    target_os = "linux",
    target_os = "windows"
))]
pub(crate) fn generate_stub_object(
    temp_dir: &std::path::Path,
    object_paths: &[PathBuf],
    main_o: &std::path::Path,
    selected_runtime_libs: &[&std::path::Path],
    imports: &ModuleImports,
) -> Result<PathBuf, String> {
    generate_stub_object_with_system_libs(temp_dir, object_paths, main_o, selected_runtime_libs, imports, &[])
}

/// As [`generate_stub_object`], plus link-line system libraries that only
/// contribute DEFINED symbols (their own undefined refs, e.g. libmingw32's
/// WinMain/__ImageBase, are resolved by the linker, never stubbed).
pub(crate) fn generate_stub_object_with_system_libs(
    temp_dir: &std::path::Path,
    object_paths: &[PathBuf],
    main_o: &std::path::Path,
    selected_runtime_libs: &[&std::path::Path],
    imports: &ModuleImports,
    system_libs: &[PathBuf],
) -> Result<PathBuf, String> {
    generate_stub_object_with_policy(temp_dir, object_paths, main_o, selected_runtime_libs,
        imports, system_libs, false)
}

/// Typed provider selection may require strict resolution independently of the
/// ambient legacy fallback policy. Default callers retain their existing policy.
pub(super) fn generate_stub_object_with_policy(
    temp_dir: &std::path::Path,
    object_paths: &[PathBuf],
    main_o: &std::path::Path,
    selected_runtime_libs: &[&std::path::Path],
    imports: &ModuleImports,
    system_libs: &[PathBuf],
    require_real_providers: bool,
) -> Result<PathBuf, String> {
    use std::collections::{HashSet, BTreeSet};

    let mut defined = HashSet::new();
    let mut undefined = BTreeSet::new();

    let archive_path = temp_dir.join("libspl_objects.a");
    let scan_paths: Vec<&std::path::Path> = if archive_path.exists() {
        vec![archive_path.as_path(), main_o]
    } else {
        let mut v: Vec<&std::path::Path> = object_paths.iter().map(|p| p.as_path()).collect();
        v.push(main_o);
        v
    };

    // Scan relocatable object files in parallel in-process using `object`
    // instead of spawning `nm -g -p` serially per module (~1,700 subprocesses).
    // Archives or non-relocatable inputs fall back to `nm -g -p`.
    let scan_results: Vec<Result<(Vec<String>, Vec<String>), String>> = scan_paths
        .par_iter()
        .map(|path| scan_object_or_archive_symbols(path))
        .collect();
    for res in scan_results {
        let (defs, undefs) = res?;
        defined.extend(defs);
        undefined.extend(undefs);
    }

    let fallback_runtime = if selected_runtime_libs.is_empty() {
        find_runtime_library()
    } else {
        None
    };
    let runtime_libs: Vec<&std::path::Path> = if let Some(path) = fallback_runtime.as_deref() {
        vec![path]
    } else {
        selected_runtime_libs.to_vec()
    };
    for rt_path in runtime_libs {
        let output = nm_command()?
            .arg("-g")
            .arg("-p")
            .arg(external_tool_path(rt_path))
            .output()
            .map_err(|e| format!("nm runtime: {e}"))?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        for line in stdout.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            match parts.as_slice() {
                [sym_type, name] if *sym_type == "U" => {
                    undefined.insert(name.to_string());
                }
                [_addr, sym_type, name] if *sym_type != "U" => {
                    defined.insert(name.to_string());
                }
                _ => {}
            }
        }
    }

    let target = effective_target();
    let plat_config = simple_common::platform::link_config::PlatformLinkConfig::for_target(&target);
    let mut scan_libs: Vec<PathBuf> =
        plat_config.system_scan_libs.iter().map(PathBuf::from).chain(system_libs.iter().cloned()).collect();
    // macOS 11+ has no libSystem.B.dylib on disk (dyld shared cache), so the hard-coded
    // entry above never exists there. Scan the SDK's .tbd stubs instead; without this,
    // real libc/framework symbols are missing from `defined` and get weak-stubbed,
    // overriding the real definitions.
    if target.os == TargetOS::MacOS {
        if let Some(sdk) = macos_sdk_root() {
            scan_libs.extend(macos_sdk_scan_libs(
                &sdk,
                &plat_config.libraries,
                &simple_common::platform::link_config::PlatformLinkConfig::macos_frameworks(),
            ));
        }
    }
    scan_defined_symbols(&scan_libs, &plat_config.nm_flags, &mut defined)?;

    // LOAD milestone (see memory: simple-bootstrap-stage4-runtime-symbol-gap):
    // the self-hosted bootstrap runtime is intentionally incomplete — some rt_*
    // helpers (rt_array_filter/all/any, rt_value_*, rt_any_add, ...) are not yet
    // implemented under the names codegen emits. Normally rt_* are excluded from
    // stubbing (is_runtime_owned_symbol) because the runtime owns them; under
    // bootstrap we weak-stub the genuinely-undefined ones (those absent from
    // `defined`, i.e. not provided by any linked archive) so the binary can LOAD
    // and run programs that don't exercise them. Real implementations replace
    // these stubs incrementally. No effect on complete-runtime builds: there are
    // no undefined rt_* to stub there.
    let stub_missing_runtime = std::env::var("SIMPLE_BOOTSTRAP").as_deref() == Ok("1")
        || std::env::var("SIMPLE_STUB_MISSING_RT").as_deref() == Ok("1");

    // FAIL CLOSED on undefined RUNTIME-owned symbols (task: 2026-08-21).
    //
    // `is_runtime_owned_symbol` deliberately keeps `rt_*` out of `needs_stub` --
    // the runtime, not the stub generator, owns them. Until now that was the END
    // of the story: the reference was simply left undefined and the final link
    // tolerated it, leaving a NULL GOT slot. `rt_unwrap_or_trap` reached every
    // self-hosted stage binary that way and SEGV'd on a three-line hello world
    // while `--version` answered cleanly. A symbol nobody defines is not
    // "optional", it is a call through address 0.
    //
    // This turns that silent tolerance into a verdict that NAMES the symbols.
    // Genuinely optional externs stay tolerated through `RT_OPTIONAL_SYMBOLS`
    // below (the allowlist mechanism, mirroring RT_KEEP in
    // `linker/native_binary/stubs.rs`, which is the same policy on the other
    // linker lane). Bootstrap/stub-missing-runtime lanes are exempt: they
    // deliberately weak-stub the gap so the binary can LOAD.
    let undefined_runtime: Vec<String> = undefined
        .iter()
        .filter(|s| !defined.contains(*s))
        .filter(|s| is_runtime_prefixed_symbol(s))
        .filter(|s| !is_optional_weak_hook_symbol(s))
        .filter(|s| !is_compiler_provided_runtime_symbol(s))
        .filter(|s| !is_linker_provided_symbol(s, &defined))
        .filter(|s| !is_system_symbol_for_target(s, target))
        .filter(|s| !is_runtime_optional_symbol(s))
        .cloned()
        .collect();
    // An object-wide nm scan also sees references from functions that the
    // strict link's section GC will discard.  In strict mode defer the verdict
    // to that authoritative link; it still rejects every live missing symbol.
    // Non-strict links keep this preflight because their platform flags may
    // deliberately tolerate unresolved symbols.
    //
    // The same deferral applies whenever the platform link itself rejects
    // undefined symbols. On windows-gnu `unresolved_symbol_flags` carries no
    // `--unresolved-symbols=ignore-all`, so ld.lld fails the link on every
    // live undefined `rt_*` and nothing can reach a NULL GOT slot; the names
    // this preflight would reject are the dead-code references COFF resolves
    // before section GC (the 112 `rt_*` of stage2 on windows-gnu, 2026-11-08),
    // which the linker's GC-parity retry stubs loudly. Failing here instead
    // forced SIMPLE_ALLOW_UNRESOLVED_RUNTIME=1 on the whole lane (WA-s2n7).
    let strict_final_link = std::env::var("SIMPLE_NO_STUB_FALLBACK").as_deref() == Ok("1")
        || !plat_config.tolerates_unresolved_symbols();
    if !undefined_runtime.is_empty() && !stub_missing_runtime && !strict_final_link {
        let names = undefined_runtime.join(", ");
        if std::env::var(ALLOW_UNRESOLVED_RUNTIME_ENV).as_deref() == Ok("1") {
            eprintln!(
                "Warning: {} runtime symbol(s) are undefined in this link and will be left \
                 unresolved ({}=1 set): {}",
                undefined_runtime.len(),
                ALLOW_UNRESOLVED_RUNTIME_ENV,
                names
            );
        } else {
            return Err(format!(
                "{} runtime symbol(s) referenced by generated code have no definition in any \
linked object, runtime archive, or system library: {}\n\
  The native link tolerates undefined symbols, so this would produce a binary with a NULL \
GOT slot per name and SEGV on the first call -- exactly the failure that made every \
self-hosted stage binary crash on hello world (rt_unwrap_or_trap, 2026-08-21).\n\
  Fix: implement the symbol in the runtime (src/runtime/simple_core/*.spl for the \
simple-core archive, src/runtime/*.c for the C runtime), correct the extern name, add it \
to RT_OPTIONAL_SYMBOLS in pipeline/native_project/stubs.rs if it is genuinely optional, \
or set {}=1 to bypass at your own risk.",
                undefined_runtime.len(),
                names,
                ALLOW_UNRESOLVED_RUNTIME_ENV
            ));
        }
    }

    let mut needs_stub: Vec<String> = undefined
        .into_iter()
        .filter(|s| !defined.contains(s))
        .filter(|s| !s.starts_with("_dyld_") && *s != "_main" && *s != "main")
        .filter(|s| {
            !s.starts_with("_ZSt") && !s.starts_with("_ZNSt") && !s.starts_with("ZSt") && !s.starts_with("ZNSt")
        })
        .filter(|s| !is_optional_weak_hook_symbol(s))
        .filter(|s| !is_compiler_provided_runtime_symbol(s))
        // libgcc/compiler-rt owned names (arithmetic builtins, and GCC's
        // __cpu_model/__cpu_indicator_init/__cpu_features2 CPU-dispatch
        // support symbols) are resolved by the compiler runtime the final
        // link already pulls in, never by our own fabricated stubs -- see
        // is_compiler_rt_builtin_symbol's doc comment for the incident this
        // filter fixes (Windows/MinGW "multiple definition of `__cpu_model`").
        .filter(|s| !is_compiler_rt_builtin_symbol(s))
        // Inline-asm blocks are concrete compiler output, never optional
        // application functions. Weak-stubbing a block after target-specific
        // asm compilation failed turns a missing instruction path into a
        // false-success binary. Leave the reference for dead stripping or the
        // final linker to diagnose.
        .filter(|s| !is_inline_asm_symbol(s))
        .filter(|s| stub_missing_runtime || !is_runtime_owned_symbol(s))
        .filter(|s| !is_system_symbol_for_target(s, target))
        .filter(|s| !s.starts_with('?') && !s.starts_with("__imp_"))
        .collect();

    let mut simple_symbols = HashSet::new();
    for (raw, mangled_variants) in imports.all_mangled.iter() {
        simple_symbols.insert(raw.clone());
        for mangled in mangled_variants {
            simple_symbols.insert(mangled.clone());
        }
    }
    let is_legacy_rt_trampoline = |sym: &str| {
        let bare = sym.strip_prefix('_').unwrap_or(sym);
        let rt_sym = format!("_rt_{}", bare);
        matches!(
            bare,
            "array_len"
                | "array_new"
                | "array_get"
                | "array_set"
                | "array_append"
                | "array_push"
                | "array_pop"
                | "array_slice"
                | "array_contains"
                | "string_new"
                | "string_len"
                | "string_concat"
                | "string_eq"
                | "string_slice"
                | "string_char_at"
                | "string_data"
                | "string_split"
                | "string_replace"
                | "string_find"
                | "string_rfind"
                | "alloc"
                | "free"
                | "print_str"
                | "println_str"
                | "print_value"
                | "println_value"
        ) && defined.contains(&rt_sym)
    };
    let has_real_trampoline_target = |sym: &str| {
        if cfg!(target_os = "macos") && sym.starts_with("___builtin_") {
            return true;
        }
        let resolved_alias = if target.os == TargetOS::Windows {
            resolve_windows_compat_alias(sym, &defined)
        } else {
            resolve_defined_suffix_alias(sym, &defined)
        };
        resolved_alias.is_some() || is_legacy_rt_trampoline(sym)
    };
    // FAIL CLOSED on every symbol that has no real definition or trampoline
    // target and would otherwise be fabricated into `asm_ret_nil` (returning
    // the tagged-nil sentinel 3). This catches both declared-but-unimplemented
    // symbols (externs, bare trait methods) AND calls to names that no module
    // defines or declares (e.g. missing exports or wrong-module imports).
    // Under bootstrap/stub-missing-runtime lanes, genuinely missing `rt_*`
    // runtime helpers stay exempt so incomplete bootstrap runtimes can still
    // link, while undefined non-runtime user symbols still fail closed.
    let fabricated_missing: Vec<String> = needs_stub
        .iter()
        .filter(|sym| plat_config.is_valid_asm_label(sym))
        .filter(|sym| !has_real_trampoline_target(sym))
        .filter(|sym| !(stub_missing_runtime && is_runtime_owned_symbol(sym)))
        .cloned()
        .collect();

    let strict_no_stub_fallback = require_real_providers
        || std::env::var("SIMPLE_NO_STUB_FALLBACK").as_deref() == Ok("1");
    let is_freestanding = effective_target().os == simple_common::target::TargetOS::None;
    if !strict_no_stub_fallback && !is_freestanding && !fabricated_missing.is_empty() {
        // FAIL CLOSED. These are unresolved symbols (including `extern fn`
        // declarations, bare trait-method names, and calls to undefined names
        // that no module defines) with no implementation anywhere in the linked
        // object set, the runtime libraries, or the system libraries. This
        // hosted path fabricates ASSEMBLY (`_stubs.s`), not C:
        // `asm_helpers::asm_ret_nil` emits `movq $3, %rax; retq` on x86_64 --
        // the TAGGED-NIL sentinel 3, not 0. Fabricating that body produced a
        // binary that ran and printed garbage with exit 0 -- a silent wrong
        // answer, not a build. Escape hatch mirrors the freestanding one.
        let allow = std::env::var("SIMPLE_ALLOW_INTERNAL_STUBS").as_deref() == Ok("1");
        let preview = fabricated_missing.iter().take(12).cloned().collect::<Vec<_>>().join(", ");
        let ellipsis = if fabricated_missing.len() > 12 { " ..." } else { "" };
        if allow {
            eprintln!(
                "Warning: {} unresolved symbol(s) will be stubbed: {}{}",
                fabricated_missing.len(),
                preview,
                ellipsis
            );
        } else {
            let mut declared_note = String::new();
            let has_declared_or_trait = fabricated_missing.iter().any(|sym| {
                let bare = if target.os == TargetOS::MacOS {
                    sym.strip_prefix('_').unwrap_or(sym)
                } else {
                    sym
                };
                simple_symbols.contains(sym) || imports.trait_method_names.contains(bare)
            });
            if has_declared_or_trait {
                declared_note.push_str(
                    " An `extern fn` (or other Simple declaration) with no definition in any linked \
object, runtime library, or system library cannot be linked into a correct \
binary. A bare trait-method name means a method call on an untyped or \
trait-typed receiver was lowered by name with no implementation in the link.",
                );
            }
            return Err(format!(
                "{} unresolved symbol(s) have no implementation and would be \
fabricated as weak stubs returning the tagged-nil sentinel 3: {}{}\n\
  No linked object, runtime library, or system library defines these symbol(s).{}\n\
  Fix the missing definition/export/import, or set SIMPLE_ALLOW_INTERNAL_STUBS=1 \
to restore the old fabricating behaviour.",
                fabricated_missing.len(),
                preview,
                ellipsis,
                declared_note
            ));
        }
    }

    // The object scan runs before the final linker's section GC, so it also sees
    // references from unreachable functions. Strict mode must still emit
    // compatibility trampolines when the concrete mangled definition is already
    // present; those aliases resolve real code rather than hiding a missing
    // implementation. Leave every genuinely unresolved symbol to the linker.
    if strict_no_stub_fallback {
        if effective_target().os == TargetOS::Windows {
            needs_stub.retain(|sym| resolve_windows_compat_alias(sym, &defined).is_some());
        } else {
            needs_stub.retain(|sym| resolve_defined_suffix_alias(sym, &defined).is_some());
        }
    }

    if let Ok(dump_path) = std::env::var("SIMPLE_DUMP_STUBS") {
        let mut all: Vec<String> = needs_stub.to_vec();
        all.sort();
        let contents = if all.is_empty() {
            String::new()
        } else {
            all.join("\n") + "\n"
        };
        std::fs::write(&dump_path, contents).map_err(|e| format!("write stub dump {dump_path}: {e}"))?;
        eprintln!("Wrote {} unresolved symbols to {}", all.len(), dump_path);
    }

    if needs_stub.is_empty() {
        let stub_c = temp_dir.join("_stubs.c");
        std::fs::write(&stub_c, "/* no stubs needed */\n").map_err(|e| format!("write stubs: {e}"))?;
        let stub_o = temp_dir.join("_stubs.o");
        let target = effective_target();
        let empty_cc = target_c_compiler(target);
        let mut command = std::process::Command::new(&empty_cc);
        command.arg("-c")
            .arg("-ffunction-sections")
            .arg("-fdata-sections")
            .arg("-o")
            .arg(&stub_o)
            .arg(&stub_c);
        if let Some(flag) = windows_gnu_target_flag(target, &empty_cc) {
            command.arg(flag);
        }
        let status = command
            .status()
            .map_err(|e| format!("compile stubs: {e}"))?;
        if !status.success() {
            return Err("failed to compile empty stubs".to_string());
        }
        return Ok(stub_o);
    }

    if strict_no_stub_fallback {
        eprintln!(
            "Generating {} compatibility aliases for resolved symbols...",
            needs_stub.len()
        );
    } else {
        eprintln!(
            "Generating {} stub functions for unresolved symbols...",
            needs_stub.len()
        );
    }
    let preview = needs_stub.iter().take(80).cloned().collect::<Vec<_>>().join(", ");
    eprintln!(
        "{} preview: {}{}",
        if strict_no_stub_fallback {
            "Compatibility alias"
        } else {
            "Unresolved symbol"
        },
        preview,
        if needs_stub.len() > 80 { " ..." } else { "" }
    );
    let forbidden_enum_ctors: Vec<&str> = needs_stub
        .iter()
        .map(|s| s.as_str())
        .filter(|s| matches!(*s, "Some" | "None" | "Ok" | "Err"))
        .collect();
    if !forbidden_enum_ctors.is_empty() {
        return Err(format!(
            "refusing to weak-stub enum short constructors: {}",
            forbidden_enum_ctors.join(", ")
        ));
    }

    let forbidden_core_runtime: Vec<&str> = needs_stub
        .iter()
        .map(|s| s.as_str())
        .filter(|s| is_unstubbable_core_runtime_symbol(s))
        .collect();
    if !forbidden_core_runtime.is_empty() {
        return Err(format!(
            "refusing to weak-stub core enum runtime symbols: {}",
            forbidden_core_runtime.join(", ")
        ));
    }

    if std::env::var("SIMPLE_TRACE_STUBS").is_ok() {
        for s in &needs_stub {
            eprintln!("  STUB: {}", s);
        }
    }

    {
        let target = effective_target();
        if target.os == TargetOS::Windows {
        // COFF archive extraction is object-granular.  Putting every strict
        // compatibility trampoline in `_stubs.o` means that selecting one
        // live alias also selects siblings whose targets may be unreachable.
        // `/OPT:REF` then sees their relocations before it can discard them.
        // Emit one real trampoline per archive member so the archive index is
        // the liveness boundary.  This is deliberately strict-only: ordinary
        // unresolved fallback keeps its historical C return-3 bodies.
        if strict_no_stub_fallback {
            let asm_cc = target_c_compiler(target);
            let asm_cc_name = std::path::Path::new(&asm_cc)
                .file_stem()
                .and_then(|name| name.to_str())
                .unwrap_or(&asm_cc)
                .to_ascii_lowercase();
            if asm_cc_name == "cl" {
                return Err("strict Windows compatibility aliases require clang or clang-cl; cl.exe cannot assemble GAS trampoline sources".to_string());
            }
            let clang_driver = asm_cc_name.contains("clang");
            let msvc_driver = asm_cc_name.contains("clang-cl");
            let jmp = simple_common::platform::asm_helpers::asm_jmp_instruction(&target);
            let mut members = Vec::with_capacity(needs_stub.len());

            for (index, sym) in needs_stub.iter().enumerate() {
                if !plat_config.is_valid_asm_label(sym) {
                    continue;
                }
                let real_fn = resolve_windows_compat_alias(sym, &defined).ok_or_else(|| {
                    format!("strict Windows compatibility alias '{sym}' has no resolved target")
                })?;
                if !plat_config.is_valid_asm_label(&real_fn) {
                    return Err(format!(
                        "strict Windows compatibility alias target '{real_fn}' is not a valid assembly label"
                    ));
                }

                let source = temp_dir.join(format!("_compat_alias_{index}.s"));
                let object = temp_dir.join(format!("_compat_alias_{index}.obj"));
                let section = format!(".text$compat_alias_{index}");
                // The one-member-per-alias archive is the COFF liveness
                // boundary.  Do not use the GAS `one_only` COMDAT spelling:
                // clang-cl's COFF integrated assembler rejects it.
                let asm = format!(
                    ".section {section},\"xr\"\n.globl {sym}\n{sym}:\n  {jmp} {real_fn}\n"
                );
                std::fs::write(&source, asm)
                    .map_err(|e| format!("write Windows compatibility alias assembly: {e}"))?;

                let mut command = std::process::Command::new(&asm_cc);
                command.arg("-c");
                // clang/clang-cl need the requested target to prevent an x64
                // host from silently emitting x64 COFF for an ARM64 target.
                // A GNU cross compiler carries its target in its executable
                // name and rejects clang's --target spelling.
                if clang_driver {
                    command.arg(format!("--target={}", target.triple_str()));
                }
                command.arg(&source);
                if msvc_driver {
                    command.arg(format!("-Fo{}", object.display()));
                } else {
                    command.arg("-o").arg(&object);
                }
                let output = command.output()
                    .map_err(|e| format!("assemble Windows compatibility alias ({asm_cc}): {e}"))?;
                if !output.status.success() {
                    return Err(format!(
                        "assemble Windows compatibility alias '{sym}' ({asm_cc}): {}",
                        String::from_utf8_lossy(&output.stderr)
                    ));
                }
                members.push(object);
            }
            if members.is_empty() {
                return Err("strict Windows compatibility aliases produced no COFF members".to_string());
            }
            let archive = temp_dir.join("_compat_aliases.lib");
            let archive_tool = find_archive_tool()?;
            // `lib.exe`/`llvm-lib` receive object paths directly.  Bound each
            // invocation by its encoded Windows command-line length, not a
            // member count: 128 generated paths can exceed CreateProcess'
            // 32,767 UTF-16 code-unit limit in a deep build directory.  Keep
            // a conservative reserve for tool, archive, and quoting overhead.
            const ARCHIVE_COMMAND_LIMIT: usize = 24_000;
            let archive_path_len = archive.as_os_str().to_string_lossy().encode_utf16().count() + 3;
            let mut start = 0;
            while start < members.len() {
                // Append commands carry the archive both as `/OUT:` and as
                // an input member, so account for two encoded path copies.
                let mut batch_len = 512 + archive_path_len * if start == 0 { 1 } else { 2 };
                let mut end = start;
                while end < members.len() {
                    let member_len = members[end].as_os_str().to_string_lossy().encode_utf16().count() + 3;
                    if batch_len + member_len > ARCHIVE_COMMAND_LIMIT {
                        if end == start {
                            return Err(format!(
                                "Windows compatibility alias object path exceeds archive command budget: {}",
                                members[end].display()
                            ));
                        }
                        break;
                    }
                    batch_len += member_len;
                    end += 1;
                }
                let output = archive_create_command(
                    &archive_tool,
                    &archive,
                    &members[start..end],
                    start != 0,
                    true,
                )
                    .output()
                    .map_err(|e| format!("archive Windows compatibility aliases ({archive_tool}): {e}"))?;
                if !output.status.success() {
                    return Err(format!(
                        "archive Windows compatibility aliases ({archive_tool}): {}",
                        String::from_utf8_lossy(&output.stderr)
                    ));
                }
                start = end;
            }
            return Ok(archive);
        }

        let mut c_code = String::with_capacity(needs_stub.len() * 120);
        c_code.push_str("/* Auto-generated stubs for bootstrap linking (Windows) */\n");
        c_code.push_str("#include <stdint.h>\n\n");
        for sym in &needs_stub {
            if !plat_config.is_valid_asm_label(sym) {
                continue;
            }
            c_code.push_str(&format!(
                "int64_t __stub_{id}(void) __asm__(\"{sym}\");\n\
                 int64_t __stub_{id}(void) {{ return 3; }}\n\n",
                id = sym.replace('.', "_").replace('$', "_"),
                sym = sym
            ));
        }

        let stub_c = temp_dir.join("_stubs.c");
        std::fs::write(&stub_c, &c_code).map_err(|e| format!("write stubs: {e}"))?;

        let stub_o = temp_dir.join("_stubs.o");
        // GNU-style driver flags and `__asm__` labels below: clang's GNU
        // driver, never gcc (clang-only toolchain). Fail fast if it is absent.
        let stub_cc = target_c_compiler(target);
        simple_common::platform::cc_detect::require_compiler(&stub_cc)?;
        let mut command = std::process::Command::new(&stub_cc);
        command.arg("-c")
            .arg("-ffunction-sections")
            .arg("-fdata-sections")
            .arg("-o")
            .arg(&stub_o)
            .arg(&stub_c);
        if let Some(flag) = windows_gnu_target_flag(target, &stub_cc) {
            command.arg(flag);
        }
        let output = command
            .output()
            .map_err(|e| format!("compile stubs ({stub_cc}): {e}"))?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!("failed to compile stub functions ({}): {}", stub_cc, stderr));
        }

        return Ok(stub_o);
    }
    }

    {
        let mut asm_code = String::with_capacity(needs_stub.len() * 100);
        asm_code.push_str("/* Auto-generated stubs for bootstrap linking */\n");

        let target = effective_target();
        asm_code.push_str(alias_gc_prelude(target.os));
        let ret_nil = simple_common::platform::asm_helpers::asm_ret_nil(&target);
        let jmp_prefix = simple_common::platform::asm_helpers::asm_jmp_instruction(&target);

        for (index, sym) in needs_stub.iter().enumerate() {
            if !plat_config.is_valid_asm_label(sym) {
                continue;
            }
            asm_code.push_str(&alias_gc_section(target.os, index));

            if cfg!(target_os = "macos") && sym.starts_with("___builtin_") {
                let real_fn = format!("_{}", &sym["___builtin_".len()..]);
                asm_code.push_str(&plat_config.generate_builtin_trampoline_asm(sym, jmp_prefix, &real_fn));
                continue;
            }

            let resolved_alias = if target.os == TargetOS::Windows {
                resolve_windows_compat_alias(sym, &defined)
            } else {
                resolve_defined_suffix_alias(sym, &defined)
            };
            if let Some(real_fn) = resolved_alias {
                // Use the platform-aware trampoline emitter so macOS gets
                // `.weak_definition` (its assembler rejects GNU `.weak`).
                asm_code.push_str(&plat_config.generate_builtin_trampoline_asm(sym, jmp_prefix, &real_fn));
                continue;
            }

            if is_legacy_rt_trampoline(sym) {
                let bare = sym.strip_prefix('_').unwrap_or(sym.as_str());
                let rt_sym = format!("_rt_{}", bare);
                asm_code.push_str(&plat_config.generate_builtin_trampoline_asm(sym, jmp_prefix, &rt_sym));
                continue;
            }

            asm_code.push_str(&plat_config.generate_stub_asm(sym, ret_nil));
        }

        let stub_s = temp_dir.join("_stubs.s");
        std::fs::write(&stub_s, &asm_code).map_err(|e| format!("write stubs: {e}"))?;

        let stub_o = temp_dir.join("_stubs.o");
        let asm_cc = target_c_compiler(effective_target());
        let output = std::process::Command::new(&asm_cc)
            .arg("-c")
            .arg("-ffunction-sections")
            .arg("-fdata-sections")
            .arg("-o")
            .arg(&stub_o)
            .arg(&stub_s)
            .output()
            .map_err(|e| format!("assemble stubs ({asm_cc}): {e}"))?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!("failed to assemble stub functions ({}): {}", asm_cc, stderr));
        }

        Ok(stub_o)
    }
}

// ---------------------------------------------------------------------------
// Windows undefined-symbol stub parity (MSVC ABI, lld-link)
//
// ELF links resolve undefined symbols AFTER `--gc-sections` (the LLVM backend
// gives every body its own ELF section), so a reference made only by
// unreachable code is dropped with that code and never reported. lld-link
// reports every undefined symbol BEFORE `/OPT:REF`, and Simple's COFF bodies
// are not COMDAT (most are `weak`, and a weak COMDAT would stop a strong
// definition from overriding them), so the same object set fails on Windows.
// Owner decision 2026-09-25 ("parity now, fix later"): after a strict link
// fails on undefined symbols, relink once with trap stubs for exactly those
// names. Differences from ELF, tracked in
// doc/08_tracking/bug/windows_stage2_cli_stubbed_symbols_2026-09-25.md: ELF
// still rejects an unresolved reference from REACHABLE code at link time;
// here it links and the stub prints its name and aborts when called.
// Rust std/alloc internals are never stubbed.
// ---------------------------------------------------------------------------

/// Collect the defined (non-`U`) symbols of each existing file in `paths` via `nm`.
fn scan_defined_symbols(
    paths: &[PathBuf],
    nm_flags: &[&str],
    defined: &mut std::collections::HashSet<String>,
) -> Result<(), String> {
    // One nm per library, independent of each other: run them across the rayon
    // pool and merge the per-library sets afterwards (no shared mutable state).
    // Measured 2026-11-18: ~25 serial nm spawns at ~5 s each on a loaded Windows
    // host were ~120 s of an aarch64-pc-windows-gnullvm "link" (~67 s on x64).
    use rayon::prelude::*;
    let per_lib: Vec<Result<Vec<String>, String>> = paths
        .par_iter()
        .filter(|lib_path| lib_path.exists())
        .map(|lib_path| {
            let mut nm_cmd = nm_command()?;
            for flag in nm_flags {
                nm_cmd.arg(flag);
            }
            nm_cmd.arg(external_tool_path(lib_path));
            let mut names = Vec::new();
            if let Ok(output) = nm_cmd.output() {
                let stdout = String::from_utf8_lossy(&output.stdout);
                for line in stdout.lines() {
                    let parts: Vec<&str> = line.split_whitespace().collect();
                    if let [_addr, sym_type, name] = parts.as_slice() {
                        if *sym_type != "U" {
                            let base = name.split("@@").next().unwrap_or(name);
                            names.push(base.to_string());
                            if base != *name {
                                names.push(name.to_string());
                            }
                        }
                    }
                }
            }
            Ok(names)
        })
        .collect();
    for names in per_lib {
        defined.extend(names?);
    }
    Ok(())
}

/// Existing macOS SDK `.tbd` text stubs that define system symbols, in a fixed order:
/// the libSystem umbrella, its re-exported `usr/lib/system/*.tbd` sub-libraries (sorted),
/// `usr/lib/lib<name>.tbd` per library, then `<F>.framework/<F>.tbd` per framework.
fn macos_sdk_scan_libs(sdk: &Path, libraries: &[&str], frameworks: &[&str]) -> Vec<PathBuf> {
    let lib_dir = sdk.join("usr/lib");
    let mut out = Vec::new();
    let umbrella = lib_dir.join("libSystem.B.tbd");
    if umbrella.is_file() {
        out.push(umbrella);
    }
    if let Ok(entries) = std::fs::read_dir(lib_dir.join("system")) {
        let mut subs: Vec<PathBuf> = entries
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("tbd") && p.is_file())
            .collect();
        subs.sort();
        out.extend(subs);
    }
    for name in libraries {
        let p = lib_dir.join(format!("lib{name}.tbd"));
        if p.is_file() {
            out.push(p);
        }
    }
    let fw_dir = sdk.join("System/Library/Frameworks");
    for fw in frameworks {
        let p = fw_dir.join(format!("{fw}.framework")).join(format!("{fw}.tbd"));
        if p.is_file() {
            out.push(p);
        }
    }
    out
}

/// macOS SDK root: `$SDKROOT` when it names a directory, else `xcrun --sdk macosx --show-sdk-path`.
fn macos_sdk_root() -> Option<PathBuf> {
    if let Some(v) = std::env::var_os("SDKROOT") {
        let p = PathBuf::from(v);
        if p.is_dir() {
            return Some(p);
        }
    }
    let out = std::process::Command::new("xcrun")
        .args(["--sdk", "macosx", "--show-sdk-path"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let p = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    p.is_dir().then_some(p)
}

/// Undefined symbol names reported by an lld-link run (`undefined symbol: X`).
pub(crate) fn lld_link_undefined_symbols(diagnostics: &str) -> Vec<String> {
    let mut names: Vec<String> = diagnostics
        .lines()
        .filter_map(|line| line.split("undefined symbol: ").nth(1))
        .map(|name| name.trim().to_string())
        .filter(|name| !name.is_empty())
        .collect();
    names.sort();
    names.dedup();
    names
}

/// True when `name` is a (demangled) Rust standard-library / allocator
/// internal. Those must be resolved by linking the matching std, never stubbed.
pub(crate) fn is_rust_internal_symbol(name: &str) -> bool {
    const RUST_CRATES: [&str; 6] = ["std::", "core::", "alloc::", "hashbrown::", "__rustc::", "compiler_builtins::"];
    name.contains('<')
        || name.contains(' ')
        || name.starts_with("_ZN")
        || name.starts_with("_R")
        || name.starts_with("__rust_")
        || RUST_CRATES.iter().any(|krate| name.starts_with(krate))
}

/// True when `name` can be the asm label of a C stub definition.
fn is_coff_stub_label(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$' | ':'))
}

/// C source for trap stubs: each named symbol, if ever called, prints its name
/// and aborts. `/Gy` gives each stub its own COMDAT so the linker can drop
/// stubs nothing references.
pub(crate) fn coff_gc_parity_stub_source(names: &[String]) -> Result<String, String> {
    let mut source = String::from(
        "/* Generated: Windows undefined-symbol trap stubs. See stubs.rs. */\n\
         #include <stdio.h>\n\
         #include <stdlib.h>\n\
         static __declspec(noinline) void spl_unresolved_symbol_trap(const char* name) {\n\
         \x20   fprintf(stderr, \"fatal: called unresolved symbol `%s` (stubbed for link only)\\n\", name);\n\
         \x20   fflush(stderr);\n\
         \x20   abort();\n\
         }\n",
    );
    for (index, name) in names.iter().enumerate() {
        if !is_coff_stub_label(name) {
            return Err(format!("cannot stub unresolved symbol with non-label name `{name}`"));
        }
        source.push_str(&format!(
            "long long spl_gc_parity_stub_{index}(void) __asm__(\"{name}\");\n\
             long long spl_gc_parity_stub_{index}(void) {{ spl_unresolved_symbol_trap(\"{name}\"); return 0; }}\n"
        ));
    }
    Ok(source)
}

/// Which COFF toolchain the final link belongs to. The parity stub object must
/// be produced by the SAME toolchain: a clang-cl object carries
/// `/DEFAULTLIB:libcmt`/`oldnames` directives and `__security_check_cookie`
/// references that an llvm-mingw (gnu) link cannot satisfy, and a mingw object
/// would drag mingw CRT symbols into an MSVC link.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CoffStubToolchain {
    /// clang-cl + lld-link (MSVC ABI, `/link` option group).
    Msvc,
    /// clang + ld.lld `-m i386pep` (llvm-mingw UCRT; never GCC).
    Gnu,
}

/// Compiler program and arguments that turn `stub_c` into `stub_o` for the
/// given toolchain. Pure, so the gnu/msvc spelling is unit-testable without a
/// compiler on the host.
pub(crate) fn gc_parity_stub_compile_command(
    toolchain: CoffStubToolchain,
    gnu_cc: &str,
    stub_c: &Path,
    stub_o: &Path,
) -> (String, Vec<String>) {
    match toolchain {
        CoffStubToolchain::Msvc => (
            "clang-cl".to_string(),
            vec![
                "/nologo".to_string(),
                "/c".to_string(),
                "/O1".to_string(),
                "/Gy".to_string(),
                format!("/Fo{}", stub_o.display()),
                stub_c.display().to_string(),
            ],
        ),
        CoffStubToolchain::Gnu => {
            let mut args = vec![
                "-c".to_string(),
                "-O1".to_string(),
                // One section per stub (clang-cl `/Gy` equivalent) so a gnu
                // `--gc-sections` link drops stubs nothing references.
                "-ffunction-sections".to_string(),
                "-fdata-sections".to_string(),
                // No stack cookie / unwind tables: the stub only traps.
                "-fno-stack-protector".to_string(),
                "-fno-asynchronous-unwind-tables".to_string(),
            ];
            let target = simple_common::target::Target::parse("x86_64-pc-windows-gnu")
                .unwrap_or_else(|_| effective_target());
            if let Some(flag) = windows_gnu_target_flag(target, gnu_cc) {
                args.push(flag.to_string());
            }
            args.push("-o".to_string());
            args.push(stub_o.display().to_string());
            args.push(stub_c.display().to_string());
            (gnu_cc.to_string(), args)
        }
    }
}

/// Compile the trap stubs with the toolchain of the final link (clang-cl for
/// MSVC, the gnu `clang` for llvm-mingw). Fails fast if that compiler is not
/// installed.
pub(crate) fn compile_coff_gc_parity_stubs(
    temp_dir: &Path,
    names: &[String],
    toolchain: CoffStubToolchain,
) -> Result<PathBuf, String> {
    let source = coff_gc_parity_stub_source(names)?;
    let stub_c = temp_dir.join("_gc_parity_stubs.c");
    let stub_o = temp_dir.join(match toolchain {
        CoffStubToolchain::Msvc => "_gc_parity_stubs.obj",
        CoffStubToolchain::Gnu => "_gc_parity_stubs.o",
    });
    std::fs::write(&stub_c, source).map_err(|e| format!("write {}: {e}", stub_c.display()))?;
    let gnu_cc = target_c_compiler(effective_target());
    let (cc, args) = gc_parity_stub_compile_command(toolchain, &gnu_cc, &stub_c, &stub_o);
    simple_common::platform::cc_detect::require_compiler(&cc)?;
    let output = std::process::Command::new(&cc)
        .args(&args)
        .output()
        .map_err(|e| format!("compile GC-parity stubs ({cc}): {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "failed to compile GC-parity stubs ({cc}): {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(stub_o)
}

#[cfg(test)]
mod coff_gc_parity_tests {
    use super::*;

    #[test]
    fn typed_float_option_reader_is_never_weak_stubbed() {
        assert!(is_unstubbable_core_runtime_symbol("rt_option_float_bits"));
        assert!(is_unstubbable_core_runtime_symbol("rt_enum_payload"));
        assert!(is_unstubbable_core_runtime_symbol("rt_mut_param_take"));
        assert!(is_unstubbable_core_runtime_symbol("rt_snapshot_symlink_create_nofollow_v1"));
        assert!(is_unstubbable_core_runtime_symbol("_rt_process_validate_byte_endpoint_v1"));
        assert!(is_unstubbable_core_runtime_symbol("rt_sosix_directory_pair_check_v1"));
        assert!(is_unstubbable_core_runtime_symbol("rt_windows_private_publish_v1"));
        assert!(is_unstubbable_core_runtime_symbol("rt_linux_group_parent_release_v1"));
        assert!(is_unstubbable_core_runtime_symbol("rt_file_mode"));
        assert!(!is_unstubbable_core_runtime_symbol("rt_array_filter"));
    }

    #[test]
    fn parses_lld_link_undefined_symbols() {
        let log = "lld-link: error: undefined symbol: rt_cuda_malloc\n>>> referenced by x.o\n\
                   lld-link: error: undefined symbol: DocBlock::Heading\n\
                   lld-link: error: undefined symbol: rt_cuda_malloc\n";
        assert_eq!(
            lld_link_undefined_symbols(log),
            vec!["DocBlock::Heading".to_string(), "rt_cuda_malloc".to_string()]
        );
    }

    #[test]
    fn parses_ld_lld_mingw_undefined_symbols() {
        // llvm-mingw's ld.lld (`-m i386pep`) spells the diagnostic with its own
        // program name; the gnu lane's parity retry reads the same list.
        let log = "ld.lld: error: undefined symbol: rt_layout_add\n>>> referenced by aot-1.o\n\
                   ld.lld: error: undefined symbol: rt_hlt\n\
                   ld.lld: error: undefined symbol: rt_layout_add\n\
                   clang: error: linker command failed with exit code 1 (use -v to see invocation)\n";
        assert_eq!(lld_link_undefined_symbols(log), vec!["rt_hlt".to_string(), "rt_layout_add".to_string()]);
    }

    #[test]
    fn gnu_parity_stubs_compile_with_gnu_clang_not_clang_cl() {
        let c = Path::new("t/_gc_parity_stubs.c");
        let o = Path::new("t/_gc_parity_stubs.o");
        let (cc, args) = gc_parity_stub_compile_command(CoffStubToolchain::Gnu, "C:/llvm-mingw/bin/clang.exe", c, o);
        assert_eq!(cc, "C:/llvm-mingw/bin/clang.exe");
        assert!(args.iter().any(|a| a == "--target=x86_64-w64-windows-gnu"), "{args:?}");
        assert!(args.iter().any(|a| a == "-ffunction-sections"), "{args:?}");
        assert!(args.iter().any(|a| a == "-fno-stack-protector"), "{args:?}");
        // No CL-style switches reach the gnu driver: those were the WA-s2n9/9b
        // `/Zl` `/GS-` patches on a clang-cl object.
        assert!(args.iter().all(|a| !a.starts_with('/')), "{args:?}");
        assert!(!args.iter().any(|a| a.contains("clang-cl")));

        let (cc, args) = gc_parity_stub_compile_command(CoffStubToolchain::Msvc, "clang", c, o);
        assert_eq!(cc, "clang-cl");
        assert!(args.iter().any(|a| a == "/Gy"), "{args:?}");
    }

    #[test]
    fn rust_internals_are_never_stub_candidates() {
        for name in [
            "std::env::_var_os",
            "core::option::unwrap_failed",
            "__rustc::__rust_alloc",
            "<core::fmt::Formatter>::debug_struct",
            "_RNvNtCs6DFWowmz9po_4core6option13unwrap_failed",
        ] {
            assert!(is_rust_internal_symbol(name), "{name}");
        }
        for name in ["rt_cuda_malloc", "DocBlock::Heading", "EditSession._find_doc_index"] {
            assert!(!is_rust_internal_symbol(name), "{name}");
        }
    }

    #[test]
    fn stub_source_traps_loudly_and_rejects_non_labels() {
        let source = coff_gc_parity_stub_source(&["rt_x".to_string(), "T.m".to_string()]).unwrap();
        assert!(source.contains("__asm__(\"rt_x\")") && source.contains("__asm__(\"T.m\")"));
        assert!(source.contains("abort();") && source.contains("fatal: called unresolved symbol"));
        assert!(coff_gc_parity_stub_source(&["a b".to_string()]).is_err());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};

    fn freestanding_stub_env_lock() -> &'static Mutex<()> {
        static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        LOCK.get_or_init(|| Mutex::new(()))
    }

    fn with_freestanding_stub_env<T>(
        no_fallback: Option<&str>,
        allow: Option<&str>,
        strict: Option<&str>,
        f: impl FnOnce() -> T,
    ) -> T {
        let _guard = freestanding_stub_env_lock().lock().unwrap();
        let names = [
            "SIMPLE_NO_STUB_FALLBACK",
            "SIMPLE_ALLOW_FREESTANDING_STUBS",
            "SIMPLE_STRICT_FREESTANDING_PRECHECK",
        ];
        let previous = names.map(|name| std::env::var(name).ok());
        for (name, value) in names.into_iter().zip([no_fallback, allow, strict]) {
            match value {
                Some(value) => std::env::set_var(name, value),
                None => std::env::remove_var(name),
            }
        }
        let result = f();
        for (name, value) in names.into_iter().zip(previous) {
            match value {
                Some(value) => std::env::set_var(name, value),
                None => std::env::remove_var(name),
            }
        }
        result
    }

    #[test]
    fn no_stub_fallback_overrides_freestanding_stub_opt_in() {
        with_freestanding_stub_env(Some("1"), Some("1"), None, || {
            assert_eq!(
                freestanding_unresolved_mode(),
                FreestandingUnresolvedMode::DeferToLinker
            );
        });
        with_freestanding_stub_env(Some("1"), Some("1"), Some("1"), || {
            assert_eq!(
                freestanding_unresolved_mode(),
                FreestandingUnresolvedMode::StrictPrecheck
            );
        });
    }

    #[test]
    fn no_stub_fallback_prevents_freestanding_stub_artifact_creation() {
        use std::process::Command;

        let dir = tempfile::tempdir().unwrap();
        let source = dir.path().join("unresolved.c");
        let object = dir.path().join("unresolved.o");
        std::fs::write(
            &source,
            "extern long acceptance_missing_symbol(void); long acceptance_probe(void) { return acceptance_missing_symbol(); }\n",
        )
        .unwrap();
        let compile = Command::new("cc")
            .arg("-c")
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));

        let generated = with_freestanding_stub_env(Some("1"), Some("1"), None, || {
            generate_stub_object_freestanding(
                dir.path(),
                std::slice::from_ref(&object),
                &[],
                "aarch64-unknown-none",
                "armv8-a",
                "lp64",
                dir.path(),
                Path::new("acceptance-kernel.elf"),
            )
        })
        .expect("strict no-fallback must defer unresolved symbols to the real linker");

        assert!(generated.is_none(), "no-fallback unexpectedly generated {generated:?}");
        assert!(
            !dir.path().join("_stubs_freestanding.c").exists(),
            "no-fallback must not create a freestanding weak-stub source artifact"
        );
        assert!(
            !dir.path().join("_stubs_freestanding.o").exists(),
            "no-fallback must not create a freestanding weak-stub object artifact"
        );
    }
    #[test]
    fn stale_module_move_is_detected_and_rt_channels_are_untouched() {
        // The live 2026-07-28 instance: `skip_wrap_spaces` moved from the
        // `_layout` module to `_foundation`; a stale cached caller object kept
        // the dead `_layout` reference while the real body sits in the same link.
        let dead = "lib__gc_async_mut__gpu__browser_engine__renderer_layout__skip_wrap_spaces";
        let live = "lib__gc_async_mut__gpu__browser_engine__renderer_foundation__skip_wrap_spaces";
        let defined: HashSet<String> = [live, "os__kernel__mm__map_page"]
            .iter()
            .map(|s| (*s).to_string())
            .collect();

        let report = stale_module_move_report(&[dead.to_string()], &defined)
            .expect("a dead module-prefixed reference with a live sibling must be reported");
        assert!(report.contains(dead), "report names the dead symbol");
        assert!(report.contains(live), "report names the module it moved to");
        assert!(report.contains("stale object cache"), "report names the cause");

        // No sibling under a different prefix -> not this class, stays quiet.
        assert!(stale_module_move_report(&["lib__common__text__genuinely_absent".to_string()], &defined).is_none());

        // `rt_*` externs are a different channel and must not be disturbed.
        assert!(simple_module_symbol_tail("rt_array_copy").is_none());
        assert!(stale_module_move_report(&["rt_array_copy".to_string()], &defined).is_none());

        // A symbol undefined in one object and defined in another under the SAME
        // name is ordinary cross-object linkage, not a move.
        assert!(stale_module_move_report(&[live.to_string()], &defined).is_none());

        // Tail extraction takes everything after the LAST separator.
        assert_eq!(simple_module_symbol_tail(live), Some("skip_wrap_spaces"));
        assert_eq!(simple_module_symbol_tail("os__kernel__mm__map_page"), Some("map_page"));
    }

    #[test]
    fn unresolved_bytespan_method_is_refused_before_weak_stub_fallback() {
        use std::process::Command;

        let missing = "lib__common__bytes__span__ByteSpan_dot_starts_with";
        let dir = tempfile::tempdir().unwrap();
        let source = dir.path().join("bytespan_missing_method.c");
        let object = dir.path().join("bytespan_missing_method.o");
        std::fs::write(
            &source,
            "extern long lib__common__bytes__span__ByteSpan_dot_starts_with(void);\n\
             long lib__common__bytes__span__ByteSpan_dot_len(void) { return 1; }\n\
             long bytespan_probe(void) {\n\
                 return lib__common__bytes__span__ByteSpan_dot_starts_with();\n\
             }\n",
        )
        .unwrap();
        let compile = Command::new("cc")
            .arg("-c")
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));

        let report = with_freestanding_stub_env(None, Some("1"), None, || {
            generate_stub_object_freestanding(
                dir.path(),
                std::slice::from_ref(&object),
                &[],
                "x86_64-unknown-none",
                "x86-64",
                "",
                dir.path(),
                Path::new("bytespan-kernel.elf"),
            )
        })
        .expect_err("a missing ByteSpan method must fail before a weak stub is emitted");
        assert!(report.contains(missing));
        assert!(report.contains("freestanding link refused"));
        assert!(report.contains("weak nil-returning stub"));
        assert!(!dir.path().join("_stubs_freestanding.c").exists());
        assert!(!dir.path().join("_stubs_freestanding.o").exists());
    }

    #[test]
    fn compatibility_aliases_use_gc_boundaries_and_elf_discards_siblings() {
        assert_ne!(
            alias_gc_section(TargetOS::Linux, 0),
            alias_gc_section(TargetOS::Linux, 1)
        );
        assert!(alias_gc_section(TargetOS::Windows, 0).contains(".text$stub_0"));
        assert_eq!(alias_gc_prelude(TargetOS::MacOS), ".subsections_via_symbols\n");

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            use std::fs;
            use std::process::Command;

            let dir = tempfile::tempdir().unwrap();
            let aliases = dir.path().join("aliases.s");
            let main = dir.path().join("main.c");
            let binary = dir.path().join("probe");
            fs::write(
                &aliases,
                format!(
                    "{} .weak used_alias\nused_alias:\n  jmp used_target\n\n{} .weak unused_alias\nunused_alias:\n  jmp missing_sibling_target\n\n.section .note.GNU-stack,\"\",@progbits\n",
                    alias_gc_section(TargetOS::Linux, 0),
                    alias_gc_section(TargetOS::Linux, 1),
                ),
            )
            .unwrap();
            fs::write(
                &main,
                "extern long used_alias(void); long used_target(void) { return 7; } int main(void) { return used_alias() != 7; }\n",
            )
            .unwrap();

            let link = Command::new("cc")
                .arg("-ffunction-sections")
                .arg("-Wl,--gc-sections")
                .arg(&main)
                .arg(&aliases)
                .arg("-o")
                .arg(&binary)
                .output()
                .unwrap();
            assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
            assert!(Command::new(&binary).status().unwrap().success());
        }
    }

    #[test]
    fn runtime_owned_symbols_are_not_suffix_aliased() {
        let defined = HashSet::from(["m_01_unit__spec__rt_hashmap_new".to_string()]);

        assert_eq!(resolve_defined_suffix_alias("__rt_hashmap_new", &defined), None);
        assert_eq!(resolve_defined_suffix_alias("rt_thread_join", &defined), None);
    }

    #[test]
    fn reserved_platform_assert_is_not_a_simple_suffix_owner() {
        let defined = HashSet::from(["__assert".to_string()]);
        assert_eq!(resolve_defined_suffix_alias("assert", &defined), None);
        let defined = HashSet::from(["__libc__helper".to_string()]);
        assert_eq!(resolve_defined_suffix_alias("helper", &defined), None);
    }

    #[test]
    fn non_runtime_symbols_can_still_suffix_alias() {
        let defined = HashSet::from(["m_01_unit__spec__helper".to_string()]);

        assert_eq!(
            resolve_defined_suffix_alias("helper", &defined),
            Some("m_01_unit__spec__helper".to_string())
        );
    }

    #[test]
    fn qualified_alias_prefers_unique_full_module_suffix() {
        let defined = HashSet::from([
            "nogc_sync_mut__io__env_ops__env_get".to_string(),
            "common__config__env_get".to_string(),
        ]);

        assert_eq!(
            resolve_defined_suffix_alias("io__env_ops__env_get", &defined),
            Some("nogc_sync_mut__io__env_ops__env_get".to_string())
        );
        assert_eq!(
            resolve_defined_suffix_alias("_io__env_ops__env_get", &defined),
            Some("nogc_sync_mut__io__env_ops__env_get".to_string())
        );
        assert_eq!(resolve_defined_suffix_alias("other__env_get", &defined), None);
    }

    #[test]
    fn ambiguous_short_alias_is_rejected() {
        let defined = HashSet::from([
            "tier_x86_64__app__cli__run_check".to_string(),
            "tier_scalar__tool__check__run_check".to_string(),
        ]);

        assert_eq!(resolve_defined_suffix_alias("run_check", &defined), None);
    }

    #[test]
    fn fabricated_stub_baseline_parses_rows_and_comments() {
        let rows = parse_fabricated_stub_baseline(
            "# header\n\nkernel.elf rt_array_copy  # debt\n kernel.elf rt_dma_alloc\nother.elf rt_x\n",
        )
        .unwrap();
        assert_eq!(rows.len(), 3);
        assert!(rows.contains(&("kernel.elf".to_string(), "rt_array_copy".to_string())));
        assert!(rows.contains(&("other.elf".to_string(), "rt_x".to_string())));
    }

    #[test]
    fn malformed_baseline_row_is_an_error_not_an_empty_baseline() {
        assert!(parse_fabricated_stub_baseline("kernel.elf\n").is_err());
        assert!(parse_fabricated_stub_baseline("a b c\n").is_err());
    }

    #[test]
    fn new_fabricated_symbols_are_partitioned_out() {
        let rows = parse_fabricated_stub_baseline("kernel.elf rt_known\n").unwrap();
        let (known, new_syms) = partition_fabricated_against_baseline(
            &rows,
            "kernel.elf",
            &["rt_known".to_string(), "rt_brand_new".to_string()],
        );
        assert_eq!(known, vec!["rt_known".to_string()]);
        assert_eq!(new_syms, vec!["rt_brand_new".to_string()]);
    }

    #[test]
    fn baseline_rows_are_scoped_per_entry() {
        let rows = parse_fabricated_stub_baseline("other.elf rt_known\n").unwrap();
        let (known, new_syms) = partition_fabricated_against_baseline(&rows, "kernel.elf", &["rt_known".to_string()]);
        assert!(known.is_empty());
        assert_eq!(new_syms, vec!["rt_known".to_string()]);
    }

    #[test]
    fn rewrite_replaces_only_the_target_entry_and_keeps_comments() {
        let existing = "# doc line\nkernel.elf rt_old\nother.elf rt_keep\n";
        let updated =
            rewrite_fabricated_stub_baseline(existing, "kernel.elf", &["rt_a".to_string(), "rt_b".to_string()]);
        assert!(updated.contains("# doc line"));
        assert!(updated.contains("other.elf rt_keep"));
        assert!(!updated.contains("kernel.elf rt_old"));
        assert!(updated.contains("kernel.elf rt_a"));
        assert!(updated.contains("kernel.elf rt_b"));
        // The rewrite output must round-trip through the parser.
        let rows = parse_fabricated_stub_baseline(&updated).unwrap();
        assert_eq!(rows.len(), 3);
    }

    #[test]
    fn fabricated_release_functions_are_reported_by_name() {
        let quiet = ["rt_cuda_mem_free".to_string(), "rt_known".to_string()];
        assert_eq!(fabricated_release_report("kernel.elf", &quiet), None);
        let leaky = ["rt_known".to_string(), "rt_free".to_string(), "rt_enum_release_fresh".to_string()];
        let msg = fabricated_release_report("kernel.elf", &leaky).expect("release stubs must be reported");
        assert!(msg.contains("E-FABRICATED-RELEASE") && msg.contains("rt_free, rt_enum_release_fresh"), "{msg}");
        assert!(!msg.contains("rt_known"), "{msg}");
    }

    #[test]
    fn entry_key_is_the_output_basename() {
        assert_eq!(
            fabricated_stub_entry_key(Path::new("/a/b/simple_wm_kernel.elf")),
            "simple_wm_kernel.elf"
        );
    }

    #[test]
    fn ratchet_fires_on_new_symbol_for_baselined_entry_and_passes_on_known() {
        // End-to-end fire-path probe of check_fabricated_stub_ratchet itself:
        // a baselined entry with a NEW fabricated symbol must be a hard Err,
        // and the identical build with only known symbols must pass. This is
        // the vacuity check for the gate -- the pure helpers are covered
        // above, but only this function decides pass/fail.
        let dir = std::env::temp_dir().join(format!("fabricated_ratchet_fire_test_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let baseline = dir.join("baseline.sdn");
        std::fs::write(&baseline, "kernel.elf rt_known\n").unwrap();
        // Point the checker at the temp baseline. No other test reads these
        // env vars, so per-process mutation cannot race a parallel test.
        // Clear the write/strict knobs in case the ambient environment set
        // them -- either would change the pass/fail decision under test.
        std::env::remove_var("SIMPLE_FABRICATED_STUB_BASELINE_WRITE");
        std::env::remove_var("SIMPLE_STRICT_FABRICATED_STUB_RATCHET");
        std::env::set_var("SIMPLE_FABRICATED_STUB_BASELINE", &baseline);

        let known_only = ["rt_known".to_string()];
        let ok = check_fabricated_stub_ratchet(&dir, Path::new("kernel.elf"), &known_only);

        let with_new = ["rt_known".to_string(), "rt_probe_new_symbol".to_string()];
        let fired = check_fabricated_stub_ratchet(&dir, Path::new("kernel.elf"), &with_new);

        // Strict accepts a baselined release function, rejects a new one, and
        // does not stop the baseline from being written.
        std::fs::write(&baseline, "kernel.elf rt_string_builder_free\n").unwrap();
        std::env::set_var("SIMPLE_STRICT_FABRICATED_STUB_RATCHET", "1");
        let old_release = ["rt_string_builder_free".to_string()];
        let strict_known = check_fabricated_stub_ratchet(&dir, Path::new("kernel.elf"), &old_release);
        let new_release = ["rt_string_builder_free".to_string(), "rt_rc_release".to_string()];
        let strict_new = check_fabricated_stub_ratchet(&dir, Path::new("kernel.elf"), &new_release);
        let strict_unbaselined = check_fabricated_stub_ratchet(&dir, Path::new("other.elf"), &old_release);
        std::env::set_var("SIMPLE_FABRICATED_STUB_BASELINE_WRITE", "1");
        let strict_write = check_fabricated_stub_ratchet(&dir, Path::new("kernel.elf"), &new_release);
        let written = std::fs::read_to_string(&baseline).unwrap();
        std::env::remove_var("SIMPLE_FABRICATED_STUB_BASELINE_WRITE");
        std::env::remove_var("SIMPLE_STRICT_FABRICATED_STUB_RATCHET");

        std::env::remove_var("SIMPLE_FABRICATED_STUB_BASELINE");
        let _ = std::fs::remove_dir_all(&dir);

        assert!(strict_known.is_ok(), "strict must accept a baselined release: {strict_known:?}");
        assert!(strict_new.expect_err("strict must reject a new release").contains("rt_rc_release"));
        assert!(strict_unbaselined.is_err(), "strict must reject an unbaselined entry");
        assert!(strict_write.is_ok() && written.contains("kernel.elf rt_rc_release"), "{strict_write:?} {written}");
        assert!(ok.is_ok(), "known-only fabricated set must pass: {ok:?}");
        let err = fired.expect_err("a NEW fabricated symbol on a baselined entry must fail the link");
        assert!(
            err.contains("rt_probe_new_symbol"),
            "ratchet error must name the new symbol: {err}"
        );
    }

    #[test]
    fn freestanding_unresolved_stubs_trap_and_name_missing_symbol() {
        let syms = vec!["rt_missing_alpha".to_string(), "rt_missing_beta".to_string()];

        // Bare link set (no rt_panic, no serial_puts): records symbol name and traps; never returns 0.
        let bare = freestanding_unresolved_stub_source(&syms, &HashSet::new());
        assert!(!bare.contains("return 0;"), "must never fabricate a 0-returning stub:\n{bare}");
        assert!(bare.contains("__builtin_trap();"), "{bare}");
        assert!(bare.contains("freestanding target has no rt_missing_alpha"), "{bare}");
        assert!(bare.contains("freestanding target has no rt_missing_beta"), "{bare}");
        assert!(bare.contains("__asm__(\"rt_missing_alpha\")"), "{bare}");
        assert!(bare.contains("__asm__(\"rt_missing_beta\")"), "{bare}");
        assert!(!bare.contains("rt_panic("), "{bare}");
        assert!(!bare.contains("serial_puts("), "{bare}");

        // Link set defining rt_panic: routes through rt_panic(msg, msg_len) before trap.
        let with_panic = freestanding_unresolved_stub_source(&syms, &HashSet::from(["rt_panic".to_string()]));
        assert!(with_panic.contains("extern void rt_panic(const char *msg, __stub_i64 len);"), "{with_panic}");
        assert!(with_panic.contains("rt_panic(msg, msg_len);"), "{with_panic}");
        assert!(!with_panic.contains("return 0;"), "{with_panic}");

        // Link set defining serial_puts (without rt_panic): prints message via serial_puts before trap.
        let with_serial = freestanding_unresolved_stub_source(&syms, &HashSet::from(["serial_puts".to_string()]));
        assert!(with_serial.contains("extern void serial_puts(const char *msg);"), "{with_serial}");
        assert!(with_serial.contains("serial_puts(\"[PANIC] \");"), "{with_serial}");
        assert!(!with_serial.contains("return 0;"), "{with_serial}");

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            use std::process::Command;

            let dir = tempfile::tempdir().unwrap();
            // 1. Bare trap probe: calling the missing symbol terminates via trap, never exit 0.
            let stub_c = dir.path().join("stub_bare.c");
            let stub_o = dir.path().join("stub_bare.o");
            let main_c = dir.path().join("main_bare.c");
            let bin_bare = dir.path().join("probe_bare");
            std::fs::write(
                &stub_c,
                format!("typedef long long __stub_i64;\n{bare}"),
            )
            .unwrap();
            let c1 = Command::new("cc")
                .args(["-c", "-ffreestanding", "-nostdlib", "-fno-pie", "-ffunction-sections", "-fdata-sections"])
                .arg(&stub_c)
                .arg("-o")
                .arg(&stub_o)
                .output()
                .unwrap();
            assert!(c1.status.success(), "{}", String::from_utf8_lossy(&c1.stderr));
            std::fs::write(
                &main_c,
                "extern long long rt_missing_alpha(void);\nint main(void) { return (int)rt_missing_alpha(); }\n",
            )
            .unwrap();
            let l1 = Command::new("cc")
                .arg("-no-pie")
                .arg(&main_c)
                .arg(&stub_o)
                .arg("-o")
                .arg(&bin_bare)
                .output()
                .unwrap();
            assert!(l1.status.success(), "{}", String::from_utf8_lossy(&l1.stderr));
            let run1 = Command::new(&bin_bare).output().unwrap();
            assert!(
                !run1.status.success(),
                "calling a freestanding missing-function stub must stop the program, not return 0"
            );

            // 2. rt_panic probe: calling the missing symbol passes its exact name to rt_panic.
            let stub_p_c = dir.path().join("stub_panic.c");
            let stub_p_o = dir.path().join("stub_panic.o");
            let main_p_c = dir.path().join("main_panic.c");
            let bin_panic = dir.path().join("probe_panic");
            std::fs::write(
                &stub_p_c,
                format!("typedef long long __stub_i64;\n{with_panic}"),
            )
            .unwrap();
            let c2 = Command::new("cc")
                .args(["-c", "-ffreestanding", "-nostdlib", "-fno-pie", "-ffunction-sections", "-fdata-sections"])
                .arg(&stub_p_c)
                .arg("-o")
                .arg(&stub_p_o)
                .output()
                .unwrap();
            assert!(c2.status.success(), "{}", String::from_utf8_lossy(&c2.stderr));
            std::fs::write(
                &main_p_c,
                "#include <stdio.h>\n#include <stdlib.h>\n\
                 extern long long rt_missing_alpha(void);\n\
                 void rt_panic(const char *msg, long long len) { fwrite(msg, 1, (size_t)len, stderr); fputc('\\n', stderr); fflush(stderr); exit(77); }\n\
                 int main(void) { return (int)rt_missing_alpha(); }\n",
            )
            .unwrap();
            let l2 = Command::new("cc")
                .arg("-no-pie")
                .arg(&main_p_c)
                .arg(&stub_p_o)
                .arg("-o")
                .arg(&bin_panic)
                .output()
                .unwrap();
            assert!(l2.status.success(), "{}", String::from_utf8_lossy(&l2.stderr));
            let run2 = Command::new(&bin_panic).output().unwrap();
            assert_eq!(run2.status.code(), Some(77));
            assert_eq!(
                String::from_utf8_lossy(&run2.stderr).trim(),
                "freestanding target has no rt_missing_alpha"
            );
        }
    }

    #[test]
    fn shipped_baseline_file_parses() {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .and_then(|p| p.parent())
            .map(std::path::Path::to_path_buf)
            .unwrap();
        let path = repo_root.join("config/freestanding_fabricated_stub_baseline.sdn");
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        parse_fabricated_stub_baseline(&text).unwrap();
        assert!(
            text.contains("SIMPLE_FABRICATED_STUB_BASELINE_WRITE"),
            "baseline file must document the regeneration procedure the code implements"
        );
    }

    fn unique_temp_dir(tag: &str) -> PathBuf {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        std::env::temp_dir().join(format!("simple-{tag}-{}-{nanos}", std::process::id()))
    }

    #[test]
    fn macos_sdk_scan_libs_collects_existing_tbds() {
        let sdk = unique_temp_dir("sdk-scan");
        let touch = |rel: &str| {
            let p = sdk.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, b"").unwrap();
        };
        touch("usr/lib/libSystem.B.tbd");
        touch("usr/lib/system/libsystem_c.tbd");
        touch("usr/lib/system/libsystem_kernel.tbd");
        touch("usr/lib/system/readme.txt");
        touch("usr/lib/libz.tbd");
        touch("System/Library/Frameworks/CoreFoundation.framework/CoreFoundation.tbd");
        let got = macos_sdk_scan_libs(&sdk, &["z", "missing"], &["CoreFoundation", "Missing"]);
        let want: Vec<PathBuf> = [
            "usr/lib/libSystem.B.tbd",
            "usr/lib/system/libsystem_c.tbd",
            "usr/lib/system/libsystem_kernel.tbd",
            "usr/lib/libz.tbd",
            "System/Library/Frameworks/CoreFoundation.framework/CoreFoundation.tbd",
        ]
        .iter()
        .map(|rel| sdk.join(rel))
        .collect();
        let _ = std::fs::remove_dir_all(&sdk);
        assert_eq!(got, want);
    }

    #[test]
    fn optional_weak_hook_symbols_match_macos_weak_runtime_hooks() {
        for sym in [
            "worker_loop_entry",
            "_worker_loop_entry",
            "simple_note_user_threads_started",
            "_simple_note_user_threads_started",
            "spl_immortal_registry_freeze_for_fork_child_v1",
            "_spl_immortal_registry_freeze_for_fork_child_v1",
            "rt_heap_set_external_ptr_checker",
            "_rt_heap_set_external_ptr_checker",
        ] {
            assert!(
                is_optional_weak_hook_symbol(sym),
                "optional weak runtime hook {sym} must be exempted from nil-stub fabrication"
            );
        }
        assert!(!is_optional_weak_hook_symbol("user_missing_symbol"));
        assert!(!is_optional_weak_hook_symbol("_user_missing_symbol"));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_sdk_scan_finds_libsystem_symbols() {
        let Some(sdk) = macos_sdk_root() else {
            eprintln!("skip: no macOS SDK (SDKROOT unset and xcrun failed)");
            return;
        };
        let plat = simple_common::platform::link_config::PlatformLinkConfig::for_host();
        let frameworks = simple_common::platform::link_config::PlatformLinkConfig::macos_frameworks();
        let paths = macos_sdk_scan_libs(&sdk, &plat.libraries, &frameworks);
        assert!(!paths.is_empty(), "SDK at {} yielded no .tbd files", sdk.display());
        let mut defined = HashSet::new();
        scan_defined_symbols(&paths, &plat.nm_flags, &mut defined).unwrap();
        assert!(defined.contains("_proc_pidinfo"), "_proc_pidinfo not found in SDK stubs");
        assert!(defined.contains("_environ"), "_environ not found in SDK stubs");
    }
}
