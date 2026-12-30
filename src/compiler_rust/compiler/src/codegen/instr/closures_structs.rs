// Closure and struct initialization helpers.

use cranelift_codegen::ir::{condcodes::IntCC, types, AbiParam, InstBuilder, MemFlags, Signature};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId, Linkage, Module};

use crate::hir::TypeId;
use crate::mir::VReg;

use super::super::types_util::type_id_to_cranelift;
use super::helpers::{
    string_cp_len_ref, tuple_len_ref,
    adapted_call, call_runtime_1, call_runtime_2, call_runtime_2_void, call_runtime_3, create_string_constant,
    float_to_int_saturating, get_vreg_or_default, indirect_call_with_result, inline_runtime_len_value,
};
use super::{InstrContext, InstrResult};

fn resolve_unique_module_qualified_func<M: Module>(ctx: &InstrContext<'_, M>, name: &str) -> Option<FuncId> {
    // The suffix rule (mangling boundary, flatten-owner exclusion, uniqueness
    // over distinct ids) lives with the index that answers it in O(bucket)
    // instead of a scan over every declared function per probe:
    // `codegen::func_id_table::FuncIdTable::resolve_unique_module_qualified`.
    ctx.func_ids.resolve_unique_module_qualified(name)
}

fn resolve_unique_module_qualified_import<M: Module>(ctx: &InstrContext<'_, M>, name: &str) -> Option<String> {
    let sanitized = name.replace('.', "_dot_");
    let tail = sanitized.rsplit("__").next().unwrap_or(sanitized.as_str());
    let suffix = format!("__{}", tail);
    let mut names: Vec<String> = Vec::new();
    for candidate in ctx.use_map.values().chain(ctx.import_map.values()) {
        let candidate_sanitized = candidate.replace('.', "_dot_");
        // Same mangling-boundary rule as resolve_unique_module_qualified_func.
        if candidate_sanitized
            .strip_suffix(&suffix)
            .is_some_and(|prefix| !prefix.is_empty() && !prefix.ends_with('_'))
            && !names.iter().any(|n| n == candidate)
        {
            names.push(candidate.clone());
        }
    }
    if names.len() == 1 {
        names.first().cloned()
    } else {
        None
    }
}

fn erased_receiver_should_fall_through_ambiguous_method(receiver_ty: Option<TypeId>, method: &str) -> bool {
    matches!(receiver_ty, None | Some(TypeId::ANY)) && matches!(method, "to_string" | "to_text" | "str")
}

/// Default-off observability for the receiver-type-BLIND bare-method bind.
///
/// See `doc/08_tracking/bug/codegen_bare_method_receiver_type_blind_candidate_selection_2026-07-28.md`.
/// When a method call's receiver type was ERASED, the call reaches codegen as a
/// bare (dot-less) name and is bound to a `Type_dot_<method>` symbol by NAME
/// SUFFIX ALONE — the receiver type is never consulted. When exactly one such
/// symbol is linked into the module there is no ambiguity to report, so the
/// existing `[CODEGEN-AMBIGUOUS-METHOD]` diagnostic stays silent and a wrong
/// bind is only discovered later as a guest page fault (`starts_with`,
/// `ends_with`, `slice` were each found that way).
///
/// This reports every such bind so the class can be enumerated at compile time.
/// It is PURELY a report: it never changes which candidate is selected. Enable
/// with `SIMPLE_DEBUG_ERASED_RECEIVER_BIND=1` (alongside the existing
/// `SIMPLE_DEBUG_METHOD_DISPATCH` knob).
fn erased_receiver_bind_diag_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("SIMPLE_DEBUG_ERASED_RECEIVER_BIND").is_ok())
}

/// Optional/Result helper methods that are lowered to tag-dispatching runtime
/// helpers and must never be rebound to a same-named user method by name alone.
pub(crate) fn is_enum_helper_method_name(method: &str) -> bool {
    matches!(
        method,
        "unwrap"
            | "unwrap_or"
            | "unwrap_or_else"
            | "unwrap_err"
            | "expect"
            | "is_some"
            | "is_none"
            | "is_ok"
            | "is_err"
    )
}

fn report_erased_receiver_bind(
    caller: &str,
    method: &str,
    arg_count: usize,
    receiver_ty: Option<TypeId>,
    candidate: &str,
    candidate_count: usize,
) {
    if !erased_receiver_bind_diag_enabled() {
        return;
    }
    eprintln!(
        "[CODEGEN-ERASED-RECEIVER-BIND] in '{}' bare method '{}'({} args) receiver_ty={:?} bound by name-suffix alone to '{}' ({} candidate(s)) — receiver type is NOT checked; if the receiver is not that type this is a silent miscall",
        caller, method, arg_count, receiver_ty, candidate, candidate_count
    );
}

/// A method-call lookup name with the receiver's static type as qualifier is
/// spelled `Type.method`, and every bare-builtin policy in this file keys on
/// `!lookup_name.contains('.')` to mean "the receiver type was ERASED". That
/// test has a hole: when the receiver's static type is `TypeId::VOID` the
/// qualifier is stringified anyway, so an erased receiver arrives as
/// `void.method` — which contains a dot and therefore reads as a genuine
/// type-qualified call to every one of those policies.
///
/// `void` is not a type a receiver can have; it is the absence of one. This
/// returns the method segment for such a pseudo-qualifier and the name
/// unchanged otherwise, so the erasure policies see `void.len` for what it is.
///
/// Found by the native-vs-interpreter differential census, 2026-09-13
/// (`doc/10_metrics/infra/native_interp_differential_2026-09-13.md`, class
/// `crash`): `if freqs.len() == 0` in `most_common_char`
/// (`src/lib/common/text_advanced.spl`) has a receiver from an un-annotated
/// function, hence `TypeId::VOID`, and reached codegen as `void.len`. The
/// diagnostic line was
/// `bare method 'void.len'(0 args) receiver_ty=Some(TypeId(0)) bound by
/// name-suffix alone to 'StringBuilder_dot_len'`, and that method tail-calls
/// `StringBuilder.to_text`, which loads field 0 of a receiver that was never
/// passed: SEGV at `StringBuilder_dot_to_text+16`, `ldr x28,[x8]`, x8 = 0.
/// Bind an UNQUALIFIED method name to a cross-module target only when the
/// scan found exactly one distinct candidate.
///
/// A bare name carries no receiver-type evidence, so two or more same-named
/// methods in the link closure are indistinguishable here. Picking one is a
/// silent miscompile (the caller runs another type's body); refusing leaves
/// the name bare for codegen's tag-dispatching builtin lowering, which is
/// correct for every receiver shape, and reports the ambiguity by name.
fn unique_unqualified_rebind<'a>(hits: &[&'a str], lookup_name: &str, source: &str) -> Option<&'a str> {
    match hits {
        [] => None,
        [single] => Some(single),
        many => {
            eprintln!(
                "warning: refusing to bind unqualified method `{}` -- {} same-named candidates in {} ({}); \
                 the receiver type was erased before codegen, so no candidate can be chosen soundly",
                lookup_name,
                many.len(),
                source,
                many.join(", ")
            );
            None
        }
    }
}

const TEXT_HASH_OWNERS: [&str; 4] = ["text", "str", "String", "string"];

fn is_declared_text_hash_key(key: &str) -> bool {
    TEXT_HASH_OWNERS
        .iter()
        .any(|owner| qualified_method_owner_matches(owner, key, "hash"))
}

fn text_hash_ambiguous_error(func_name: &str, candidates: &[String]) -> String {
    format!(
        "[CODEGEN-AMBIGUOUS-METHOD] in '{}' qualified text hash has {} candidates: [{}] — refusing to pick an arbitrary target.",
        func_name,
        candidates.len(),
        candidates.join(", ")
    )
}

fn text_hash_func_arity_matches<M: Module>(
    ctx: &InstrContext<'_, M>,
    key: &str,
    id: FuncId,
    wanted: usize,
) -> bool {
    crate::codegen::xlate_view::func_decl_linkage_params(&*ctx.module, id).1 == wanted
        && ctx.fn_arities.get(key).is_none_or(|&arity| arity == wanted)
}

fn resolve_declared_text_hash_func_id<M: Module>(
    ctx: &InstrContext<'_, M>,
    arg_count: usize,
) -> Result<Option<FuncId>, String> {
    let wanted = arg_count + 1;
    let mut use_targets: Vec<String> = Vec::new();
    for (raw, mangled) in ctx.use_map.iter() {
        if !(is_declared_text_hash_key(raw) || is_declared_text_hash_key(mangled)) {
            continue;
        }
        if ctx.fn_arities.get(mangled.as_str()).is_some_and(|&arity| arity != wanted) {
            continue;
        }
        let mangled_sanitized = mangled.replace('.', "_dot_");
        if let Some(id) = ctx
            .func_ids
            .get(mangled.as_str())
            .or_else(|| ctx.func_ids.get(&mangled_sanitized))
            .copied()
        {
            if crate::codegen::xlate_view::func_decl_linkage_params(&*ctx.module, id).1 != wanted {
                continue;
            }
        }
        if !use_targets.iter().any(|seen| seen == mangled) {
            use_targets.push(mangled.clone());
        }
    }
    if use_targets.len() > 1 {
        use_targets.sort();
        return Err(text_hash_ambiguous_error(&ctx.func.name, &use_targets));
    }
    if let Some(mangled) = use_targets.first() {
        let mangled_sanitized = mangled.replace('.', "_dot_");
        let id = ctx
            .func_ids
            .get(mangled.as_str())
            .or_else(|| ctx.func_ids.get(&mangled_sanitized))
            .copied();
        return Ok(id.filter(|&fid| text_hash_func_arity_matches(ctx, mangled, fid, wanted)));
    }

    let mut matching: Vec<(String, FuncId)> = Vec::new();
    for (cand_name, &cand_id) in ctx.func_ids.iter_method_suffix("hash") {
        if !is_declared_text_hash_key(cand_name) {
            continue;
        }
        if !text_hash_func_arity_matches(ctx, cand_name, cand_id, wanted) {
            continue;
        }
        if !matching.iter().any(|(_, seen)| *seen == cand_id) {
            matching.push((cand_name.clone(), cand_id));
        }
    }
    if matching.len() > 1 {
        let mut names: Vec<String> = matching.into_iter().map(|(k, _)| k).collect();
        names.sort();
        return Err(text_hash_ambiguous_error(&ctx.func.name, &names));
    }
    Ok(matching.first().map(|(_, id)| *id))
}

fn resolve_declared_text_hash_import<M: Module>(
    ctx: &InstrContext<'_, M>,
    arg_count: usize,
) -> Result<Option<String>, String> {
    let wanted = arg_count + 1;
    let collect_from = |map: &std::collections::HashMap<String, String>| -> Vec<String> {
        let mut hits: Vec<String> = Vec::new();
        for (raw, mangled) in map.iter() {
            // Only match qualified text/str/String/string `.hash` / `_dot_hash`
            // entries — never bare or `{owner}_hash` free functions.
            if !(is_declared_text_hash_key(raw) || is_declared_text_hash_key(mangled)) {
                continue;
            }
            if ctx.fn_arities.get(mangled.as_str()).is_some_and(|&arity| arity != wanted) {
                continue;
            }
            let mangled_sanitized = mangled.replace('.', "_dot_");
            if let Some(id) = ctx
                .func_ids
                .get(mangled.as_str())
                .or_else(|| ctx.func_ids.get(&mangled_sanitized))
                .copied()
            {
                if crate::codegen::xlate_view::func_decl_linkage_params(&*ctx.module, id).1 != wanted {
                    continue;
                }
            }
            if !hits.iter().any(|seen| seen == mangled) {
                hits.push(mangled.clone());
            }
        }
        hits.sort();
        hits
    };

    let use_hits = collect_from(ctx.use_map);
    if use_hits.len() > 1 {
        return Err(text_hash_ambiguous_error(&ctx.func.name, &use_hits));
    }
    if let Some(mangled) = use_hits.first() {
        return Ok(Some(mangled.clone()));
    }

    let mut ambiguous_keys: Vec<String> = TEXT_HASH_OWNERS
        .iter()
        .flat_map(|owner| [format!("{owner}.hash"), format!("{owner}_dot_hash")])
        .filter(|key| ctx.ambiguous_names.contains(key))
        .collect();
    ambiguous_keys.sort();
    ambiguous_keys.dedup();
    if !ambiguous_keys.is_empty() {
        return Err(text_hash_ambiguous_error(&ctx.func.name, &ambiguous_keys));
    }

    let import_hits = collect_from(ctx.import_map);
    if import_hits.len() > 1 {
        return Err(text_hash_ambiguous_error(&ctx.func.name, &import_hits));
    }
    Ok(import_hits.first().cloned())
}

pub(crate) fn strip_erased_receiver_qualifier(lookup_name: &str) -> &str {
    match lookup_name.split_once('.') {
        Some(("void", method)) if !method.contains('.') => method,
        _ => lookup_name,
    }
}

/// Match the complete owner component, never a substring such as Read in
/// ShbReader. Exact import aliases are resolved before this suffix fallback.
fn qualified_method_owner_matches(owner: &str, candidate: &str, method: &str) -> bool {
    let normalized = candidate.replace("_dot_", ".");
    let Some((candidate_owner, candidate_method)) = normalized.rsplit_once('.') else {
        return false;
    };
    // A flatten-owner identity (`__spl_flat_<owner>__Type`) is a DIFFERENT
    // type from the bare `Type` of a flattened unit, never a module qualifier.
    let flatten_identity = |name: &str| name.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX);
    candidate_method == method
        && (candidate_owner == owner
            || (candidate_owner.ends_with(&format!("__{owner}"))
                && flatten_identity(candidate_owner) == flatten_identity(owner)))
}

// `pub(crate)` so `mir/lower/lowering_expr_method.rs` can reuse the exact
// same builtin-collision name set for its own defense-in-depth guard (bug
// simpleos_native_build_bare_len_dynamic_dispatch_symbol_collision) instead
// of maintaining a second, potentially-drifting list.
/// A bare (erased-receiver) method call naming a builtin that exists ONLY on
/// `text`: `x.byte_len()` / `x.char_count()`.
///
/// Name-based resolution below is receiver-type-blind and unit-wide: a bare
/// `byte_len` binds to the one `<module>__byte_len` declared anywhere in the
/// unit, or to the bare project import-map entry, whether or not the calling
/// module imported it. A free `fn byte_len(data: [u8])` in an unrelated module
/// therefore captured `fn f(x): x.byte_len()` for a text `x`
/// (seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28;
/// the LLVM lane's half of this is `is_text_builtin_method_call` in
/// pipeline/native_project/mangle.rs).
pub(crate) fn is_bare_text_only_builtin_method(method: &str, arg_count: usize) -> bool {
    arg_count == 0 && matches!(method, "byte_len" | "char_count")
}

/// True when the calling module's use map carries `method` itself, or a type
/// that owns a method of that name (`ByteBuf.byte_len`).
pub(crate) fn use_map_brings_method_into_scope(
    use_map: &std::collections::HashMap<String, String>,
    method: &str,
) -> bool {
    use_map
        .keys()
        .any(|raw| raw == method || raw.strip_suffix(method).is_some_and(|owner| owner.ends_with('.')))
}

/// True when the calling module defines `method` (a free function or a type's
/// method) or its use map brings it into scope. A function that merely exists
/// elsewhere in the unit is not in scope for an erased receiver.
fn bare_method_is_in_scope<M: Module>(ctx: &InstrContext<'_, M>, method: &str) -> bool {
    if use_map_brings_method_into_scope(ctx.use_map, method) {
        return true;
    }
    let defined_here =
        |id: FuncId| crate::codegen::xlate_view::func_decl_linkage_params(&*ctx.module, id).0 != Linkage::Import;
    ctx.func_ids.get(method).is_some_and(|id| defined_here(*id))
        || resolve_unique_module_qualified_func(ctx, method).is_some_and(defined_here)
        || ctx.func_ids.iter_method_suffix(method).any(|(_, id)| defined_here(*id))
}

pub(crate) fn is_bare_builtin_collection_method(method: &str, arg_count: usize) -> bool {
    matches!(
        (method, arg_count),
        ("get", 1)
            | ("has" | "contains" | "contains_key" | "has_key", 1)
            | ("remove", 1)
            | ("find", 1)
            // Text prefix/suffix tests. Same hazard as the collection idioms
            // above, and the one that page-faulted the SimpleOS WM guest
            // (2026-07-27): a bare `text.starts_with(prefix)` carries NO
            // receiver type at this point — `SIMPLE_DUMP_MIR` shows the MIR
            // for a text receiver and a ByteSpan receiver are byte-identical
            // (`MethodCallStatic { func_name: "starts_with" }`) — so the
            // cross-module `use_map`/`import_map` suffix scan in
            // `compile_method_call_static` binds it to the FIRST linked
            // `*.starts_with` it finds. Whenever `common.bytes.span` is
            // anywhere in the entry closure that is
            // `ByteSpan.starts_with`, which reads the text receiver as a
            // ByteSpan struct and dereferences garbage.
            // `rt_string_starts_with` / `rt_string_ends_with` tag-dispatch
            // safely on any value, so route bare calls there first.
            //
            // Scope note: this only fires for an ERASED receiver. A genuine
            // `span.starts_with(other_span)` on a typed ByteSpan (or
            // `path.starts_with(p)` on `fs_driver::Path`, the only other
            // in-tree instance method with this name/arity) lowers to the
            // qualified name "ByteSpan.starts_with", and the caller gates
            // this whole check on `!lookup_name.contains('.')`, so those
            // still resolve to their real method. `Matcher.starts_with` is
            // a `static fn` and is likewise always qualified.
            | ("starts_with" | "ends_with", 1)
            // Text/array slicing. Identical hazard to `starts_with` above and
            // found by the same reloc census (2026-07-28): a bare
            // `text.slice(a, b)` on an erased receiver was binding to
            // `ByteSpan.slice` whenever `common.bytes.span` was anywhere in
            // the entry closure, reading a text as a ByteSpan struct.
            // `rt_slice` tag-dispatches safely on any value and is already the
            // target reached for clean receivers, so route bare calls there
            // first.
            //
            // Arities are the ones `try_compile_builtin_method_call` actually
            // implements below: `start` is required, `end` and `step` are
            // optional (1..=3). Census of owned `.spl` sources: 178 one-arg,
            // 1922 two-arg, 1 three-arg call sites. Zero-arg is deliberately
            // excluded — a bare `.slice()` with no start is not a builtin
            // idiom and should keep falling through to normal resolution.
            | ("slice", 1 | 2 | 3)
            // `is_empty` is handled below (compiled as `rt_len(receiver) == 0`)
            // but was missing from this gate, so a bare (erased-receiver)
            // `.is_empty()` fell all the way through to suffix-based symbol
            // resolution instead of the safe tag-dispatching path.
            | ("len" | "length" | "keys" | "values" | "is_empty", 0)
            // `items` returns an array of (key, value) tuples for a Dict,
            // same shape as `keys`/`values` above and same runtime call
            // (`rt_dict_entries`, see the dispatch arm below). Missing here
            // meant a bare (erased-receiver) `d.items()` — e.g. inside an
            // untyped fn parameter — fell through to suffix-based symbol
            // resolution and raised "Function 'items' not found", even
            // though a STATICALLY-typed `Dict<K,V>` receiver already
            // resolved correctly via MIR lowering
            // (mir/lower/lowering_expr_method.rs). See doc/08_tracking/bug/
            // dict_items_for_loop_destructure_and_jit_missing_2026-09-12.md.
            //
            // Deliberately `"items"` ONLY, not `"entries"`, even though both
            // alias the same runtime call and `entries()` has the identical
            // erased-receiver gap: a census
            // (`grep -rnE '^\s*(pub\s+)?fn entries\s*\(\s*(self\s*)?\)' src
            // test`) found NINE user-defined `entries()` methods on other
            // types (Map, HashMap, BTree-style collections, PersistentMap/
            // PersistentSortedMap/PersistentTrie, ConcurrentCollections,
            // FileStateCache, PersistentDict) — the exact THEFT hazard this
            // whole gate exists to avoid (see `push`/`get`/`starts_with`
            // above): an erased receiver that is actually one of those types
            // at runtime would get silently routed to `rt_dict_entries`
            // (which no-ops to nil on a non-Dict tag) instead of that type's
            // real `entries()`. `items()` has ZERO competing definitions
            // anywhere in `src`/`test` (same census, no hits), so it carries
            // no such risk. `entries()` on an erased receiver keeps its
            // pre-existing "Function 'entries' not found" behavior — a
            // known, unchanged gap, not a regression.
            | ("items", 0)
            // Array mutators. Same hazard class as the collection idioms
            // above (doc/08_tracking/bug/codegen_bare_method_receiver_type_blind_candidate_selection_2026-07-28.md):
            // `push` is enumerated there as a confirmed erased-receiver THEFT
            // victim (`RingWindow.push` stole a bare `.push()` bind in the
            // `gui_entry_desktop` census) but was never added to this
            // allowlist. `pop` was not in that census, but a segfault traced
            // to `CoreLexer.scan_token`'s `self.indent_stack.pop()`
            // (doc/08_tracking/bug/self_hosted_array_pop_segfault_lex_command_2026-07-29.md)
            // is consistent with the same class, and `rt_array_pop` already
            // tag-dispatches safely on any value (see the `"pop" =>
            // "rt_array_pop"` arm below), so routing bare `.pop()` there
            // first is the same defensive move already made for `len` et al.
            // `clear` is deliberately excluded: the erased-receiver-bind
            // census in the bug doc classified `clear` binds as legitimate
            // erased-field dispatch (e.g. `self.backend.clear()`), not theft
            // — adding it here would break those.
            | ("pop", 0)
            | ("push" | "append", 1)
            // Text/array search. Enumerated as a confirmed erased-receiver
            // THEFT in the census (8 binds, all stolen by
            // `dbfs_engine.txn.TxnStepSequence.index_of`) but never added
            // here. Reproduced minimally 2026-08-01 under the seed JIT:
            //
            //   struct Foo:  (impl Foo: fn index_of(self, needle: text) -> i64: return 999)
            //   val e = "hello world".lower()   # result type is erased to ANY
            //   e.index_of("world")             # -> 999, not 6
            //
            // `SIMPLE_DEBUG_ERASED_RECEIVER_BIND=1` on that fixture reports
            // `receiver_ty=Some(TypeId(14))` (= `TypeId::ANY`) bound by
            // name-suffix alone to `Foo.index_of`.
            //
            // `rt_index_of` tag-dispatches: it tries `rt_array_index_of`
            // (whose `as_typed_ptr!` fails closed with -1 on a non-array) and
            // then `rt_string_find`, so it is safe on any receiver value.
            //
            // Scope note: arity 1 only. A user `index_of(a, b)` (or a 0-arg
            // one) still falls through to normal name resolution, and a typed
            // receiver emits a qualified `Type.index_of` which the caller's
            // `!lookup_name.contains('.')` gate excludes.
            | ("index_of", 1)
            | ("last_index_of", 1)
            // Text case conversion. Same THEFT class
            // (doc/08_tracking/bug/seed_bare_method_suffix_binds_text_lower_to_user_method_2026-09-28.md):
            // a bare `v.lower()` on an untyped text receiver was bound by the
            // single-candidate name-suffix scan to the only user `*.lower`
            // linked in — `Avx512InstructionLowerer.lower(inst)`, an ARITY-1
            // method — and aborted the macOS arm64 Stage 2 hello-world with
            // "non-SIMD instruction reached AVX-512 instruction owner".
            // `rt_string_to_lower` / `rt_string_to_upper` return a non-string
            // receiver unchanged (`rt_string_len` fails closed with -1), so the
            // route is safe on any value. Census of owned `.spl`: the only
            // zero-arg `lower()`/`upper()` definitions are the seed std text
            // extension itself (`lib/std/src/core/string_ops.spl`). Arity 0
            // only, so a user `lower(x)` still resolves normally; a typed
            // receiver arrives qualified and never takes this gate.
            | ("lower" | "upper", 0)
            // Array/list element join (`parts.join(sep)` -> `rt_string_join`).
            // Same erased-receiver theft class: `found.sort().join(",")` in
            // `compiler.frontend.core.unit_scope` had its receiver erased to
            // `ANY` by `rt_sort` and bound by single-candidate name-suffix scan
            // to `CacheSingleFlightV1.join(self, key, request_id)` in Stage 2
            // on aarch64-apple-darwin, corrupting unit-scope strings and
            // crashing Stage 2 workers with SIGSEGV (2026-11-17). Matches the
            // LLVM backend guard in `pipeline/native_project/mangle.rs` (`"join"
            // | "Array.join"`). Arity 1 only so 0-arg `Thread.join()` and
            // multi-arg `CacheSingleFlightV1.join`/`DataFrame.join` still
            // resolve normally; typed `Path.join` arrives qualified as
            // `"Path.join"` and is excluded by `!lookup_name.contains('.')`.
            | ("join", 1)
    )
}

pub(crate) fn compile_closure_create<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    func_name: &str,
    closure_size: usize,
    capture_offsets: &[u32],
    captures: &[VReg],
) {
    let _ = closure_size;

    // Runtime-facing closure convention (2026-08-21). The closure VALUE is a
    // real `HeapObjectType::Closure`, so anything holding it — a runtime
    // collection helper (`rt_array_map` and friends `transmute` `func_ptr` to
    // `fn(RuntimeValue, RuntimeValue) -> RuntimeValue`), another JIT function,
    // a struct field it was stored into, a caller it was returned to — can call
    // it. `func_ptr` is the lambda's BOXED ENTRY (codegen/closure_boxed_entry.rs),
    // which unboxes to the body's real parameter types and boxes the result, so
    // the one door serves every caller. The previous bare `rt_alloc` block with
    // a raw code address at offset 0 was not a Closure at all:
    // `rt_closure_func_ptr` rejected it and every `arr.map(lambda)` silently
    // answered an EMPTY array, which is why such shapes were refused outright.
    let boxed_name = crate::codegen::boxed_entry_name(func_name);
    let boxed_id = ctx.func_ids.get(boxed_name.as_str()).copied();
    // Todo 1124: the lambda's boundary facts describe its BOXED entry, so only
    // a closure over `L$boxed` carries them (every other entry: 0, no facts).
    let facts_word = boxed_id
        .and_then(|_| ctx.func.lambda_boundary_facts.get(func_name))
        .map_or(0, crate::mir::LambdaBoundaryFacts::encode);
    let entry_addr: Option<cranelift_codegen::ir::Value> = boxed_id
        .or_else(|| ctx.func_ids.get(func_name).copied())
        .map(|func_id| {
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            builder.ins().func_addr(types::I64, func_ref)
        });

    let fn_addr = if let Some(addr) = entry_addr {
        addr
    } else {
        // Cross-module closure: resolve via use_map → import_map
        let mut resolved_name = ctx
            .use_map
            .get(func_name)
            .or_else(|| ctx.import_map.get(func_name))
            .map(|s| s.as_str());

        // Try: TypeName__method → typename_method (factory/constructor convention)
        let mut dunder_storage;
        if resolved_name.is_none() {
            if let Some((type_part, method_part)) = func_name.split_once("__") {
                if type_part.chars().next().is_some_and(|c| c.is_uppercase()) {
                    dunder_storage = format!("{}_{}", type_part.to_lowercase(), method_part);
                    resolved_name = ctx
                        .use_map
                        .get(&dunder_storage)
                        .or_else(|| ctx.import_map.get(&dunder_storage))
                        .map(|s| s.as_str());
                }
            }
        }

        if let Some(resolved) = resolved_name {
            let resolved = if resolved.contains('.') {
                std::borrow::Cow::Owned(resolved.replace('.', "_dot_"))
            } else {
                std::borrow::Cow::Borrowed(resolved)
            };
            // Declare as import with a generic i64 → i64 signature (closure body)
            let call_conv = ctx.module.isa().default_call_conv();
            let mut sig = Signature::new(call_conv);
            sig.params.push(AbiParam::new(types::I64)); // closure pointer
            sig.returns.push(AbiParam::new(types::I64));
            // Use cached func_id if available, otherwise declare and cache
            let fid_result = if let Some(&existing) = ctx.func_ids.get(resolved.as_ref()) {
                Ok(existing)
            } else {
                let result = ctx.module.declare_function(&resolved, Linkage::Import, &sig);
                if let Ok(id) = &result {
                    ctx.func_ids.insert(resolved.to_string(), *id);
                }
                result
            };
            match fid_result {
                Ok(fid) => {
                    let func_ref = ctx.module.declare_func_in_func(fid, builder.func);
                    builder.ins().func_addr(types::I64, func_ref)
                }
                Err(_) => builder.ins().iconst(types::I64, 0),
            }
        } else {
            eprintln!(
                "[WARN] ClosureCreate: function '{}' not found in func_ids ({} entries), storing NULL",
                func_name,
                ctx.func_ids.len()
            );
            builder.ins().iconst(types::I64, 0)
        }
    };

    let _ = capture_offsets;
    let count_val = builder.ins().iconst(types::I32, captures.len() as i64);
    let text_word = boxed_id.and_then(|_| ctx.func.lambda_boundary_facts.get(func_name))
        .map_or(0, |facts| facts.borrowed_text_word);
    let closure_val = if text_word != 0 {
        let word = builder.ins().iconst(types::I64, i64::from(text_word));
        crate::codegen::closure_abi::ClosureOp::CreateTextBorrow.emit(ctx, builder, &[fn_addr, count_val, word])
    } else {
        crate::codegen::closure_abi::ClosureOp::Create.emit(ctx, builder, &[fn_addr, count_val])
    };
    if facts_word != 0 {
        let word = builder.ins().iconst(types::I64, facts_word);
        call_runtime_2(ctx, builder, "rt_closure_set_boundary_facts", closure_val, word);
    }
    // Todo 1124: a closure the block end may release records, now, whether
    // any scope or session owns it (`rt_closure_unscoped`).
    if ctx.closure_release_plan.dead_closures.contains(&dest) {
        let unscoped = call_runtime_1(ctx, builder, "rt_closure_unscoped", closure_val);
        ctx.closure_create_unscoped.insert(dest, unscoped);
    }

    // Captures are seated through `rt_closure_set_capture`, which stores the
    // word VERBATIM. That is deliberate: the transport is bit-preserving, so a
    // capture keeps whatever representation the parent function had for it
    // (raw scalar or tagged handle) and the outlined body reads the identical
    // bits back with `rt_closure_get_capture`. Nothing in the runtime ever
    // interprets a capture, so no boxing is owed at this boundary.
    for (i, cap) in captures.iter().enumerate() {
        let cap_val = get_vreg_or_default(ctx, builder, cap);
        let idx_val = builder.ins().iconst(types::I32, i as i64);
        crate::codegen::closure_abi::ClosureOp::SetCapture.emit(ctx, builder, &[closure_val, idx_val, cap_val]);
    }

    ctx.vreg_values.insert(dest, closure_val);
}

pub(crate) fn compile_indirect_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    callee: VReg,
    param_types: &[TypeId],
    return_type: TypeId,
    args: &[VReg],
) {
    // A closure VALUE reaching an indirect call has unknown provenance: it may
    // have been built here, loaded from a struct field, handed in as an
    // argument, or produced by another module. So the call goes through the
    // one uniform door — `rt_closure_func_ptr` (which validates the heap-object
    // type and untags the handle, answering NULL for a non-closure instead of
    // dereferencing garbage) to the BOXED ENTRY, whose signature is
    // all-`RuntimeValue`. Arguments are boxed and the result unboxed here,
    // mirroring codegen/closure_boxed_entry.rs on the other side.
    let closure_ptr = get_vreg_or_default(ctx, builder, &callee);
    let fn_ptr = call_runtime_1(ctx, builder, "rt_closure_func_ptr", closure_ptr);

    // A NULL func pointer means the callee value is not a function or closure
    // at all. Calling through it jumps to address zero and SIGSEGVs the
    // process (exit 139): a non-callable scalar/text value can reach an
    // indirect call even though the interpreter rejects the same program with
    // a diagnostic — e.g. `pass(4)` parses as `()(4)` and `val n = 5; n(4)`
    // keeps an i64 callee all the way down. Branch to a runtime refusal that
    // prints the shared "value is not callable" diagnostic and exits
    // EX_SOFTWARE, mirroring rt_function_not_found, instead of jumping.
    // Bug: seed_jit_call_to_function_named_pass_segfaults_2026-11-28.
    let call_block = builder.create_block();
    let refuse_block = builder.create_block();
    let merge_block = builder.create_block();
    let fn_ptr_is_null =
        builder
            .ins()
            .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::Equal, fn_ptr, 0);
    builder.ins().brif(fn_ptr_is_null, refuse_block, &[], call_block, &[]);

    // Refuse path: loud runtime diagnostic, never returns.
    builder.switch_to_block(refuse_block);
    builder.seal_block(refuse_block);
    call_runtime_1(ctx, builder, "rt_value_not_callable", closure_ptr);
    crate::codegen::jit_sandbox::emit_raise_before_trap(builder, ctx.func, ctx.module.isa().default_call_conv());
    builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(14));

    // Call path: the existing boxed-entry indirect call.
    builder.switch_to_block(call_block);
    builder.seal_block(call_block);

    // Raw-ABI fast path for a float signature (see `raw_lambda_candidates`):
    // one entry-pointer compare per candidate lambda; a miss falls through to
    // the boxed door below, which every other callee keeps.
    // A call whose argument count is not the signature's (a program the
    // interpreter rejects with "too many arguments") gets no fast path: the
    // boxed call below fails verification, as it always did.
    let candidates = if args.len() == param_types.len() {
        raw_lambda_candidates(ctx, param_types, return_type)
    } else {
        Vec::new()
    };
    let mut direct_blocks = Vec::new();
    for (boxed_id, body_id) in candidates {
        let boxed_ref = ctx.module.declare_func_in_func(boxed_id, builder.func);
        let boxed_addr = builder.ins().func_addr(types::I64, boxed_ref);
        let is_this = builder.ins().icmp(IntCC::Equal, fn_ptr, boxed_addr);
        let direct = builder.create_block();
        let next = builder.create_block();
        builder.ins().brif(is_this, direct, &[], next, &[]);
        builder.switch_to_block(next);
        builder.seal_block(next);
        direct_blocks.push((direct, body_id));
    }

    let mut sig = Signature::new(ctx.module.isa().default_call_conv());
    sig.params.push(AbiParam::new(types::I64));
    for _ in param_types {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));

    let sig_ref = builder.import_signature(sig);

    let mut call_args = vec![closure_ptr];
    // Todo 1124: the f64 boxes this call owns -- made here
    // (`rt_value_float` below) or by a MIR `BoxFloat` read only by this call.
    let mut owned_boxes: Vec<(usize, cranelift_codegen::ir::Value)> = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        let raw = get_vreg_or_default(ctx, builder, arg);
        let ty = param_types.get(i).copied().unwrap_or(TypeId::ANY);
        let vt = builder.func.dfg.value_type(raw);
        let boxes_here =
            matches!(ty, TypeId::F32 | TypeId::F64) || (ty == TypeId::ANY && (vt == types::F32 || vt == types::F64));
        let is_call_box = ctx.closure_release_plan.call_owned_boxes.contains(arg);
        // A call-owned MIR `BoxFloat` is already a `HeapFloat` box; never
        // re-box its tagged pointer as if it were an integer payload.
        let pinned_box = ctx.pinned_float.is_fresh(*arg);
        let boxed = if is_call_box || pinned_box {
            raw
        } else {
            box_for_closure_boundary(ctx, builder, raw, ty)
        };
        if boxes_here || (boxed == raw && is_call_box) {
            owned_boxes.push((i, boxed));
        }
        call_args.push(boxed);
    }
    // What the callee's boundary facts may let this call free: its argument
    // boxes, an f64 result it decodes here, or an `any` result whose only
    // reader is the next `UnboxFloat` (that decode frees it; the merge must
    // have no other predecessor).
    let float_return = matches!(return_type, TypeId::F32 | TypeId::F64);
    let float_result = dest.is_some() && float_return;
    let discarded_float_result = dest.is_none() && float_return;
    let unbox_only_result = dest
        .filter(|d| direct_blocks.is_empty() && ctx.closure_release_plan.unbox_only_results.contains(d))
        .filter(|_| return_type != TypeId::VOID && !float_result);
    let facts = (ctx.closure_release_plan.enabled
        && args.len() <= crate::mir::LambdaBoundaryFacts::MAX_PARAMS
        && (!owned_boxes.is_empty() || float_result || discarded_float_result || unbox_only_result.is_some()))
    .then(|| closure_boundary_facts(ctx, builder, closure_ptr, args.len()));

    // Todo 1124 (e): the raw fast-path `direct` blocks below call the lambda
    // body with UNBOXED scalars, so a call-owned MIR `BoxFloat` argument is
    // NOT consumed by the callee and must be freed by this caller. Take its
    // unscoped token here, before the body runs (a body that ends the caller's
    // transient scope could free the box and let its address be reused).
    let mut direct_owned_tokens: Vec<cranelift_codegen::ir::Value> = Vec::new();
    if !direct_blocks.is_empty() {
        for (i, boxed) in &owned_boxes {
            if ctx.closure_release_plan.call_owned_boxes.contains(&args[*i]) {
                let token = call_runtime_1(ctx, builder, "rt_float_unscoped_token", *boxed);
                direct_owned_tokens.push(token);
            }
        }
    }

    let call = builder.ins().call_indirect(sig_ref, fn_ptr, &call_args);
    let tagged_result = builder.inst_results(call)[0];
    if let [arg] = args {
        if let Some(token) = ctx.pinned_float.token(*arg) {
            let zero = builder.ins().iconst(types::I64, 0);
            // A different actual callback keeps its pre-existing consumed-argument
            // proof. Only a box already covered by that path can use its flag.
            let legacy_consumes = facts.filter(|_| owned_boxes.iter().any(|(i, _)| *i == 0));
            let mut admitted = if let Some((word, valid)) = legacy_consumes {
                let consumed = facts_flag(builder, word, valid, 1);
                builder.ins().select(consumed, token, zero)
            } else {
                zero
            };
            // This SSA value can cross the call merge only when this boxed
            // entry block is its sole predecessor.
            let decoded = dest.filter(|d| direct_blocks.is_empty() && ctx.pinned_float.decoded_result(*d));
            let mut fresh_result = zero;
            for &entry in ctx.func_ids.pinned_float_readers() {
                let entry_ref = ctx.module.declare_func_in_func(entry, builder.func);
                let expected = builder.ins().func_addr(types::I64, entry_ref);
                let hit = builder.ins().icmp(IntCC::Equal, fn_ptr, expected);
                admitted = builder.ins().select(hit, token, admitted);
                if decoded.is_some() {
                    fresh_result = builder.ins().select(hit, tagged_result, fresh_result);
                }
            }
            if let Some(result) = decoded {
                // The sealed entry returned the canonical add's fresh float
                // or an inline fallback. A different callback contributes zero.
                let token = call_runtime_1(ctx, builder, "rt_float_unscoped_token", fresh_result);
                ctx.pinned_float.record_result(result, token);
            }
            call_runtime_2(ctx, builder, "rt_float_release_fresh_unless_returned", admitted, tagged_result);
        }
    }
    // The callee's entry consumed the box: nothing can reach it any more.
    if let Some((word, valid)) = facts {
        for (i, boxed) in owned_boxes {
            if ctx.pinned_float.token(args[i]).is_some() {
                // The token path handled both proofs with one release.
                continue;
            }
            let hit = facts_flag(builder, word, valid, 1 << i);
            emit_release_if(ctx, builder, hit, boxed);
        }
    }
    let fresh_result =
        facts.map(|(word, valid)| (word, valid, crate::mir::LambdaBoundaryFacts::FRESH_RESULT_BIT));
    let result = if dest.is_some() {
        let tagged = tagged_result;
        if return_type == TypeId::VOID {
            tagged
        } else {
            let value = unbox_from_closure_boundary(ctx, builder, tagged, return_type);
            if let Some((word, valid, bit)) = fresh_result {
                let hit = facts_flag(builder, word, valid, bit);
                if float_result {
                    // Decoded to a raw double: the answered box is dead now.
                    emit_release_if(ctx, builder, hit, tagged);
                } else if let Some(d) = unbox_only_result {
                    ctx.closure_result_release.insert(d, hit);
                }
            }
            value
        }
    } else {
        if discarded_float_result {
            if let Some((word, valid, bit)) = fresh_result {
                let hit = facts_flag(builder, word, valid, bit);
                emit_release_if(ctx, builder, hit, tagged_result);
            }
        }
        tagged_result
    };
    let result_ty = builder.func.dfg.value_type(result);
    if dest.is_some() {
        // The merge param takes the call result's ACTUAL type (e.g. f64 for a
        // float-returning callee), not a fixed I64.
        builder.append_block_param(merge_block, result_ty);
        builder.ins().jump(merge_block, &[result]);
    } else {
        builder.ins().jump(merge_block, &[]);
    }

    for (direct, body_id) in direct_blocks {
        builder.switch_to_block(direct);
        builder.seal_block(direct);
        let body_ref = ctx.module.declare_func_in_func(body_id, builder.func);
        let body_sig = builder.func.dfg.ext_funcs[body_ref].signature;
        let wants: Vec<types::Type> = builder.func.dfg.signatures[body_sig]
            .params
            .iter()
            .map(|p| p.value_type)
            .collect();
        // Slot 0 is the closure ctx, exactly as the boxed thunk passes it.
        let mut direct_args = vec![closure_ptr];
        for (i, arg) in args.iter().enumerate() {
            let raw = get_vreg_or_default(ctx, builder, arg);
            let boxed_float = ctx.closure_release_plan.call_owned_boxes.contains(arg);
            direct_args.push(raw_arg_for_lambda_body(ctx, builder, raw, param_types[i], wants[i + 1], boxed_float));
        }
        let call = builder.ins().call(body_ref, &direct_args);
        let direct_result = if dest.is_some() {
            let raw = builder.inst_results(call)[0];
            raw_result_from_lambda_body(builder, raw, return_type, result_ty)
        } else {
            builder.ins().iconst(types::I64, 0)
        };
        for token in &direct_owned_tokens {
            call_runtime_1(ctx, builder, "rt_float_release_fresh", *token);
        }
        if dest.is_some() {
            builder.ins().jump(merge_block, &[direct_result]);
        } else {
            builder.ins().jump(merge_block, &[]);
        }
    }

    builder.switch_to_block(merge_block);
    builder.seal_block(merge_block);
    if let ([value], [TypeId::STRING]) = (args, param_types) {
        if let Some(token) = ctx.pinned_text.token(*value) {
            let mut matched = builder.ins().iconst(types::I8, 0);
            for &entry in ctx.func_ids.pinned_text_readers() {
                let reader_ref = ctx.module.declare_func_in_func(entry, builder.func);
                let expected = builder.ins().func_addr(types::I64, reader_ref);
                let same = builder.ins().icmp(cranelift_codegen::ir::condcodes::IntCC::Equal, fn_ptr, expected);
                matched = builder.ins().bor(matched, same);
            }
            let zero = builder.ins().iconst(types::I64, 0);
            let admitted = builder.ins().select(matched, token, zero);
            let fresh = get_vreg_or_default(ctx, builder, value);
            super::pinned_text::call(ctx, builder, "rt_string_release_fresh", &[fresh, admitted]);
        }
    }
    if let Some(d) = dest {
        ctx.vreg_values.insert(*d, builder.block_params(merge_block)[0]);
    }
}

/// Encode a raw value as a tagged `RuntimeValue` for the closure boundary.
/// Exact mirror of `closure_boxed_entry::unbox_arg`.
fn box_for_closure_boundary<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    ty: TypeId,
) -> cranelift_codegen::ir::Value {
    let vt = builder.func.dfg.value_type(val);
    match ty {
        TypeId::F32 | TypeId::F64 => {
            let f = if vt == types::F32 {
                builder.ins().fpromote(types::F64, val)
            } else if vt.is_int() {
                let wide = if vt.bits() < 64 {
                    builder.ins().sextend(types::I64, val)
                } else {
                    val
                };
                builder.ins().fcvt_from_sint(types::F64, wide)
            } else {
                val
            };
            call_runtime_1(ctx, builder, "rt_value_float", f)
        }
        TypeId::BOOL => super::helpers::box_bool_inline_val(builder, val),
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => {
            let widened = match vt {
                types::I8 | types::I16 | types::I32 => builder.ins().sextend(types::I64, val),
                types::F64 => builder.ins().bitcast(types::I64, MemFlags::new(), val),
                types::F32 => {
                    let p = builder.ins().fpromote(types::F64, val);
                    builder.ins().bitcast(types::I64, MemFlags::new(), p)
                }
                _ => val,
            };
            super::helpers::box_i64_inline_ctx(ctx, builder, widened)
        }
        // An unknown static type is usually already a tagged word, but the
        // Cranelift value type is authoritative when lowering left a concrete
        // float behind. Passing that raw f32/f64 to the boxed-entry i64 ABI is
        // invalid IR (and used to surface only in very large dispatchers).
        TypeId::ANY if vt == types::F32 || vt == types::F64 => {
            let f = if vt == types::F32 {
                builder.ins().fpromote(types::F64, val)
            } else {
                val
            };
            call_runtime_1(ctx, builder, "rt_value_float", f)
        }
        // Heap-shaped or unknown word: the value already IS tagged.
        _ => val,
    }
}

/// Decode a tagged `RuntimeValue` answered by a boxed entry back to `ty`'s raw
/// representation. Exact mirror of `closure_boxed_entry::box_result`.
fn unbox_from_closure_boundary<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    tagged: cranelift_codegen::ir::Value,
    ty: TypeId,
) -> cranelift_codegen::ir::Value {
    match ty {
        TypeId::F32 => {
            let f = call_runtime_1(ctx, builder, "rt_value_as_float", tagged);
            builder.ins().fdemote(types::F32, f)
        }
        TypeId::F64 => call_runtime_1(ctx, builder, "rt_value_as_float", tagged),
        TypeId::BOOL => {
            let raw = super::helpers::unbox_i64_inline_ctx(ctx, builder, tagged);
            builder.ins().icmp_imm(IntCC::NotEqual, raw, 0)
        }
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32 => {
            let raw = super::helpers::unbox_i64_inline_ctx(ctx, builder, tagged);
            builder.ins().ireduce(type_id_to_cranelift(ty), raw)
        }
        TypeId::I64 | TypeId::U64 => super::helpers::unbox_i64_inline_ctx(ctx, builder, tagged),
        _ => tagged,
    }
}

/// Dispatch only this capsule's sealed erased addition. The managed wrapper
/// keeps its previous-result token private while the ordinary C fold owns items.
fn try_pinned_fold<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    receiver: cranelift_codegen::ir::Value,
    args: &[VReg],
) -> Option<cranelift_codegen::ir::Value> {
    use crate::codegen::closure_abi::ClosureOp;
    let [initial, callback] = args else { return None };
    if ctx.func_ids.fold_wrappers().is_empty() { return None; }
    let init = get_vreg_or_default(ctx, builder, initial);
    let real = get_vreg_or_default(ctx, builder, callback);
    if builder.func.dfg.value_type(init) != types::I64 || builder.func.dfg.value_type(real) != types::I64 {
        return None;
    }
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let two = builder.ins().iconst(types::I64, 2);
    let actual = call_runtime_1(ctx, builder, "rt_closure_func_ptr", real);
    let mut wrapper_address = zero;
    for &(entry, wrapper) in ctx.func_ids.fold_wrappers() {
        let entry = ctx.module.declare_func_in_func(entry, builder.func);
        let wrapper = ctx.module.declare_func_in_func(wrapper, builder.func);
        let expected = builder.ins().func_addr(types::I64, entry);
        let address = builder.ins().func_addr(types::I64, wrapper);
        let hit = builder.ins().icmp(IntCC::Equal, actual, expected);
        wrapper_address = builder.ins().select(hit, address, wrapper_address);
    }

    let check = builder.create_block();
    let allocate = builder.create_block();
    let failed = builder.create_block();
    let reduce = builder.create_block();
    let fallback = builder.create_block();
    let done = builder.create_block();
    builder.append_block_param(done, types::I64);
    let hit = builder.ins().icmp_imm(IntCC::NotEqual, wrapper_address, 0);
    builder.ins().brif(hit, check, &[], fallback, &[]);
    builder.switch_to_block(check);
    builder.seal_block(check);
    let can_wrap = call_runtime_2(ctx, builder, crate::linker::NativeCapsule::FOLD_QUERY, receiver, init);
    builder.ins().brif(can_wrap, allocate, &[], fallback, &[]);

    builder.switch_to_block(allocate);
    builder.seal_block(allocate);
    let wrapper = ClosureOp::Create.emit(ctx, builder, &[wrapper_address, two]);
    let stored_real = ClosureOp::SetCapture.emit(ctx, builder, &[wrapper, zero, real]);
    let stored_state = ClosureOp::SetCapture.emit(ctx, builder, &[wrapper, one, zero]);
    let mut facts = crate::mir::LambdaBoundaryFacts::default();
    facts.consumed_params = vec![false, true];
    let word = builder.ins().iconst(types::I64, facts.encode());
    let stored_facts = call_runtime_2(ctx, builder, "rt_closure_set_boundary_facts", wrapper, word);
    let stored_facts = builder.ins().icmp_imm(IntCC::NotEqual, stored_facts, 0);
    let stored = builder.ins().band(stored_real, stored_state);
    let ready = builder.ins().band(stored, stored_facts);
    builder.ins().brif(ready, reduce, &[], failed, &[]);

    builder.switch_to_block(failed);
    builder.seal_block(failed);
    call_runtime_1(ctx, builder, "rt_closure_release_fresh", wrapper);
    builder.ins().jump(fallback, &[]);

    builder.switch_to_block(reduce);
    builder.seal_block(reduce);
    let result = call_runtime_3(ctx, builder, "rt_array_reduce", receiver, init, wrapper);
    // Captures are raw words. Dropping this private closure does not release
    // the final accumulator, which has now transferred to the caller.
    call_runtime_1(ctx, builder, "rt_closure_release_fresh", wrapper);
    builder.ins().jump(done, &[result]);

    builder.switch_to_block(fallback);
    builder.seal_block(fallback);
    let result = try_typed_float_fold(ctx, builder, receiver, args)
        .unwrap_or_else(|| call_runtime_3(ctx, builder, "rt_array_reduce", receiver, init, real));
    builder.ins().jump(done, &[result]);
    builder.switch_to_block(done);
    builder.seal_block(done);
    Some(builder.block_params(done)[0])
}

/// A local two-float fold can keep its accumulator in a register. The live
/// closure entry must identify the exact boxed thunk of each candidate body.
fn try_typed_float_fold<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    receiver: cranelift_codegen::ir::Value,
    args: &[VReg],
) -> Option<cranelift_codegen::ir::Value> {
    use crate::codegen::closure_boxed_entry::coerce;
    use cranelift_codegen::ir::ArgumentPurpose;

    let [init, closure] = args else { return None };
    if crate::codegen::jit_sandbox::sandbox_state_addr(ctx.func).is_some()
        || !["rt_array_reduce", "rt_array_len", "rt_typed_f64_at", "rt_closure_func_ptr", "rt_value_float", "rt_value_as_float"]
            .iter().all(|name| ctx.runtime_funcs.contains_key(*name))
    {
        return None;
    }
    let abi = ctx.module.isa().default_call_conv();
    let candidates: Vec<_> = raw_lambda_candidates(ctx, &[TypeId::F64, TypeId::F64], TypeId::F64)
        .into_iter()
        .filter_map(|(boxed, body)| {
            let declarations = ctx.module.declarations();
            let body_decl = declarations.get_function_decl(body);
            if !matches!(body_decl.linkage, Linkage::Local | Linkage::Hidden | Linkage::Export)
                || declarations.get_function_decl(boxed).linkage != Linkage::Local
            {
                return None;
            }
            let sig = &body_decl.signature;
            let [context, acc, item] = sig.params.as_slice() else { return None };
            let [result] = sig.returns.as_slice() else { return None };
            let carrier = |p: &AbiParam| p.purpose == ArgumentPurpose::Normal && matches!(p.value_type, types::I64 | types::F64);
            (sig.call_conv == abi && context.purpose == ArgumentPurpose::Normal && context.value_type == types::I64
                && carrier(acc) && carrier(item) && carrier(result))
                .then_some((boxed, body, acc.value_type, item.value_type))
        })
        .collect();
    if candidates.is_empty() {
        return None;
    }

    let init = get_vreg_or_default(ctx, builder, init);
    let closure = get_vreg_or_default(ctx, builder, closure);
    let entry = call_runtime_1(ctx, builder, "rt_closure_func_ptr", closure);
    let done = builder.create_block();
    builder.append_block_param(done, types::I64);
    for (boxed, body, acc_type, item_type) in candidates {
        let hit = builder.create_block();
        let miss = builder.create_block();
        let boxed_ref = ctx.module.declare_func_in_func(boxed, builder.func);
        let expected = builder.ins().func_addr(types::I64, boxed_ref);
        let matches = builder.ins().icmp(IntCC::Equal, entry, expected);
        builder.ins().brif(matches, hit, &[], miss, &[]);

        builder.switch_to_block(hit);
        builder.seal_block(hit);
        let start = builder.create_block();
        let len = call_runtime_1(ctx, builder, "rt_array_len", receiver);
        let nonempty = builder.ins().icmp_imm(IntCC::SignedGreaterThan, len, 0);
        builder.ins().brif(nonempty, start, &[], done, &[init]);

        builder.switch_to_block(start);
        builder.seal_block(start);
        let init_float = call_runtime_1(ctx, builder, "rt_value_as_float", init);
        let init_float = coerce(builder, init_float, types::F64);
        let zero = builder.ins().iconst(types::I64, 0);
        let step = builder.create_block();
        let index = builder.append_block_param(step, types::I64);
        let acc = builder.append_block_param(step, types::F64);
        builder.ins().jump(step, &[zero, init_float]);

        builder.switch_to_block(step);
        let item = call_runtime_2(ctx, builder, "rt_typed_f64_at", receiver, index);
        let raw_item = coerce(builder, item, item_type);
        let raw_acc = coerce(builder, acc, acc_type);
        let body_ref = ctx.module.declare_func_in_func(body, builder.func);
        let call = builder.ins().call(body_ref, &[closure, raw_acc, raw_item]);
        let raw_result = builder.inst_results(call)[0];
        let next_acc = coerce(builder, raw_result, types::F64);
        let next_index = builder.ins().iadd_imm(index, 1);
        // A callback may change the receiver length or enter another fold.
        super::calls::compile_jit_safepoint(ctx, builder);
        let len = call_runtime_1(ctx, builder, "rt_array_len", receiver);
        let more = builder.ins().icmp(IntCC::SignedLessThan, next_index, len);
        let finish = builder.create_block();
        builder.ins().brif(more, step, &[next_index, next_acc], finish, &[]);
        builder.seal_block(step);
        builder.switch_to_block(finish);
        builder.seal_block(finish);
        let result = call_runtime_1(ctx, builder, "rt_value_float", next_acc);
        builder.ins().jump(done, &[result]);
        builder.switch_to_block(miss);
        builder.seal_block(miss);
    }
    let fallback = call_runtime_3(ctx, builder, "rt_array_reduce", receiver, init, closure);
    builder.ins().jump(done, &[fallback]);
    builder.switch_to_block(done);
    builder.seal_block(done);
    Some(builder.block_params(done)[0])
}

/// Most lambdas a single indirect call site guards against before the boxed door.
const MAX_RAW_LAMBDA_CANDIDATES: usize = 4;

/// Lambdas an indirect call may enter through their raw body instead of the
/// boxed door: `(L$boxed, L)` for each lambda this function creates whose
/// MIR signature is EXACTLY the call's, when that signature crosses a float.
///
/// The boxed door heap-boxes every f32/f64 argument and result
/// (`rt_value_float`), one `HeapFloat` per crossing, none freed during
/// the run (+2 live per call measured), so a `fn(f64) -> f64` local called 1e7 times
/// took ~6 s and ~640 MB. The call site compares the closure's entry with
/// each candidate's `L$boxed` address, so a closure of any other provenance
/// (a lambda whose body was compiled with open `any` parameters, a named fn
/// value, another module's closure) still takes the boxed door. Boxing and
/// unboxing a raw scalar is the identity, so the direct call computes the same
/// value. Bool and void results are left to the boxed door (a bool body is
/// declared `i64`; the thunk owns that re-tagging).
fn raw_lambda_candidates<M: Module>(
    ctx: &InstrContext<'_, M>,
    param_types: &[TypeId],
    return_type: TypeId,
) -> Vec<(FuncId, FuncId)> {
    let mut out = Vec::new();
    for create in ctx.float_closure_creates {
        if create.return_type != return_type || create.params.as_slice() != param_types {
            continue;
        }
        let boxed_name = crate::codegen::boxed_entry_name(&create.func_name);
        let (Some(&boxed_id), Some(&body_id)) = (
            ctx.func_ids.get(boxed_name.as_str()),
            ctx.func_ids.get(create.func_name.as_str()),
        ) else {
            continue;
        };
        // The body is `fn(ctx, p1..pn) -> r` (what the boxed thunk calls).
        let body_sig = &ctx.module.declarations().get_function_decl(body_id).signature;
        if body_sig.params.len() != param_types.len() + 1 || body_sig.returns.len() != 1 {
            continue;
        }
        out.push((boxed_id, body_id));
        if out.len() == MAX_RAW_LAMBDA_CANDIDATES {
            break;
        }
    }
    out
}

/// A `ClosureCreate` whose lambda signature crosses a float (see
/// `raw_lambda_candidates`).
pub(crate) struct FloatClosureCreate {
    func_name: String,
    params: Vec<TypeId>,
    return_type: TypeId,
}

/// The distinct lambdas `func` creates whose parameters and result are all
/// `f64`/`i64` with at least one `f64` -- the only signatures the raw fast
/// path takes. For these two types the outlined body's own parameter and
/// result types are exactly the `ClosureCreate`'s (`expand_with_outlined`,
/// `lambda_outlined_return_type`), so the call site and the boxed thunk agree
/// on the encoding. (An f32 boundary is refused by the JIT closure ABI;
/// narrow integers do not box.) Usually empty, so a function without such
/// lambdas pays nothing per indirect call.
pub(crate) fn float_closure_creates(func: &crate::mir::MirFunction) -> Vec<FloatClosureCreate> {
    let admitted = |t: TypeId| matches!(t, TypeId::F64 | TypeId::I64);
    let mut out: Vec<FloatClosureCreate> = Vec::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            let crate::mir::MirInst::ClosureCreate {
                func_name,
                lambda_params,
                return_type,
                ..
            } = inst
            else {
                continue;
            };
            let params: Vec<TypeId> = lambda_params.iter().map(|p| p.ty).collect();
            if !admitted(*return_type)
                || !params.iter().copied().all(admitted)
                || !(*return_type == TypeId::F64 || params.contains(&TypeId::F64))
                || out.iter().any(|c| &c.func_name == func_name)
            {
                continue;
            }
            out.push(FloatClosureCreate {
                func_name: func_name.clone(),
                params,
                return_type: *return_type,
            });
        }
    }
    out
}

/// A raw `f64`/`i64` argument as the lambda body receives it from its boxed
/// thunk (`box_for_closure_boundary` then `closure_boxed_entry::unbox_arg`,
/// minus the box), in the Cranelift type the body declares (`want`).
fn raw_arg_for_lambda_body<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    ty: TypeId,
    want: types::Type,
    boxed_float: bool,
) -> cranelift_codegen::ir::Value {
    if boxed_float && ty == TypeId::F64 {
        let f = call_runtime_1(ctx, builder, "rt_value_as_float", val);
        return crate::codegen::closure_boxed_entry::coerce(builder, f, want);
    }
    let vt = builder.func.dfg.value_type(val);
    let raw = match (ty, vt) {
        (TypeId::F64, t) if t.is_int() => {
            let wide = if t.bits() < 64 {
                builder.ins().sextend(types::I64, val)
            } else {
                val
            };
            builder.ins().fcvt_from_sint(types::F64, wide)
        }
        (TypeId::I64, types::F64) => builder.ins().bitcast(types::I64, MemFlags::new(), val),
        _ => val,
    };
    crate::codegen::closure_boxed_entry::coerce(builder, raw, want)
}

/// The body's raw `f64`/`i64` result as the caller would decode it from the
/// boxed thunk (`closure_boxed_entry::box_result` then
/// `unbox_from_closure_boundary`, minus the box), in the boxed path's result
/// type `result_ty` (the merge param).
fn raw_result_from_lambda_body(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    ty: TypeId,
    result_ty: types::Type,
) -> cranelift_codegen::ir::Value {
    let vt = builder.func.dfg.value_type(val);
    let value = match (ty, vt) {
        (TypeId::F64, types::I64) => builder.ins().bitcast(types::F64, MemFlags::new(), val),
        (TypeId::I64, types::F64) => builder.ins().bitcast(types::I64, MemFlags::new(), val),
        _ => val,
    };
    crate::codegen::closure_boxed_entry::coerce(builder, value, result_ty)
}

#[allow(clippy::too_many_arguments)] // reason: struct init requires all field context
pub(crate) fn compile_struct_init<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    struct_size: usize,
    field_offsets: &[u32],
    field_types: &[TypeId],
    field_values: &[VReg],
    vtable_data_id: Option<cranelift_module::DataId>,
    struct_name: Option<&str>,
) {
    let is_val_struct = struct_name
        .is_some_and(|name| crate::codegen::shared::is_value_struct_name(ctx.type_value_kinds, name));
    let emit_typed = !ctx.baremetal
        && ctx.runtime_funcs.contains_key("rt_struct_alloc_typed")
        && (is_val_struct
            || (struct_name.is_some() && (ctx.jit_runtime_errors || ctx.module_tests_struct_types)));
    let ptr = if emit_typed {
        let alloc_size = struct_size.max(8) as u64;
        let packed_size = if is_val_struct {
            crate::codegen::shared::pack_value_struct_alloc_size(
                alloc_size,
                vtable_data_id.is_some(),
                field_types,
                Some(ctx.type_registry),
            )
        } else {
            alloc_size as i64
        };
        let size_val = builder.ins().iconst(types::I64, packed_size);
        let type_id_val = builder
            .ins()
            .iconst(types::I64, crate::codegen::shared::struct_alloc_flags(struct_name, is_val_struct));
        call_runtime_2(ctx, builder, "rt_struct_alloc_typed", size_val, type_id_val)
    } else {
        let size_val = builder.ins().iconst(types::I64, struct_size as i64);
        call_runtime_1(ctx, builder, "rt_alloc", size_val)
    };

    // Write vtable pointer at offset 0 if this struct implements a trait
    if let Some(data_id) = vtable_data_id {
        let vtable_global = ctx.module.declare_data_in_func(data_id, builder.func);
        let vtable_ptr = builder.ins().global_value(types::I64, vtable_global);
        builder.ins().store(MemFlags::new(), vtable_ptr, ptr, 0);
    }

    for (i, (offset, field_type)) in field_offsets.iter().zip(field_types.iter()).enumerate() {
        // Handle case where field_values has fewer elements than field_offsets/types
        let field_val = if i < field_values.len() {
            if let Some(&val) = ctx.vreg_values.get(&field_values[i]) {
                val
            } else {
                // VReg not found - use default value (0 for pointers/integers)
                builder.ins().iconst(types::I64, 0)
            }
        } else {
            // More fields than values - use default 0
            builder.ins().iconst(types::I64, 0)
        };
        let storage_val = widen_struct_field_value(builder, field_val, *field_type);
        builder.ins().store(MemFlags::new(), storage_val, ptr, *offset as i32);
    }

    // Struct values use the same tagged heap-object ABI as arrays/strings once
    // they can flow through generic containers. Field access masks the tag.
    let heap_tag = builder.ins().iconst(types::I64, 1);
    let tagged_ptr = builder.ins().bor(ptr, heap_tag);
    ctx.vreg_values.insert(dest, tagged_ptr);
}

/// Lane F1 / S5 — duplicate an aggregate's storage (see `MirInst::AggregateCopy`).
///
/// The struct ABI here is the one `compile_struct_init` above establishes: a
/// value is `rt_alloc`'d block pointer with the heap tag in bit 0. A plain
/// `Copy` of that register aliases the block; this duplicates it.
///
/// Memory safety is branch-free by construction. A nil aggregate carries a
/// null payload pointer, and loading through it would fault, so the load
/// address is `select(src == 0, fresh, src)` — a nil source degenerates into
/// a self-copy of the fresh (uninitialised) block rather than a segfault.
/// That is deliberately not "correct nil handling"; it is the guarantee that
/// introducing this instruction cannot turn a wrong answer into a crash.
pub(crate) fn compile_aggregate_copy<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    src: VReg,
    byte_size: u32,
    type_name: Option<&str>,
    owner_has_vtable: Option<bool>,
    deep_fields: &[crate::mir::AggregateFieldCopy],
) {
    let Some(&src_tagged) = ctx.vreg_values.get(&src) else {
        // Undefined source: behave exactly as `Copy` does — define nothing.
        return;
    };
    // Only the I64 tagged-pointer representation is a known aggregate handle.
    // Anything else is not the ABI this instruction is defined over, so alias
    // rather than fabricate a copy of something whose layout is unknown.
    if builder.func.dfg.value_type(src_tagged) != types::I64 {
        ctx.vreg_values.insert(dest, src_tagged);
        return;
    }

    let tagged = emit_aggregate_block_copy(
        ctx, builder, src_tagged, byte_size, type_name, owner_has_vtable, deep_fields,
    );
    ctx.vreg_values.insert(dest, tagged);
}

/// Recursive worker for `compile_aggregate_copy`: copy one aggregate block,
/// then deep-copy the field slots the descriptor names. Recursion depth is
/// the STATIC descriptor tree's depth (built with a cycle guard at lowering),
/// so termination is unconditional. Branch-free like the shallow copy: a slot
/// that does not currently hold a live tagged heap handle (nil, or a raw
/// scalar left by an untyped path) keeps its original word via `select`.
fn emit_aggregate_block_copy<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    src_tagged: cranelift_codegen::ir::Value,
    byte_size: u32,
    type_name: Option<&str>,
    owner_has_vtable: Option<bool>,
    deep_fields: &[crate::mir::AggregateFieldCopy],
) -> cranelift_codegen::ir::Value {
    // A struct that implements a trait carries an 8-byte vtable pointer at
    // offset 0: `StructInit` allocates `struct_size + 8` and shifts every
    // field offset +8, and `effective_field_offset` mirrors that shift on
    // every read/write. MIR's `byte_size`/`word_index` are the UNSHIFTED
    // layout, so this copy must apply the identical correction or it copies
    // the vtable word plus all-but-the-last field and leaves the final slot
    // outside the allocation — the caller then reads uninitialised memory as
    // that field. When the field is a class (a pointer), dereferencing it
    // SIGSEGVs; when it is a scalar the value is silently wrong.
    // See doc/08_tracking/bug/sj_segv_struct_param_field_extract_2026-08-27.md
    // Native project lowering resolves the owning module before emission.
    // Its qualified names need not exist in this object's local vtable map.
    // Honor both resolved true and false; only unresolved JIT layouts may
    // infer the header from the local map.
    let has_vtable = owner_has_vtable
        .unwrap_or_else(|| type_name.is_some_and(|n| ctx.vtable_data_ids.contains_key(n)));
    let byte_size = if has_vtable { byte_size + 8 } else { byte_size };
    // `word_index` indexes THIS block's layout, so it shifts by one word when
    // THIS block carries a vtable header (independent of each field's own type).
    let field_word_shift: u32 = if has_vtable { 1 } else { 0 };
    // Round up to whole 8-byte words and never allocate zero.
    let words = byte_size.div_ceil(8).max(1);
    let alloc_bytes = i64::from(words) * 8;

    let size_val = builder.ins().iconst(types::I64, alloc_bytes);
    let new_ptr = if !ctx.baremetal && ctx.runtime_funcs.contains_key("rt_struct_alloc_typed") {
        let type_id_val = if let Some(name) = type_name {
            builder
                .ins()
                .iconst(types::I64, crate::codegen::shared::struct_alloc_flags(Some(name), true))
        } else if ctx.runtime_funcs.contains_key("rt_struct_type_id") {
            let src_nominal = call_runtime_1(ctx, builder, "rt_struct_type_id", src_tagged);
            let hdr = builder
                .ins()
                .iconst(types::I64, crate::codegen::shared::RT_BASIC_STRUCT_HEADER as i64);
            builder.ins().bor(src_nominal, hdr)
        } else {
            builder
                .ins()
                .iconst(types::I64, crate::codegen::shared::RT_BASIC_STRUCT_HEADER as i64)
        };
        call_runtime_2(ctx, builder, "rt_struct_alloc_typed", size_val, type_id_val)
    } else {
        call_runtime_1(ctx, builder, "rt_alloc", size_val)
    };

    let tag_mask = builder.ins().iconst(types::I64, 7);
    let untag_mask = builder.ins().iconst(types::I64, !7i64);
    let src_ptr = builder.ins().band(src_tagged, untag_mask);
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let src_tag = builder.ins().band(src_tagged, tag_mask);
    let src_is_heap = builder.ins().icmp(IntCC::Equal, src_tag, one);
    let src_nonnull = builder.ins().icmp(IntCC::NotEqual, src_ptr, zero);
    let src_is_valid = builder.ins().band(src_is_heap, src_nonnull);
    // ---- producer diagnostic, codegen-time env gate -----------------------
    // The word loop below trusts the heap tag. That is sound for a word whose
    // tag is NOT 1 (`load_ptr` falls back to `new_ptr`, a live allocation of
    // exactly `alloc_bytes`), so the SIGSEGV recorded in
    // doc/08_tracking/bug/cranelift_cmov_memory_operand_unconditional_load_2026-10-23.md
    // can only come from a word that IS tagged 1 and nonzero while its upper
    // bits are not an address (measured: 0xf198715900000000). Narrowing
    // `src_is_valid` to exclude it is NOT a fix and must not be retried: the
    // tail of this function returns `src_tagged` unchanged when invalid, so a
    // narrowed predicate turns a crash into a silent alias (`var b = a;
    // b.x = 1` mutating `a`) — that is why PR #4239 was withdrawn.
    //
    // The word is an `Option` representation: `src/app/compiler_schema/codec_gen.spl`
    // identifies it as an inline `Some` box, `hash("Some") << 32 | 1`, stored
    // into a NON-optional node field (`HirType.span` is declared `span: Span`).
    // `0xf1987159` was the pre-2026-11 HASHED `Some` discriminant; the seed now
    // uses the positional `Some=0` (`hash_variant_discriminant`), so a word
    // carrying it is a stale-convention producer.
    //
    // What makes it UNDETECTABLE here is a numeric collision: `OPTION_ENUM_ID`
    // is 1 (`runtime/src/value/objects.rs:363`) and so is `RT_VALUE_TAG_HEAP`,
    // so an `Option` passes the handle test above regardless of variant -- and
    // so does any enum whose id has low 3 bits 1. The fix belongs at whichever
    // construction site still boxes, or in the representation; not here, where
    // rejecting the word would silently alias (PR #4239, withdrawn P0).
    //
    // This probe stays to name the enclosing type of the NEXT instance without
    // another 50-minute bootstrap: when SIMPLE_AGGREGATE_COPY_DIAG
    // is set at COMPILE time, emit a pre-load probe that prints the enclosing
    // type before the existing fault. Unset — every release build, every
    // bootstrap stage — emits nothing at all, so the default artifact is
    // byte-identical and this cannot regress a lane.
    if std::env::var_os("SIMPLE_AGGREGATE_COPY_DIAG").is_some() {
        let addr_limit = builder.ins().iconst(types::I64, 1i64 << 48);
        let non_address = builder
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, src_ptr, addr_limit);
        let report = builder.ins().band(src_is_valid, non_address);
        let diag_block = builder.create_block();
        let cont_block = builder.create_block();
        builder.ins().brif(report, diag_block, &[], cont_block, &[]);

        builder.switch_to_block(diag_block);
        builder.seal_block(diag_block);
        let msg = format!(
            "aggregate-copy diagnostic: source word is tagged heap (low bits 1, nonzero) \
             but is not a canonical address; enclosing type `{}`, block {} byte(s), {} deep field(s) \
             — the next load will fault",
            type_name.unwrap_or("<unnamed>"),
            byte_size,
            deep_fields.len()
        );
        if let Ok((msg_ptr, msg_len)) = create_string_constant(ctx, builder, &msg) {
            call_runtime_2_void(ctx, builder, "rt_eprintln_str", msg_ptr, msg_len);
        }
        builder.ins().jump(cont_block, &[]);

        builder.switch_to_block(cont_block);
        builder.seal_block(cont_block);
    }
    // ---- end producer diagnostic ------------------------------------------
    let load_ptr = builder.ins().select(src_is_valid, src_ptr, new_ptr);

    for w in 0..words {
        let off = (w * 8) as i32;
        let word = builder.ins().load(types::I64, MemFlags::new(), load_ptr, off);
        let word = builder.ins().select(src_is_valid, word, zero);
        builder.ins().store(MemFlags::new(), word, new_ptr, off);
    }

    for field in deep_fields {
        let word_index = field.word_index + field_word_shift;
        let off = (word_index * 8) as i32;
        if word_index >= words {
            continue; // descriptor out of range — fail closed, keep shallow
        }
        let word = builder.ins().load(types::I64, MemFlags::new(), new_ptr, off);
        let inner = emit_aggregate_block_copy(
            ctx,
            builder,
            word,
            field.byte_size,
            field.type_name.as_deref(),
            field.owner_has_vtable,
            &field.nested,
        );
        // Replace only a live tagged heap handle; nil (0) and non-handle
        // words keep their original value (the inner alloc is then unused).
        let tag_bit = builder.ins().band(word, tag_mask);
        let is_tagged = builder.ins().icmp(IntCC::Equal, tag_bit, one);
        let payload = builder.ins().band(word, untag_mask);
        let nonnull = builder.ins().icmp(IntCC::NotEqual, payload, zero);
        let is_handle = builder.ins().band(is_tagged, nonnull);
        let result = builder.ins().select(is_handle, inner, word);
        builder.ins().store(MemFlags::new(), result, new_ptr, off);
    }

    let heap_tag = builder.ins().iconst(types::I64, 1);
    let tagged_new_ptr = builder.ins().bor(new_ptr, heap_tag);
    // Preserve nil and other non-heap values. The zero-filled allocation above
    // is only the safe load target for an invalid source, not its replacement.
    builder.ins().select(src_is_valid, tagged_new_ptr, src_tagged)
}

fn widen_struct_field_value(
    builder: &mut FunctionBuilder,
    value: cranelift_codegen::ir::Value,
    field_type: TypeId,
) -> cranelift_codegen::ir::Value {
    let actual_ty = builder.func.dfg.value_type(value);
    // Float fields: convert to the field's DECLARED width, because
    // `compile_field_get` loads each slot with `type_id_to_cranelift(field_type)`.
    // Storing an f64 into an `f32` slot and then loading 4 bytes back is a bit
    // TRUNCATION, not a numeric conversion: `2.5f64` is `0x4004000000000000`,
    // whose low 32 bits are zero, so `s.a` read back as `0.0`; `0.1f64` read
    // back as `-1.588e-23`. Demote/promote so store width == load width.
    if actual_ty.is_float() {
        let storage_ty = type_id_to_cranelift(field_type);
        if storage_ty.is_float() && storage_ty != actual_ty {
            return if storage_ty.bits() < actual_ty.bits() {
                builder.ins().fdemote(storage_ty, value)
            } else {
                builder.ins().fpromote(storage_ty, value)
            };
        }
        return value;
    }
    if actual_ty == types::I64 || !actual_ty.is_int() {
        return value;
    }
    let storage_ty = type_id_to_cranelift(field_type);
    let signed = matches!(field_type, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64);
    if storage_ty.is_int() && actual_ty.bits() < types::I64.bits() {
        if signed {
            builder.ins().sextend(types::I64, value)
        } else {
            builder.ins().uextend(types::I64, value)
        }
    } else if storage_ty.is_int() && actual_ty.bits() > types::I64.bits() {
        builder.ins().ireduce(types::I64, value)
    } else {
        value
    }
}

pub(crate) fn compile_method_call_static<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    receiver: VReg,
    func_name: &str,
    args: &[VReg],
) -> InstrResult<()> {
    let lookup_name_storage = if func_name.contains("_dot_") {
        Some(func_name.replace("_dot_", "."))
    } else {
        None
    };
    let lookup_name = lookup_name_storage.as_deref().unwrap_or(func_name);
    if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
        eprintln!(
            "[CODEGEN-METHOD-STATIC] in '{}' func_name='{}' args={}",
            ctx.func.name,
            func_name,
            args.len()
        );
    }
    let ctype_method_imported = ctx.use_map.iter().chain(ctx.import_map.iter()).any(|(raw, mangled)| {
        (raw.contains("ctype") || mangled.contains("ctype"))
            && (raw.ends_with(lookup_name) || mangled.ends_with(lookup_name))
    });
    if ctype_method_imported {
        if super::calls::compile_inline_ctype_call(
            ctx,
            builder,
            dest,
            &format!("ctype.{lookup_name}"),
            lookup_name,
            args,
        )? {
            return Ok(());
        }
    }
    if lookup_name.ends_with(".char_code_at") {
        if let Some(result) = try_compile_builtin_method_call(ctx, builder, receiver, "char_code_at", args)? {
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result);
            }
            return Ok(());
        }
    }
    // ROOT FIX (bug #62, 2026-07-02): receiver-type-aware dispatch for the
    // builtin Dict/Array/String idioms whose static type was ERASED.
    //
    // `Dict<K,V>` (and `Set`) resolve to `TypeId::ANY` in the HIR type
    // resolver (src/hir/lower/type_resolver.rs:426), so a call like
    // `scope.symbols.get(name)` / `scope.symbols.contains(name)` reaches codegen
    // as a BARE (dot-less) `MethodCallStatic` — the receiver carries no type to
    // qualify the name. The name-suffix resolution below (lines ~454+) is
    // receiver-type-BLIND: it binds a bare method to any unique `Type_dot_<m>`
    // symbol linked into the module. That silently miscalls a builtin dict op
    // onto a same-named USER struct method (last-write / shortest-name wins) and
    // segfaults the self-hosted binary — e.g. `scope.symbols.get(name)` bound to
    // `SymbolTable.get(id: SymbolId?)` (bare-name collision on `get`),
    // `manifest.entries.has(path)` → `SuffixRegistry.has` (2026-06-10),
    // `line.len()` → `ListIter.len` (2026-06-11), `sendfile_pending.get(fd)` →
    // `StaticCompressionCache.get` (2026-06-17).
    //
    // The correct dispatch is by RECEIVER TYPE: for a bare (type-erased) receiver
    // these idioms are the builtin collection operations, which the runtime
    // implements with TAG-DISPATCHED functions (rt_index_get / rt_contains /
    // rt_dict_remove / rt_len) that inspect the receiver's runtime tag and are
    // safe on any value (nil/miss for non-collections). Route them to the builtin
    // BEFORE any name-based resolution so a builtin always wins over a same-named
    // user method here. Receivers whose static type IS known emit a qualified
    // "Type.<method>" name and never take this path (`lookup_name.contains('.')`
    // is false only for erased receivers). Arity is gated so a genuine user
    // method with a different signature (e.g. `get()` / `get(a, b)`) still falls
    // through to normal resolution when the builtin does not apply.
    // `strip_erased_receiver_qualifier`: a `void.` qualifier is erasure spelled
    // out, not a type, so it must take this same builtin route (see that fn).
    let erasure_stripped = strip_erased_receiver_qualifier(lookup_name);
    let bare_builtin_collection = !erasure_stripped.contains('.')
        && is_bare_builtin_collection_method(erasure_stripped, args.len());
    if bare_builtin_collection {
        let recv_ty = ctx.vreg_types.get(&receiver).copied();
        if let Some(result) = try_compile_builtin_method_call(ctx, builder, receiver, lookup_name, args)? {
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result);
                if let Some(rt) = builtin_method_result_type(lookup_name, recv_ty) {
                    ctx.vreg_types.insert(*d, rt);
                }
            }
            return Ok(());
        }
    }
    // Text-only builtins on an erased receiver: the builtin wins unless the
    // calling module itself defines or imports a same-named function/method.
    if is_bare_text_only_builtin_method(erasure_stripped, args.len()) && !bare_method_is_in_scope(ctx, erasure_stripped)
    {
        if let Some(result) = try_compile_builtin_method_call(ctx, builder, receiver, erasure_stripped, args)? {
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result);
                ctx.vreg_types.insert(*d, TypeId::I64);
            }
            return Ok(());
        }
    }
    let receiver_ty = ctx.vreg_types.get(&receiver).copied();
    let allow_qualified_builtin = matches!(
        receiver_ty,
        Some(
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
                | TypeId::STRING
                | TypeId::CHAR
        )
    ) || matches!(
        lookup_name.rsplit_once('.'),
        Some((
            "Array" | "array" | "Dict" | "dict" | "Tuple" | "tuple" | "str" | "String" | "string",
            _
        ))
    );
    // primitive_receiver_trait_impl_dispatch_2026-08-07 Defect A:
    // Qualified `<text|str|String|string>.hash` must check user/trait
    // `impl ... for text` in func_ids/use_map/import_map before falling back
    // to `rt_hash_text` at the end of `compile_method_call_static`.
    let is_qualified_text_hash = matches!(
        lookup_name.rsplit_once('.'),
        Some(("text" | "str" | "String" | "string", "hash"))
    );
    let prefer_builtin_first = lookup_name.contains('.') && allow_qualified_builtin && !is_qualified_text_hash;

    // Only run builtin lowering first for qualified builtin scalar/string
    // receivers like `i64.to_float`. For bare names like `bitmap.get(...)`,
    // prefer resolving an actual method implementation before falling back to
    // collection builtins such as `rt_index_get`.
    if prefer_builtin_first {
        if let Some(result) = try_compile_builtin_method_call(ctx, builder, receiver, lookup_name, args)? {
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result);
                if let Some(rt) = builtin_method_result_type(lookup_name, receiver_ty) {
                    ctx.vreg_types.insert(*d, rt);
                }
            }
            // NOTE: Do NOT store the push result back to the receiver variable.
            // rt_array_push returns bool (success/failure), NOT a new array pointer.
            // The array is mutated in-place; the pointer stays valid.
            // Storing the bool (1=true) back would corrupt the array variable,
            // causing segfaults on subsequent array access.
            return Ok(());
        }
    }

    // Try to find the function - check multiple patterns
    // 1. Exact match (func_name or sanitized variant with _dot_)
    // 2. Type-qualified name (ClassName.method) - search for functions ending with ".func_name"
    let sanitized_name = lookup_name.replace('.', "_dot_");

    // Self-recursion guard: when a free function `fn foo(s: T, ...)` dispatches
    // `s.foo(...)` as a bare MethodCallStatic with func_name == "foo", the
    // exact-match `func_ids.get("foo")` returns the enclosing function itself,
    // producing infinite recursion at runtime.  Skip any exact-match candidate
    // that resolves to the currently-compiling function.
    //
    // Mangled keys use the form "module__name" or raw "name"; ctx.func.name
    // holds either the raw short name or a dot-qualified "Type.method" form.
    let current_fn_name_ex: &str = ctx.func.name.as_str();
    let current_fn_sanitized_ex = current_fn_name_ex.replace('.', "_dot_");
    let is_self = |name: &str| -> bool {
        if lookup_name.contains('.') {
            return false;
        }
        let tail_dot = format!("__{}", current_fn_name_ex);
        let tail_san = format!("__{}", current_fn_sanitized_ex);
        name == current_fn_name_ex
            || name == current_fn_sanitized_ex.as_str()
            || name.ends_with(&tail_dot)
            || name.ends_with(&tail_san)
    };

    let mut method_resolution_error: Option<String> = None;
    // Candidates of an ambiguous bare method on an erased receiver, kept so
    // the vtable-identity type switch below can dispatch them at runtime.
    let mut vtable_switch_candidates: Option<Vec<(String, FuncId)>> = None;
    let func_id = if is_qualified_text_hash {
        match resolve_declared_text_hash_func_id(ctx, args.len()) {
            Ok(id) => id,
            Err(error) => {
                method_resolution_error = Some(error);
                None
            }
        }
    } else {
        resolve_unique_module_qualified_func(ctx, lookup_name)
        .or_else(|| resolve_unique_module_qualified_func(ctx, &sanitized_name))
        .or_else(|| ctx
        .func_ids
        .get(lookup_name)
        .filter(|_| !is_self(lookup_name))
        .copied())
        .or_else(|| {
            ctx.func_ids
                .get(&sanitized_name)
                .filter(|_| !is_self(&sanitized_name))
                .copied()
        })
        .or_else(|| {
            if !lookup_name.contains('.') {
                return None;
            }
            let mapped = ctx
                .use_map
                .get(lookup_name)
                .or_else(|| ctx.import_map.get(lookup_name))
                .or_else(|| ctx.use_map.get(&sanitized_name))
                .or_else(|| ctx.import_map.get(&sanitized_name))?;
            ctx.func_ids
                .get(mapped.as_str())
                .or_else(|| ctx.func_ids.get(&mapped.replace('.', "_dot_")))
                .filter(|_| !is_self(mapped))
                .copied()
        })
        .or_else(|| {
            // Search for a function ending with ".func_name" or "_dot_func_name"
            // If func_name is already qualified (contains '.'), extract the method part only
            let method_part = lookup_name.rsplit('.').next().unwrap_or(lookup_name);

            // Bare `.has(...)` is overwhelmingly the builtin Dict/Set/Array
            // membership idiom (583 uses in src/compiler alone). Binding it
            // by name-suffix to whatever unique `Type_dot_has` method happens
            // to be linked in (e.g. os.kernel CapabilitySet.has in the stage4
            // CLI closure) miscompiles every dict lookup and segfaulted
            // interpret_file in the self-hosted binary (2026-06-10). Skip
            // name-based binding for bare `has`; the builtin fallback lowers
            // it to rt_contains, which tag-dispatches safely at runtime.
            if !lookup_name.contains('.') && method_part == "has" {
                return None;
            }
            // Same policy for bare `len`/`length`/`join` (see the rt_len /
            // rt_string_join routing above): never bind by name-suffix to an
            // arbitrary linked `Type_dot_len` or `Type_dot_join`.
            if !lookup_name.contains('.') && (method_part == "len" || method_part == "length" || method_part == "join") {
                return None;
            }

            // If we have a type qualifier (e.g., "VirtioGpuDriver.init_from_grant"),
            // prefer functions whose full path contains the type name
            let type_qualifier = if lookup_name.contains('.') {
                lookup_name.split('.').next()
            } else {
                None
            };

            // Exclude the currently-compiled function from candidates so that
            // bare `method(...)` inside `Type.method` (or `self.field.method`
            // where `self.field` has unknown type) does not resolve to the
            // enclosing method itself. The "pick shortest candidate" fallback
            // would otherwise produce infinite recursion for delegating
            // wrappers like
            //   fn draw_rect_filled(self, ...):
            //     self.backend.draw_rect_filled(...)
            // where `self.backend` has no concrete type at the call site.
            //
            // `ctx.func.name` is the short form "Type.method" or a bare
            // function name; `func_ids` keys are mangled
            // ("module__Type_dot_method"). A candidate is considered the
            // current function if its mangled name equals or ends with the
            // sanitized short form.
            let current_fn_name: &str = ctx.func.name.as_str();
            let current_fn_sanitized = current_fn_name.replace('.', "_dot_");
            let current_fn_tail_dot = format!("__{}", current_fn_name);
            let current_fn_tail_sanitized = format!("__{}", current_fn_sanitized);
            let candidates: Vec<_> = ctx
                .func_ids
                .iter_method_suffix(method_part)
                .filter(|(k, _)| {
                    let ks = k.as_str();
                    ks != current_fn_name
                        && ks != current_fn_sanitized
                        && !ks.ends_with(&current_fn_tail_dot)
                        && !ks.ends_with(&current_fn_tail_sanitized)
                })
                .collect();
            // A same-named method whose declared parameter count cannot accept
            // this call (receiver + args) can never be the target, so it must
            // not make an otherwise-decidable call ambiguous: `d.dispatch(req)`
            // on a FetchDispatch was refused because VulkanFfi also has a
            // 4-argument `dispatch` (2026-10-05). Only applied when at least one
            // candidate DOES fit, so a call no candidate fits keeps today's path.
            let candidates: Vec<_> = if candidates.len() > 1 {
                let wanted = args.len() + 1;
                let fits = |id: &FuncId| crate::codegen::xlate_view::func_decl_linkage_params(&*ctx.module, *id).1 == wanted;
                if candidates.iter().any(|(_, id)| fits(id)) {
                    candidates.into_iter().filter(|(_, id)| fits(id)).collect()
                } else {
                    candidates
                }
            } else {
                candidates
            };

            if let Some(tq) = type_qualifier {
                // A trait name is not proof that an arbitrary implementation
                // owns the receiver (Read must not select ShbReader).
                if let Some((_, &v)) = candidates
                    .iter()
                    .find(|(k, _)| qualified_method_owner_matches(tq, k, method_part))
                {
                    return Some(v);
                }
                // No candidate matches the type qualifier — return None so
                // that the cross-module use_map/import_map path runs below.
                // Without this, the "pick shortest" fallback at the bottom
                // would match a candidate from an unrelated type (e.g. the
                // enclosing class's own method of the same name), causing
                // infinite recursion for `self.field.method()` calls where
                // `self.field`'s concrete type is not in the current
                // compilation unit's func_ids.
                return None;
            }

            if candidates.len() > 1 {
                let method_dot = format!("_dot_{}", method_part);
                for (cand_name, &cand_id) in &candidates {
                    // Extract type name from candidate: "mod__Type_dot_method" → "Type"
                    if let Some(dot_pos) = cand_name.rfind(&method_dot) {
                        let prefix = &cand_name[..dot_pos];
                        // Get the type name (last segment after __)
                        let type_name = prefix.rsplit("__").next().unwrap_or(prefix);
                        if ctx.use_map.contains_key(type_name) {
                            return Some(cand_id);
                        }
                    }
                }
                // Also check import_map for "TypeName.method" where TypeName is in use_map
                for (raw, mangled) in ctx.import_map.iter() {
                    if raw.ends_with(&format!(".{}", method_part)) && raw.len() > method_part.len() + 1 {
                        let type_part = &raw[..raw.len() - method_part.len() - 1];
                        if ctx.use_map.contains_key(type_part) {
                            // Find the candidate matching this mangled name
                            if let Some((_, &v)) = candidates.iter().find(|(k, _)| k.as_str() == mangled.as_str()) {
                                return Some(v);
                            }
                        }
                    }
                }
            }

            // Fallback: pick shortest name (most specific).
            //
            // SAFETY NOTE (Agent δ, 2026-04-13): when `lookup_name` is a bare
            // unqualified method name (no dot) and `candidates.len() > 1`,
            // "pick shortest" silently dispatches one class's method call to
            // another class's method of the same name — this is what caused
            // `DesktopShell.init()` to be emitted as a call to
            // `Ps2Keyboard.init()` (or `Ps2Mouse.init()` depending on module
            // order) on the x86_64 baremetal desktop lane. See Agent V's
            // 2026-04-13 `launcher_init()`-in-`new()` workaround. When this
            // ambiguity hits with no type hint we now emit a compile-time
            // diagnostic (loud, via `[CODEGEN-AMBIGUOUS-METHOD]`) and return
            // None so the outer path falls back to a cross-module use_map
            // lookup (or `rt_method_not_found` if that also fails) instead
            // of silently picking a random wrong target. For qualified lookups
            // (with type_qualifier) we keep the existing behaviour — the
            // dot-prefix already picked the right candidate above, and the
            // tail here is only a one-candidate fallthrough.
            // 2026-04-18: same FuncId can appear under multiple keys (raw
            // `Type.method` + mangled `module__Type_dot_method` both inserted
            // by declare_functions in common_backend.rs:425-429 — intentional
            // dual-registration for local-call resolution). When all surviving
            // candidates point to the same FuncId, treat as one.
            // See doc/05_design/compiler_rfc_ufcs.md.
            // A BARE Optional/Result helper (`x.unwrap()` with no receiver
            // type in the lookup name) must never be bound by name-suffix to
            // a user method of the same name, whatever the candidate count.
            // This refusal used to sit below the same-FuncId and
            // single-candidate binds, so it only fired for >1 DISTINCT
            // targets; a lone `Poll.unwrap` (registered under its raw and
            // mangled keys, i.e. 2 candidates / 1 FuncId) slipped through
            // and every `[u8]?` / `text?` `.unwrap()` in a closure that links
            // `Poll` called `Poll.unwrap` on an Optional receiver -- e.g.
            // `file_read_regular_no_follow_bounded_bytes` returned an empty
            // array under the JIT driver (hello-world native-build:
            // SCV-E-ADMISSION untracked-membership-publish-failed).
            // Returning None routes the call to the cross-module path, which
            // refuses the same family (`enum_helper`) and lowers it to the
            // tag-dispatching runtime helper.
            if type_qualifier.is_none() && is_enum_helper_method_name(method_part) {
                return None;
            }
            let unique_ids: std::collections::HashSet<_> =
                candidates.iter().map(|(_, id)| **id).collect();
            if type_qualifier.is_none() && candidates.len() > 1 && unique_ids.len() == 1 {
                report_erased_receiver_bind(
                    &ctx.func.name,
                    method_part,
                    args.len(),
                    receiver_ty,
                    candidates[0].0.as_str(),
                    candidates.len(),
                );
                return Some(*candidates[0].1);
            }
            if type_qualifier.is_none() && candidates.len() > 1 {
                if erased_receiver_should_fall_through_ambiguous_method(receiver_ty, method_part) {
                    return None;
                }
                let cand_names: Vec<&str> = candidates.iter().map(|(k, _)| k.as_str()).collect();
                let message = format!(
                    "[CODEGEN-AMBIGUOUS-METHOD] in '{}' bare method '{}' has {} candidates: [{}] — refusing to pick shortest (would silently miscall). Qualify the receiver type (e.g. `var x: Type = ...`) or import only one matching method.",
                    ctx.func.name,
                    method_part,
                    candidates.len(),
                    cand_names.join(", ")
                );
                // Before giving up: if every candidate's owner carries a trait
                // vtable, the receiver's vtable pointer IS its runtime type
                // identity, so dispatch can be decided at runtime (see
                // `try_emit_vtable_type_switch`). Record the candidates; the
                // diagnostic fires only if that switch cannot be built.
                let mut uniq: Vec<(String, FuncId)> = Vec::new();
                for (k, id) in &candidates {
                    if !uniq.iter().any(|(_, u)| u == *id) {
                        uniq.push(((*k).clone(), **id));
                    }
                }
                vtable_switch_candidates = Some(uniq);
                method_resolution_error = Some(message);
                return None;
            }
            // Reaching here means `type_qualifier` is None (a qualified lookup
            // returned above) and `candidates.len() <= 1` (the >1 arms all
            // returned). So this is EXACTLY the single-candidate
            // erased-receiver bind that produced the known thefts, and it is
            // silent today. Report it (default-off) without changing the pick.
            let picked = candidates.iter().min_by_key(|(k, _)| k.len());
            if let Some((cand_name, _)) = picked {
                report_erased_receiver_bind(
                    &ctx.func.name,
                    method_part,
                    args.len(),
                    receiver_ty,
                    cand_name.as_str(),
                    candidates.len(),
                );
            }
            picked.map(|(_, v)| **v)
        })
    };

    if let Some(error) = method_resolution_error {
        if let Some(cands) = vtable_switch_candidates.take() {
            let method_part = lookup_name.rsplit('.').next().unwrap_or(lookup_name);
            if try_emit_vtable_type_switch(ctx, builder, dest, receiver, args, method_part, &cands)? {
                return Ok(());
            }
        }
        eprintln!("{error}");
        return Err(error);
    }

    if let Some(func_id) = func_id {
        let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
        let sig_ref = builder.func.dfg.ext_funcs[func_ref].signature;
        let sig_params = builder.func.dfg.signatures[sig_ref].params.len();
        let mut call_args = if sig_params == args.len() {
            vec![]
        } else {
            vec![get_vreg_or_default(ctx, builder, &receiver)]
        };
        for arg in args {
            call_args.push(get_vreg_or_default(ctx, builder, arg));
        }
        let call_args = super::calls::adapt_args_to_signature(builder, func_ref, call_args);
        let call = adapted_call(builder, func_ref, &call_args);
        if let Some(d) = dest {
            let results = builder.inst_results(call);
            if !results.is_empty() {
                ctx.vreg_values.insert(*d, results[0]);
            } else {
                let null = builder.ins().iconst(types::I64, 0);
                ctx.vreg_values.insert(*d, null);
            }
        }
    } else {
        let resolved_storage: Option<String>;
        let mut type_prefixed_storage;
        let mut dunder_storage;
        let suffix_resolved_storage;
        let mut resolved_name: Option<&str>;
        let mut ambiguous_unqualified = false;
        if is_qualified_text_hash {
            resolved_storage = match resolve_declared_text_hash_import(ctx, args.len()) {
                Ok(mapped) => mapped,
                Err(error) => {
                    eprintln!("{error}");
                    return Err(error);
                }
            };
            resolved_name = resolved_storage.as_deref();
        } else {
            // Cross-module method: resolve via use_map → import_map
            // First try exact match, then check for "TypeName.method" qualified
            // entries in use_map (prefers imported types over alphabetical import_map)
            resolved_name = ctx.use_map.get(func_name).map(|s| s.as_str());
            // The Optional/Result helpers must never be suffix-rebound to a user
            // method of the same name -- same defect as the bare import_map
            // fallback below already refuses, but reached through the two qualified
            // scans instead. macOS Stage 2 linker blocker 2026-09-13: a bare
            // `unwrap` on a `text?` bound to the only `.unwrap` in the import maps
            // (`Poll.unwrap`), which returns 0 for a text receiver. The LLVM twin
            // is `pipeline/native_project/mangle.rs`'s `is_enum_helper_method`;
            // fixing one backend and not the other is how this family recurs.
            // Keyed on the METHOD SEGMENT, not the whole lookup name: a QUALIFIED
            // `MirStaticInit.unwrap` / `T.unwrap` skipped this predicate entirely
            // (it is not literally "unwrap"), so all four scans below still ran and
            // the bare last-resort one bound it to the only `.unwrap` in the import
            // maps. That is the second route behind the 208 residual
            // `bl Poll.unwrap` sites measured on the run-17 Stage 2 candidate
            // (2026-09-13); the LLVM twin is `mangle.rs`'s
            // `enum_helper_owner_matches`. The exact `use_map.get(func_name)`
            // lookup above still runs, so a genuine qualified `Poll.unwrap`
            // resolves.
            let enum_helper_method = lookup_name.rsplit('.').next().unwrap_or(lookup_name);
            let enum_helper = is_enum_helper_method_name(enum_helper_method);
            let erasure_stripped = strip_erased_receiver_qualifier(lookup_name);
            let bare_builtin_collision = !erasure_stripped.contains('.')
                && is_bare_builtin_collection_method(erasure_stripped, args.len());
            // One predicate for all the unqualified rebinding scans below: either
            // family is a name whose qualifier must not be discarded.
            let no_rebind = enum_helper || bare_builtin_collision;
            // Check use_map for "TypeName.func_name" entries (from imported impl methods)
            if resolved_name.is_none() && !no_rebind {
                let method_suffix = format!(".{}", func_name);
                let mut hits: Vec<&str> = Vec::new();
                for (raw, mangled) in ctx.use_map.iter() {
                    if raw.ends_with(&method_suffix)
                        && raw.len() > lookup_name.len() + 1
                        && !hits.contains(&mangled.as_str())
                    {
                        hits.push(mangled.as_str());
                    }
                }
                ambiguous_unqualified |= hits.len() > 1;
                resolved_name = unique_unqualified_rebind(&hits, lookup_name, "use_map");
            }
            // Also check import_map for qualified entries where type is imported
            if resolved_name.is_none() && !no_rebind {
                let method_suffix = format!(".{}", lookup_name);
                let mut hits: Vec<&str> = Vec::new();
                for (raw, mangled) in ctx.import_map.iter() {
                    if raw.ends_with(&method_suffix) && raw.len() > lookup_name.len() + 1 {
                        let type_part = &raw[..raw.len() - method_suffix.len()];
                        if ctx.use_map.contains_key(type_part) && !hits.contains(&mangled.as_str()) {
                            hits.push(mangled.as_str());
                        }
                    }
                }
                ambiguous_unqualified |= hits.len() > 1;
                resolved_name = unique_unqualified_rebind(&hits, lookup_name, "import_map");
            }
            // Final fallback: import_map bare name (may pick wrong overload)
            if resolved_name.is_none() && !no_rebind {
                if !ambiguous_unqualified {
                    resolved_name = ctx.import_map.get(lookup_name).map(|s| s.as_str());
                }
            }

            // If not found and func_name contains '.', try additional name variants.
            // Prefer qualified/type-specific spellings before the bare method name.
            if resolved_name.is_none() {
                if let Some(dot_pos) = lookup_name.rfind('.') {
                    let type_name = &lookup_name[..dot_pos];
                    let method = &lookup_name[dot_pos + 1..];

                    // Try: Type__method (double underscore variant)
                    dunder_storage = format!("{}__{}", type_name, method);
                    resolved_name = ctx
                        .use_map
                        .get(&dunder_storage)
                        .or_else(|| ctx.import_map.get(&dunder_storage))
                        .map(|s| s.as_str());

                    // Try: Type_dot_method (sanitized dot variant, used in cross-compiled targets)
                    if resolved_name.is_none() {
                        let dot_storage = format!("{}_dot_{}", type_name, method);
                        resolved_name = ctx
                            .use_map
                            .get(&dot_storage)
                            .or_else(|| ctx.import_map.get(&dot_storage))
                            .map(|s| s.as_str());
                    }

                    // Try: lowercase_type_method (Simple convention)
                    if resolved_name.is_none() {
                        type_prefixed_storage = format!("{}_{}", type_name.to_lowercase(), method);
                        resolved_name = ctx
                            .use_map
                            .get(&type_prefixed_storage)
                            .or_else(|| ctx.import_map.get(&type_prefixed_storage))
                            .map(|s| s.as_str());
                    }
                }
            }

            // Try: TypeName__method → typename_method (factory/constructor convention)
            // e.g., TreeSitter__new → treesitter_new
            if resolved_name.is_none() {
                if let Some((type_part, method_part)) = func_name.split_once("__") {
                    if type_part.chars().next().is_some_and(|c| c.is_uppercase()) {
                        type_prefixed_storage = format!("{}_{}", type_part.to_lowercase(), method_part);
                        resolved_name = ctx
                            .use_map
                            .get(&type_prefixed_storage)
                            .or_else(|| ctx.import_map.get(&type_prefixed_storage))
                            .map(|s| s.as_str());
                    }
                }
            }

            if resolved_name.is_none() && !ambiguous_unqualified {
                suffix_resolved_storage = resolve_unique_module_qualified_import(ctx, lookup_name);
                resolved_name = suffix_resolved_storage.as_deref();
            }

            // The same bare-name recursion guard must cover cross-module aliases.
            // Delegating self.inner.read_all() is not recursion on self.
            resolved_name = resolved_name.filter(|name| !ambiguous_unqualified && !is_self(name));
        }

        // The cross-module branch binds by NAME ALONE, exactly like the
        // `func_ids` suffix scan on the other branch — but until 2026-09-13 only
        // that other branch reported it, so every bind made here was invisible
        // to `SIMPLE_DEBUG_ERASED_RECEIVER_BIND`. That is why the
        // `StringBuilder.len` miscall (native-interp differential census, class
        // `crash`) produced ZERO diagnostic lines while being the whole defect.
        // Report-only: it never changes which candidate is selected.
        if let Some(resolved) = resolved_name {
            report_erased_receiver_bind(
                ctx.func.name.as_str(),
                lookup_name,
                args.len(),
                ctx.vreg_types.get(&receiver).copied(),
                resolved,
                1,
            );
        }

        if let Some(resolved) = resolved_name {
            let resolved = if resolved.contains('.') {
                std::borrow::Cow::Owned(resolved.replace('.', "_dot_"))
            } else {
                std::borrow::Cow::Borrowed(resolved)
            };
            let is_free_fn = ctx
                .fn_arities
                .get(resolved.as_ref())
                .map(|&arity| arity == args.len())
                .unwrap_or(false);
            let fid = resolve_unique_module_qualified_func(ctx, resolved.as_ref())
                .or_else(|| ctx.func_ids.get(resolved.as_ref()).copied())
                .unwrap_or_else(|| {
                    let call_conv = ctx.module.isa().default_call_conv();
                    let mut sig = Signature::new(call_conv);
                    let param_count = if is_free_fn { args.len() } else { args.len() + 1 };
                    for _ in 0..param_count {
                        sig.params.push(AbiParam::new(types::I64));
                    }
                    sig.returns.push(AbiParam::new(types::I64));
                    let id = ctx
                        .module
                        .declare_function(&resolved, Linkage::Import, &sig)
                        .or_else(|_| {
                            let mut sig2 = Signature::new(call_conv);
                            let alt_count = if is_free_fn { args.len() + 1 } else { args.len() };
                            for _ in 0..alt_count {
                                sig2.params.push(AbiParam::new(types::I64));
                            }
                            sig2.returns.push(AbiParam::new(types::I64));
                            ctx.module.declare_function(&resolved, Linkage::Import, &sig2)
                        })
                        .unwrap_or_else(|_| match ctx.module.get_name(&resolved) {
                            Some(cranelift_module::FuncOrDataId::Func(id)) => id,
                            _ => ctx.runtime_funcs["rt_function_not_found"],
                        });
                    ctx.func_ids.insert(resolved.to_string(), id);
                    id
                });
            let fref = ctx.module.declare_func_in_func(fid, builder.func);
            let mut call_args = if is_free_fn {
                vec![]
            } else {
                vec![get_vreg_or_default(ctx, builder, &receiver)]
            };
            for a in args {
                call_args.push(get_vreg_or_default(ctx, builder, a));
            }
            let call_args = super::calls::adapt_args_to_signature(builder, fref, call_args);
            let call = adapted_call(builder, fref, &call_args);
            if let Some(d) = dest {
                let results = builder.inst_results(call);
                if !results.is_empty() {
                    ctx.vreg_values.insert(*d, results[0]);
                }
            }
        } else if let Some((type_name, "new")) = lookup_name.rsplit_once('.') {
            if args.is_empty() && type_name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                if let Some(d) = dest {
                    ctx.vreg_values.insert(*d, get_vreg_or_default(ctx, builder, &receiver));
                }
            } else {
                let (name_ptr, name_len) = create_string_constant(ctx, builder, func_name)?;
                let result = call_runtime_2(ctx, builder, "rt_function_not_found", name_ptr, name_len);
                if let Some(d) = dest {
                    ctx.vreg_values.insert(*d, result);
                }
            }
        } else {
            let recv_ty = ctx.vreg_types.get(&receiver).copied();
            if let Some(result) = try_compile_builtin_method_call(ctx, builder, receiver, lookup_name, args)? {
                if let Some(d) = dest {
                    ctx.vreg_values.insert(*d, result);
                    if let Some(rt) = builtin_method_result_type(lookup_name, recv_ty) {
                        ctx.vreg_types.insert(*d, rt);
                    }
                }
                return Ok(());
            }
            let (name_ptr, name_len) = create_string_constant(ctx, builder, func_name)?;
            let result = call_runtime_2(ctx, builder, "rt_function_not_found", name_ptr, name_len);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    /// seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28
    /// (Cranelift half): a bare erased-receiver `.byte_len()` / `.char_count()`
    /// takes the text builtin unless the calling module brought a same-named
    /// function or an owning type into scope.
    #[test]
    fn bare_text_only_builtin_method_needs_an_in_scope_user_definition() {
        assert!(is_bare_text_only_builtin_method("byte_len", 0));
        assert!(is_bare_text_only_builtin_method("char_count", 0));
        // A call with arguments is not the text builtin.
        assert!(!is_bare_text_only_builtin_method("byte_len", 1));
        // Qualified names carry receiver-type evidence and take other paths.
        assert!(!is_bare_text_only_builtin_method("str.byte_len", 0));
        assert!(!is_bare_text_only_builtin_method("ByteBuf.byte_len", 0));
        // `len` is shared with collections and has its own routing.
        assert!(!is_bare_text_only_builtin_method("len", 0));

        let mut use_map: HashMap<String, String> = HashMap::new();
        // Importing something else from the defining module is not scope.
        use_map.insert("lb_read_u8".to_string(), "os__kernel__loader__byte_utils__lb_read_u8".to_string());
        use_map.insert("sub_byte_len".to_string(), "lib__x__sub_byte_len".to_string());
        assert!(!use_map_brings_method_into_scope(&use_map, "byte_len"));

        let mut free_fn = use_map.clone();
        free_fn.insert("byte_len".to_string(), "os__kernel__loader__byte_utils__byte_len".to_string());
        assert!(use_map_brings_method_into_scope(&free_fn, "byte_len"));
        assert!(!use_map_brings_method_into_scope(&free_fn, "char_count"));

        let mut owned = use_map.clone();
        owned.insert("ByteBuf.byte_len".to_string(), "lib__common__buf__ByteBuf.byte_len".to_string());
        assert!(use_map_brings_method_into_scope(&owned, "byte_len"));
    }

    #[test]
    fn qualified_receiver_matches_complete_owner_not_trait_substring() {
        assert!(qualified_method_owner_matches("Reader", "module__Reader_dot_read_all", "read_all"));
        assert!(qualified_method_owner_matches("Reader", "Reader.read_all", "read_all"));
        assert!(!qualified_method_owner_matches("Read", "module__ShbReader_dot_read_all", "read_all"));
        assert!(!qualified_method_owner_matches("Write", "module__SmfWriter_dot_write", "write"));
        assert!(!qualified_method_owner_matches("Reader", "module__Reader_dot_read_exact", "read_all"));
    }

    #[test]
    fn erased_receiver_ambiguity_falls_through() {
        assert!(erased_receiver_should_fall_through_ambiguous_method(None, "to_string"));
        assert!(erased_receiver_should_fall_through_ambiguous_method(
            Some(TypeId::ANY),
            "to_string"
        ));
        assert!(!erased_receiver_should_fall_through_ambiguous_method(
            Some(TypeId::ANY),
            "push"
        ));
        assert!(!erased_receiver_should_fall_through_ambiguous_method(
            Some(TypeId::I64),
            "to_string"
        ));
    }

    /// A bare zero-arg `lower()` / `upper()` on an erased receiver is the text
    /// builtin, never a name-suffix bind to a lone user `*.lower` method
    /// (`Avx512InstructionLowerer.lower`, macOS arm64 Stage 2, 2026-09-28).
    /// doc/08_tracking/bug/seed_bare_method_suffix_binds_text_lower_to_user_method_2026-09-28.md
    #[test]
    fn bare_text_case_methods_route_to_builtin_not_user_method() {
        assert!(is_bare_builtin_collection_method("lower", 0));
        assert!(is_bare_builtin_collection_method("upper", 0));
        // A user method with the same name but a different arity still resolves.
        assert!(!is_bare_builtin_collection_method("lower", 1));
        assert!(!is_bare_builtin_collection_method("upper", 1));
    }

    /// The CROSS-MODULE resolution branch of `compile_method_call_static` must
    /// refuse to discard the receiver for a bare builtin collection idiom, not
    /// only for the Optional/Result helpers.
    ///
    /// Native-vs-interpreter differential census, 2026-09-13, class `crash`
    /// (`doc/10_metrics/infra/native_interp_differential_2026-09-13.md`,
    /// `doc/08_tracking/bug/native_stringbuilder_to_text_segv_null_receiver_2026-09-13.md`):
    /// `if freqs.len() == 0` in `most_common_char` has an ERASED array receiver,
    /// so it arrives here as the bare name `len`. The three unqualified scans in
    /// that branch were gated on `!enum_helper` only, so with
    /// `common.string_builder` in the closure the first of them bound the call
    /// to `StringBuilder.len`; that tail-calls `StringBuilder.to_text`, which
    /// loads field 0 of a receiver that was never passed — SEGV at
    /// `StringBuilder_dot_to_text+16`, `ldr x28,[x8]`, x8 = 0.
    ///
    /// Asserted at SOURCE level for the same reason as
    /// `mangle.rs`'s `cranelift_enum_helper_guard_is_keyed_on_the_method_segment`:
    /// the scans are inline in a function that needs a whole Cranelift
    /// `FunctionBuilder` to call.
    #[test]
    fn cross_module_scans_refuse_bare_builtin_collection_idioms() {
        let src = include_str!("closures_structs.rs");
        // Every needle below is assembled with `concat!` so that this test's own
        // source — which `include_str!` pulls in — cannot satisfy the assertion
        // it is making. Written as plain literals, deleting the guard left the
        // test GREEN because it matched itself; the sabotage run that proved
        // this is why the concat! split is load-bearing, not cosmetic.
        let predicate_needle = concat!("let no_rebind = enum_helper || ", "bare_builtin_collision;");
        assert!(
            src.contains(predicate_needle),
            "the cross-module refusal must cover BOTH families"
        );
        // All three unqualified scans in that branch must consult it. The needle
        // is assembled at compile time so this assertion's own source line does
        // not appear in `include_str!` as a fourth match.
        let scan_needle = concat!("if resolved_name.is_none() && !", "no_rebind {");
        assert_eq!(
            src.matches(scan_needle).count(),
            3,
            "every unqualified cross-module scan must be guarded by `no_rebind`"
        );
        // BOTH policy sites must first strip the `void.` pseudo-qualifier: the
        // builtin route in `compile_method_call_static` and the cross-module
        // refusal. Without this the incident's `void.len` reads as a genuine
        // type-qualified call and every guard above is a no-op for it.
        let strip_needle = concat!("let erasure_stripped = ", "strip_erased_receiver_qualifier(lookup_name);");
        assert_eq!(
            src.matches(strip_needle).count(),
            2,
            "both the builtin route and the cross-module refusal must strip erasure qualifiers"
        );
        // And the predicates themselves must classify the incident's call.
        assert_eq!(strip_erased_receiver_qualifier("void.len"), "len");
        assert!(is_bare_builtin_collection_method(
            strip_erased_receiver_qualifier("void.len"),
            0
        ));
        assert!(is_bare_builtin_collection_method("length", 0));
        // A user method with a different arity is NOT in the family and still
        // resolves through the scans above.
        assert!(!is_bare_builtin_collection_method("len", 1));
        // A genuine type qualifier is untouched, so a real cross-module
        // `StringBuilder.len` still resolves to its own method.
        assert_eq!(strip_erased_receiver_qualifier("StringBuilder.len"), "StringBuilder.len");
        assert!(!is_bare_builtin_collection_method(
            strip_erased_receiver_qualifier("StringBuilder.len"),
            0
        ));
        // `void` alone, and a deeper path, are not pseudo-qualified calls.
        assert_eq!(strip_erased_receiver_qualifier("void"), "void");
        assert_eq!(strip_erased_receiver_qualifier("void.a.b"), "void.a.b");
    }

    #[test]
    fn erased_dict_views_use_builtin_dispatch() {
        // `set` remains outside this broad bare-name gate: user-defined
        // `set(k, v)` methods must retain normal method resolution. The narrow
        // dynamic codegen arm below is reached only by the pre-existing erased
        // collection route, where it uses rt_collection_set.
        assert!(!is_bare_builtin_collection_method("set", 2));
        assert!(is_bare_builtin_collection_method("keys", 0));
        assert!(is_bare_builtin_collection_method("values", 0));
        assert!(!is_bare_builtin_collection_method("keys", 1));
        // `items()` joins `keys`/`values` (doc/08_tracking/bug/
        // dict_items_for_loop_destructure_and_jit_missing_2026-09-12.md,
        // defect 2's erased-receiver half) — it has no user-defined
        // competing method anywhere in the tree, so it carries no theft
        // risk. `entries()` deliberately stays OUT of this gate: real
        // user-defined `entries()` methods exist on other types (Map,
        // HashMap, PersistentMap, etc.), so routing a bare `.entries()` here
        // would risk silently stealing one of those calls. This assertion
        // guards against that risk being reintroduced.
        assert!(is_bare_builtin_collection_method("items", 0));
        assert!(!is_bare_builtin_collection_method("items", 1));
        assert!(!is_bare_builtin_collection_method("entries", 0));
    }

    /// A bare `text.starts_with(prefix)` must reach `rt_string_starts_with`
    /// before any name/use_map resolution, or it binds to whatever
    /// `Type.starts_with` (e.g. `ByteSpan.starts_with`) happens to be linked
    /// into the entry closure and dereferences the text as that struct.
    #[test]
    fn erased_text_prefix_suffix_use_builtin_dispatch() {
        assert!(is_bare_builtin_collection_method("starts_with", 1));
        assert!(is_bare_builtin_collection_method("ends_with", 1));
        // Arity-gated: a differently-shaped user method still resolves normally.
        assert!(!is_bare_builtin_collection_method("starts_with", 0));
        assert!(!is_bare_builtin_collection_method("starts_with", 2));
        assert!(!is_bare_builtin_collection_method("ends_with", 2));
    }

    /// Same defect class as `starts_with`: a bare `text.slice(a, b)` was
    /// binding to `ByteSpan.slice` (reloc census on `mod_0.o`, 2026-07-28)
    /// instead of the tag-dispatching `rt_slice`. Arities are the ones
    /// `try_compile_builtin_method_call` implements: start required, end and
    /// step optional.
    #[test]
    fn erased_slice_uses_builtin_dispatch() {
        assert!(is_bare_builtin_collection_method("slice", 1));
        assert!(is_bare_builtin_collection_method("slice", 2));
        assert!(is_bare_builtin_collection_method("slice", 3));
        // Arity-gated at both ends: no-start and over-long forms still resolve
        // through normal name resolution.
        assert!(!is_bare_builtin_collection_method("slice", 0));
        assert!(!is_bare_builtin_collection_method("slice", 4));
    }

    /// Same defect class again, enumerated in the 2026-07-28 census (8 stolen
    /// binds) and reproduced minimally 2026-08-01: an erased `text` receiver
    /// bound `.index_of(needle)` to a same-module `Foo.index_of` and returned
    /// that method's value instead of the match position.
    #[test]
    fn erased_index_of_uses_builtin_dispatch() {
        assert!(is_bare_builtin_collection_method("index_of", 1));
        // Arity-gated: only the 1-arg builtin idiom is captured, so a user
        // `index_of()` / `index_of(a, b)` still resolves normally.
        assert!(!is_bare_builtin_collection_method("index_of", 0));
        assert!(!is_bare_builtin_collection_method("index_of", 2));
    }

    /// The two Cranelift bare-name dispatch tables must not send a
    /// receiver-polymorphic method to a receiver-SPECIFIC helper, and must not
    /// contain a SECOND arm for a name already matched earlier — Rust `match`
    /// is first-match-wins, so a second arm is dead code that reads like a
    /// working array route. `calls.rs` carried exactly that for `find`.
    ///
    /// Each check pairs "the dead mapping is gone" with "the live mapping is
    /// present", so deleting an arm cannot satisfy the test.
    ///
    /// Self-matching is impossible by construction rather than by excluding a
    /// region: every needle contains `"` characters, which in THIS file's source
    /// are written `\"`, so the assertion text never contains the needle it
    /// searches for. (Region-excluding would not work here anyway —
    /// `calls.rs` declares its `mod tests` near the TOP of the file, above the
    /// dispatch table being checked.)
    #[test]
    fn cranelift_bare_name_tables_have_no_dead_or_receiver_specific_find_reverse() {
        let calls = include_str!("calls.rs");
        let closures = include_str!("closures_structs.rs");

        // --- calls.rs -------------------------------------------------------
        assert!(
            calls.contains("\"find\" => Some(\"rt_find\")"),
            "calls.rs must route the bare `find` to the polymorphic rt_find"
        );
        assert!(
            !calls.contains("\"find\" => Some(\"rt_array_find\")"),
            "the dead second `find` arm must not come back — it is unreachable"
        );
        assert!(
            !calls.contains("\"find\" | \"find_str\" => Some(\"rt_string_find\")"),
            "the bare `find` must not be folded back into the text-only arm"
        );
        assert!(
            calls.contains("\"find_str\" => Some(\"rt_string_find\")"),
            "`find_str` is text-only and must keep its direct route"
        );
        // `reverse` vs `rev`/`reversed` are DIFFERENT contracts, not synonyms.
        // These assertions previously demanded `"reverse" => rt_reverse`, i.e.
        // they PINNED the divergence: `interpreter_method/mod.rs` lists
        // `"reverse"` in `MUTATING_METHODS` and omits `"rev"`/`"reversed"`, so
        // the interpreter rebinds the receiver for `reverse` alone, while the
        // copying helper left it untouched. Measured: `a.reverse()` leaves
        // `a == [3,2,1]`, `a.rev()` leaves `a == [1,2,3]`.
        assert!(
            calls.contains("\"reverse\" => Some(\"rt_reverse_mut\")"),
            "calls.rs must route the MUTATING `reverse` to rt_reverse_mut"
        );
        assert!(
            !calls.contains("\"reverse\" => Some(\"rt_reverse\")"),
            "the copying rt_reverse does not rebind the receiver; that is the rev/reversed contract"
        );
        assert!(
            !calls.contains("\"reverse\" => Some(\"rt_array_reverse\")"),
            "rt_array_reverse returns a bool and is absent from runtime_native.c"
        );
        // The pure spellings must NOT follow `reverse` — the whole point of the
        // split. This is the true-positive control for this pair.
        assert!(
            calls.contains("\"rev\" | \"reversed\" => Some(\"rt_reverse\")"),
            "rev/reversed must keep the copying rt_reverse"
        );

        // --- closures_structs.rs -------------------------------------------
        assert!(
            closures.contains("\"find\" => \"rt_find\""),
            "bare `find` must reach rt_find"
        );
        assert!(
            !closures.contains("\"find\" => \"rt_string_find\""),
            "the text-only route made every array find answer -1"
        );
        assert!(
            closures.contains("\"reverse\" => \"rt_reverse_mut\""),
            "bare mutating `reverse` must reach rt_reverse_mut"
        );
        assert!(!closures.contains("\"reverse\" => \"rt_reverse\""));
        assert!(!closures.contains("\"reverse\" => \"rt_array_reverse\""));
        assert!(
            closures.contains("\"rev\" | \"reversed\" => \"rt_reverse\""),
            "rev/reversed must keep the copying rt_reverse"
        );

        // --- sort ------------------------------------------------------------
        // `sort` carried the identical divergence `reverse` had: the bare-name
        // tables routed it to `rt_array_sort`, which sorts IN PLACE, returns a
        // bool, applies to every receiver, and does not exist in
        // runtime_native.c at all. It used to sit below as this test's
        // "true-positive control" — which is exactly how a known-wrong mapping
        // gets PINNED by the test meant to protect the family. `rt_sort` copies,
        // matching the interpreter's `arr.to_vec()` -> `Value::array(new_arr)`.
        assert!(
            calls.contains("\"sort\" => Some(\"rt_sort\")"),
            "calls.rs must route `sort` to the copying rt_sort"
        );
        assert!(
            !calls.contains("\"sort\" => Some(\"rt_array_sort\")"),
            "rt_array_sort mutates in place and returns a bool"
        );
        assert!(
            closures.contains("\"sort\" => \"rt_sort\""),
            "bare `sort` must reach rt_sort"
        );
        assert!(!closures.contains("\"sort\" => \"rt_array_sort\""));

        // --- push / pop / clear ----------------------------------------------
        // The same divergence, on the last three type-blind mutator names. The
        // array-only helpers fail CLOSED on a text receiver, so text answered
        // `0` (push), nil (pop) and the UNCLEARED receiver (clear) here while
        // the interpreter returned a new text. Measured on `var t = "abc"`
        // before the split, JIT / interpreter:
        //   push  -> `0`     / `"abcd"`
        //   pop   -> `nil`   / `Option::Some("c")`
        //   clear -> `"abc"` / `""`
        // `rt_push`/`rt_pop`/`rt_clear` dispatch on the receiver; the array
        // contract is byte-for-byte what it was.
        assert!(
            calls.contains("\"push\" => Some(\"rt_push\")"),
            "calls.rs must route `push` to the receiver-dispatched rt_push"
        );
        assert!(
            !calls.contains("\"push\" => Some(\"rt_array_push\")"),
            "rt_array_push fails closed to `false` on a text receiver"
        );
        assert!(calls.contains("\"pop\" => Some(\"rt_pop\")"));
        assert!(!calls.contains("\"pop\" => Some(\"rt_array_pop\")"));
        assert!(calls.contains("\"clear\" => Some(\"rt_clear\")"));
        assert!(!calls.contains("\"clear\" => Some(\"rt_array_clear\")"));
        assert!(
            closures.contains("\"push\" | \"append\" => \"rt_push\""),
            "bare `push`/`append` must reach rt_push"
        );
        assert!(!closures.contains("\"push\" | \"append\" => \"rt_array_push\""));
        assert!(closures.contains("\"pop\" => \"rt_pop\""));
        assert!(!closures.contains("\"pop\" => \"rt_array_pop\""));
        assert!(closures.contains("\"clear\" => \"rt_clear\""));
        assert!(!closures.contains("\"clear\" => \"rt_array_clear\""));

        // True-positive control: receiver-SPECIFIC methods must STAY specific,
        // so this cannot be satisfied by a table that renamed everything.
        // `first`/`filter` take an array receiver in both tables and have no
        // text counterpart, so unlike `sort` they are genuinely specific.
        assert!(calls.contains("\"first\" => Some(\"rt_array_first\")"));
        assert!(closures.contains("\"filter\" => \"rt_array_filter\""));
    }

    #[test]
    fn erased_join_uses_builtin_dispatch() {
        assert!(is_bare_builtin_collection_method("join", 1));
        assert!(!is_bare_builtin_collection_method("join", 0));
        assert!(!is_bare_builtin_collection_method("join", 2));
        assert_eq!(builtin_method_result_type("join", None), Some(TypeId::STRING));
    }

    #[test]
    fn qualified_text_hash_prefers_declared_trait_impl_over_rt_hash_text() {
        use crate::codegen::JitCompiler;
        use crate::mir::{BlockId, LocalKind, MirFunction, MirInst, MirLocal, MirModule, Terminator};

        let mut text_hash_impl = MirFunction::new(
            "text.hash".to_string(),
            TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        text_hash_impl.new_vreg();
        text_hash_impl.params.push(MirLocal {
            name: "self".to_string(),
            ty: TypeId::STRING,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        let sentinel = text_hash_impl.new_vreg();
        let impl_block = text_hash_impl.block_mut(BlockId(0)).unwrap();
        impl_block.instructions.push(MirInst::ConstInt {
            dest: sentinel,
            value: 4242,
        });
        impl_block.terminator = Terminator::Return(Some(sentinel));

        let make_caller = |fn_name: &str, method_name: &str| {
            let mut caller = MirFunction::new(
                fn_name.to_string(),
                TypeId::I64,
                simple_parser::ast::Visibility::Public,
            );
            let recv = caller.new_vreg();
            let result = caller.new_vreg();
            let block = caller.block_mut(BlockId(0)).unwrap();
            block.instructions.push(MirInst::ConstString {
                dest: recv,
                value: "hello".to_string(),
            });
            block.instructions.push(MirInst::MethodCallStatic {
                dest: Some(result),
                receiver: recv,
                func_name: method_name.to_string(),
                args: Vec::new(),
            });
            block.terminator = Terminator::Return(Some(result));
            caller
        };

        let mut module = MirModule::new();
        module.functions.push(text_hash_impl);
        module.functions.push(make_caller("text_caller", "text.hash"));
        module.functions.push(make_caller("str_caller", "str.hash"));

        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        jit.compile_module(&module).expect("module must JIT-compile");
        unsafe {
            assert_eq!(jit.call_i64_void("text_caller").expect("text_caller"), 4242);
            assert_eq!(jit.call_i64_void("str_caller").expect("str_caller"), 4242);
        }
    }

    #[test]
    fn qualified_text_hash_falls_back_to_rt_hash_text_when_no_impl_declared() {
        use crate::codegen::JitCompiler;
        use crate::mir::{BlockId, MirFunction, MirInst, MirModule, Terminator};

        let make_caller = |fn_name: &str, method_name: &str| {
            let mut caller = MirFunction::new(
                fn_name.to_string(),
                TypeId::I64,
                simple_parser::ast::Visibility::Public,
            );
            let recv = caller.new_vreg();
            let result = caller.new_vreg();
            let block = caller.block_mut(BlockId(0)).unwrap();
            block.instructions.push(MirInst::ConstString {
                dest: recv,
                value: "hello".to_string(),
            });
            block.instructions.push(MirInst::MethodCallStatic {
                dest: Some(result),
                receiver: recv,
                func_name: method_name.to_string(),
                args: Vec::new(),
            });
            block.terminator = Terminator::Return(Some(result));
            caller
        };

        let mut module = MirModule::new();
        module.functions.push(make_caller("text_fallback", "text.hash"));
        module.functions.push(make_caller("str_fallback", "str.hash"));

        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        jit.compile_module(&module).expect("module must JIT-compile");
        unsafe {
            assert_eq!(
                jit.call_i64_void("text_fallback").expect("text_fallback"),
                -6615550055289275125i64
            );
            assert_eq!(
                jit.call_i64_void("str_fallback").expect("str_fallback"),
                -6615550055289275125i64
            );
        }
    }

    fn with_text_hash_test_ctx<R>(
        use_map: HashMap<String, String>,
        import_map: HashMap<String, String>,
        fn_arities: HashMap<String, usize>,
        ambiguous_names: std::collections::HashSet<String>,
        f: impl FnOnce(&mut InstrContext<'_, cranelift_jit::JITModule>) -> R,
    ) -> R {
        // Same ISA settings as JitCompiler: JITBuilder::new defaults to
        // is_pic=true, whose PLT path cranelift-jit implements only on x86_64
        // ("PLT is currently only supported on x86_64" on aarch64).
        let settings = crate::codegen::common_backend::BackendSettings::jit();
        let (_flags, isa) = crate::codegen::common_backend::create_isa_and_flags(&settings).expect("jit isa");
        let jit_builder = cranelift_jit::JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let mut jit_mod = cranelift_jit::JITModule::new(jit_builder);
        let rt_funcs = HashMap::new();
        let mut ctx = InstrContext::new_for_test(&mut jit_mod, &rt_funcs);
        let use_map_ref: &'static HashMap<String, String> = Box::leak(Box::new(use_map));
        let import_map_ref: &'static std::sync::Arc<HashMap<String, String>> =
            Box::leak(Box::new(std::sync::Arc::new(import_map)));
        let fn_arities_ref: &'static std::sync::Arc<HashMap<String, usize>> =
            Box::leak(Box::new(std::sync::Arc::new(fn_arities)));
        let ambiguous_ref: &'static std::sync::Arc<std::collections::HashSet<String>> =
            Box::leak(Box::new(std::sync::Arc::new(ambiguous_names)));
        ctx.use_map = use_map_ref;
        ctx.import_map = import_map_ref;
        ctx.fn_arities = fn_arities_ref;
        ctx.ambiguous_names = ambiguous_ref;
        f(&mut ctx)
    }

    fn declare_dummy_fn(ctx: &mut InstrContext<'_, cranelift_jit::JITModule>, name: &str, param_count: usize) -> FuncId {
        let call_conv = ctx.module.isa().default_call_conv();
        let mut sig = Signature::new(call_conv);
        for _ in 0..param_count {
            sig.params.push(AbiParam::new(types::I64));
        }
        sig.returns.push(AbiParam::new(types::I64));
        let id = ctx
            .module
            .declare_function(name, Linkage::Import, &sig)
            .expect("declare dummy fn");
        ctx.func_ids.insert(name.to_string(), id);
        id
    }

    #[test]
    fn qualified_text_hash_does_not_hijack_free_text_hash_function() {
        use crate::codegen::JitCompiler;
        use crate::mir::{BlockId, MirFunction, MirInst, MirLocal, MirModule, Terminator};

        with_text_hash_test_ctx(
            HashMap::from([("text_hash".to_string(), "mod_a__text_hash".to_string())]),
            HashMap::from([
                ("text_hash".to_string(), "mod_a__text_hash".to_string()),
                ("string_hash".to_string(), "mod_b__string_hash".to_string()),
                ("text__hash".to_string(), "mod_c__text__hash".to_string()),
            ]),
            HashMap::new(),
            std::collections::HashSet::new(),
            |ctx| {
                declare_dummy_fn(ctx, "text_hash", 1);
                declare_dummy_fn(ctx, "mod_a__text_hash", 1);
                assert_eq!(resolve_declared_text_hash_func_id(ctx, 0), Ok(None));
                assert_eq!(resolve_declared_text_hash_import(ctx, 0), Ok(None));
            },
        );

        let mut free_fn = MirFunction::new(
            "text_hash".to_string(),
            TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        let free_param = free_fn.new_vreg();
        free_fn.params.push(MirLocal {
            name: "s".to_string(),
            ty: TypeId::STRING,
            kind: crate::mir::LocalKind::Parameter,
            is_ghost: false,
        });
        let sentinel = free_fn.new_vreg();
        let free_block = free_fn.block_mut(BlockId(0)).unwrap();
        let _ = free_param;
        free_block.instructions.push(MirInst::ConstInt {
            dest: sentinel,
            value: 424242,
        });
        free_block.terminator = Terminator::Return(Some(sentinel));

        let make_caller = |fn_name: &str, method_name: &str| {
            let mut caller = MirFunction::new(
                fn_name.to_string(),
                TypeId::I64,
                simple_parser::ast::Visibility::Public,
            );
            let recv = caller.new_vreg();
            let result = caller.new_vreg();
            let block = caller.block_mut(BlockId(0)).unwrap();
            block.instructions.push(MirInst::ConstString {
                dest: recv,
                value: "hello".to_string(),
            });
            block.instructions.push(MirInst::MethodCallStatic {
                dest: Some(result),
                receiver: recv,
                func_name: method_name.to_string(),
                args: Vec::new(),
            });
            block.terminator = Terminator::Return(Some(result));
            caller
        };

        let mut module = MirModule::new();
        module.functions.push(free_fn);
        module.functions.push(make_caller("call_text", "text.hash"));
        module.functions.push(make_caller("call_str", "str.hash"));

        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        jit.compile_module(&module).expect("module must JIT-compile");
        unsafe {
            assert_eq!(
                jit.call_i64_void("call_text").expect("call_text"),
                -6615550055289275125i64
            );
            assert_eq!(
                jit.call_i64_void("call_str").expect("call_str"),
                -6615550055289275125i64
            );
        }
    }

    #[test]
    fn qualified_text_hash_rejects_wrong_arity_impl() {
        use crate::codegen::JitCompiler;
        use crate::mir::{BlockId, MirFunction, MirInst, MirLocal, MirModule, Terminator};

        with_text_hash_test_ctx(
            HashMap::new(),
            HashMap::from([("text.hash".to_string(), "mod_a__text_dot_hash".to_string())]),
            HashMap::from([("mod_a__text_dot_hash".to_string(), 2)]),
            std::collections::HashSet::new(),
            |ctx| {
                let id = declare_dummy_fn(ctx, "mod_a__text_dot_hash", 2);
                assert_eq!(resolve_declared_text_hash_func_id(ctx, 0), Ok(None));
                assert_eq!(resolve_declared_text_hash_func_id(ctx, 1), Ok(Some(id)));
                assert_eq!(resolve_declared_text_hash_import(ctx, 0), Ok(None));
                assert_eq!(
                    resolve_declared_text_hash_import(ctx, 1),
                    Ok(Some("mod_a__text_dot_hash".to_string()))
                );
            },
        );

        let mut two_arg_impl = MirFunction::new(
            "text.hash".to_string(),
            TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        two_arg_impl.new_vreg();
        two_arg_impl.new_vreg();
        two_arg_impl.params.push(MirLocal {
            name: "self".to_string(),
            ty: TypeId::STRING,
            kind: crate::mir::LocalKind::Parameter,
            is_ghost: false,
        });
        two_arg_impl.params.push(MirLocal {
            name: "seed".to_string(),
            ty: TypeId::I64,
            kind: crate::mir::LocalKind::Parameter,
            is_ghost: false,
        });
        let sentinel = two_arg_impl.new_vreg();
        let impl_block = two_arg_impl.block_mut(BlockId(0)).unwrap();
        impl_block.instructions.push(MirInst::ConstInt {
            dest: sentinel,
            value: 999999,
        });
        impl_block.terminator = Terminator::Return(Some(sentinel));

        let mut caller = MirFunction::new(
            "zero_arg_caller".to_string(),
            TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        let recv = caller.new_vreg();
        let result = caller.new_vreg();
        let block = caller.block_mut(BlockId(0)).unwrap();
        block.instructions.push(MirInst::ConstString {
            dest: recv,
            value: "hello".to_string(),
        });
        block.instructions.push(MirInst::MethodCallStatic {
            dest: Some(result),
            receiver: recv,
            func_name: "str.hash".to_string(),
            args: Vec::new(),
        });
        block.terminator = Terminator::Return(Some(result));

        let mut module = MirModule::new();
        module.functions.push(two_arg_impl);
        module.functions.push(caller);

        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        jit.compile_module(&module).expect("module must JIT-compile");
        unsafe {
            assert_eq!(
                jit.call_i64_void("zero_arg_caller").expect("zero_arg_caller"),
                -6615550055289275125i64
            );
        }
    }

    #[test]
    fn qualified_text_hash_rejects_multi_module_ambiguity() {
        use crate::codegen::JitCompiler;
        use crate::mir::{BlockId, MirFunction, MirInst, MirLocal, MirModule, Terminator};

        with_text_hash_test_ctx(
            HashMap::new(),
            HashMap::from([
                ("text.hash".to_string(), "mod_a__text_dot_hash".to_string()),
                ("String.hash".to_string(), "mod_b__String_dot_hash".to_string()),
            ]),
            HashMap::new(),
            std::collections::HashSet::new(),
            |ctx| {
                declare_dummy_fn(ctx, "mod_a__text_dot_hash", 1);
                declare_dummy_fn(ctx, "mod_b__String_dot_hash", 1);
                let func_err = resolve_declared_text_hash_func_id(ctx, 0).expect_err("func_ids ambiguity");
                assert!(func_err.contains("[CODEGEN-AMBIGUOUS-METHOD]"));
                let import_err = resolve_declared_text_hash_import(ctx, 0).expect_err("import_map ambiguity");
                assert!(import_err.contains("[CODEGEN-AMBIGUOUS-METHOD]"));
            },
        );

        with_text_hash_test_ctx(
            HashMap::new(),
            HashMap::new(),
            HashMap::new(),
            std::collections::HashSet::from(["text.hash".to_string()]),
            |ctx| {
                let err = resolve_declared_text_hash_import(ctx, 0).expect_err("ambiguous_names must fail closed");
                assert!(err.contains("[CODEGEN-AMBIGUOUS-METHOD]"));
            },
        );

        with_text_hash_test_ctx(
            HashMap::from([("text.hash".to_string(), "mod_a__text_dot_hash".to_string())]),
            HashMap::new(),
            HashMap::new(),
            std::collections::HashSet::from(["text.hash".to_string()]),
            |ctx| {
                assert_eq!(
                    resolve_declared_text_hash_import(ctx, 0),
                    Ok(Some("mod_a__text_dot_hash".to_string()))
                );
            },
        );

        with_text_hash_test_ctx(
            HashMap::new(),
            HashMap::new(),
            HashMap::new(),
            std::collections::HashSet::from(["hash".to_string()]),
            |ctx| {
                assert_eq!(resolve_declared_text_hash_import(ctx, 0), Ok(None));
            },
        );

        let make_impl = |name: &str, ret: i64| {
            let mut f = MirFunction::new(
                name.to_string(),
                TypeId::I64,
                simple_parser::ast::Visibility::Public,
            );
            f.new_vreg();
            f.params.push(MirLocal {
                name: "self".to_string(),
                ty: TypeId::STRING,
                kind: crate::mir::LocalKind::Parameter,
                is_ghost: false,
            });
            let v = f.new_vreg();
            let b = f.block_mut(BlockId(0)).unwrap();
            b.instructions.push(MirInst::ConstInt { dest: v, value: ret });
            b.terminator = Terminator::Return(Some(v));
            f
        };
        let mut caller = MirFunction::new(
            "ambiguous_caller".to_string(),
            TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        let recv = caller.new_vreg();
        let result = caller.new_vreg();
        let block = caller.block_mut(BlockId(0)).unwrap();
        block.instructions.push(MirInst::ConstString {
            dest: recv,
            value: "hello".to_string(),
        });
        block.instructions.push(MirInst::MethodCallStatic {
            dest: Some(result),
            receiver: recv,
            func_name: "str.hash".to_string(),
            args: Vec::new(),
        });
        block.terminator = Terminator::Return(Some(result));

        let mut module = MirModule::new();
        module.functions.push(make_impl("mod_a__text_dot_hash", 111));
        module.functions.push(make_impl("mod_b__String_dot_hash", 222));
        module.functions.push(caller);

        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        assert!(jit.compile_module(&module).is_err());
    }

    #[test]
    fn qualified_text_hash_supports_str_and_string_owners_consistently() {
        use crate::codegen::JitCompiler;
        use crate::mir::{BlockId, MirFunction, MirInst, MirLocal, MirModule, Terminator};

        with_text_hash_test_ctx(
            HashMap::new(),
            HashMap::from([("str.hash".to_string(), "mod_s__str_dot_hash".to_string())]),
            HashMap::new(),
            std::collections::HashSet::new(),
            |ctx| {
                assert_eq!(
                    resolve_declared_text_hash_import(ctx, 0),
                    Ok(Some("mod_s__str_dot_hash".to_string()))
                );
            },
        );

        let mut string_impl = MirFunction::new(
            "String.hash".to_string(),
            TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        string_impl.new_vreg();
        string_impl.params.push(MirLocal {
            name: "self".to_string(),
            ty: TypeId::STRING,
            kind: crate::mir::LocalKind::Parameter,
            is_ghost: false,
        });
        let sentinel = string_impl.new_vreg();
        let impl_block = string_impl.block_mut(BlockId(0)).unwrap();
        impl_block.instructions.push(MirInst::ConstInt {
            dest: sentinel,
            value: 777001,
        });
        impl_block.terminator = Terminator::Return(Some(sentinel));

        let make_caller = |fn_name: &str, method_name: &str| {
            let mut caller = MirFunction::new(
                fn_name.to_string(),
                TypeId::I64,
                simple_parser::ast::Visibility::Public,
            );
            let recv = caller.new_vreg();
            let result = caller.new_vreg();
            let block = caller.block_mut(BlockId(0)).unwrap();
            block.instructions.push(MirInst::ConstString {
                dest: recv,
                value: "hello".to_string(),
            });
            block.instructions.push(MirInst::MethodCallStatic {
                dest: Some(result),
                receiver: recv,
                func_name: method_name.to_string(),
                args: Vec::new(),
            });
            block.terminator = Terminator::Return(Some(result));
            caller
        };

        let mut module = MirModule::new();
        module.functions.push(string_impl);
        module.functions.push(make_caller("c_text", "text.hash"));
        module.functions.push(make_caller("c_str", "str.hash"));
        module.functions.push(make_caller("c_upper", "String.hash"));
        module.functions.push(make_caller("c_lower", "string.hash"));

        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        jit.compile_module(&module).expect("module must JIT-compile");
        unsafe {
            for name in ["c_text", "c_str", "c_upper", "c_lower"] {
                assert_eq!(jit.call_i64_void(name).expect(name), 777001);
            }
        }
    }
}

/// `true` for the integer code-point-to-character builtin, in either the bare
/// (`chr`) or the receiver-qualified (`i64.chr`) spelling the caller's
/// `lookup_name` can carry. The receiver-type prefix is restricted to integer
/// spellings so a user-defined `SomeStruct.chr` still resolves normally.
fn is_int_chr_method(name: &str) -> bool {
    let (owner, method) = match name.rsplit_once('.') {
        Some((owner, method)) => (Some(owner), method),
        None => (None, name),
    };
    if !matches!(method, "chr" | "to_char") {
        return false;
    }
    match owner {
        None => true,
        Some(owner) => matches!(
            owner,
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "int" | "uint" | "Int" | "isize" | "usize"
        ),
    }
}

/// Static result type of a builtin method, when it is knowable from the method
/// name plus the (possibly unknown) receiver type.
///
/// This exists because the builtin call sites below only ever recorded the
/// result VALUE (`ctx.vreg_values`) and never its TYPE (`ctx.vreg_types`). A
/// *directly chained* builtin — `arg.substring(10).to_int()` — therefore handed
/// the next method a receiver vreg with no recorded type, and the numeric-cast
/// block further down defaults a missing type to `TypeId::I64`
/// (`unwrap_or(TypeId::I64)`). `to_int` then skipped the `from_ty ==
/// TypeId::STRING` branch that routes to `rt_string_to_int` and fell into the
/// generic raw-register conversion, which returned the intermediate text's HEAP
/// POINTER as a "successful" integer — no error, no warning, exit 0, and a
/// value that changed between runs. Binding the intermediate to a typed `val`
/// first made it correct, because that path does record the type.
///
/// Deliberately conservative: it answers `None` unless the result type is
/// certain, so a wrong entry can never make a previously-correct call worse.
/// Text-returning entries require a known-STRING receiver for the same reason —
/// `slice` is shared with arrays, where the result is an array, not text.
fn builtin_method_result_type(method: &str, receiver_ty: Option<TypeId>) -> Option<TypeId> {
    let method = method.rsplit('.').next().unwrap_or(method);
    match method {
        // Length/position queries are raw i64 on every receiver.
        "len" | "length" | "char_code_at" | "index_of" | "last_index_of" | "find_index" => Some(TypeId::I64),
        // Predicates are bool on every receiver.
        "is_empty" | "contains" | "starts_with" | "ends_with" => Some(TypeId::BOOL),
        // Numeric predicates (`compile_scalar_parity_method`) yield an i8 flag.
        m if crate::codegen::scalar_float_methods::is_int_predicate(m)
            || matches!(m, "is_nan" | "is_finite" | "is_infinite") =>
        {
            Some(TypeId::BOOL)
        }
        // Text-in/text-out on a TEXT RECEIVER AND ON NO OTHER RECEIVER. There
        // is no array/dict `trim` or `to_upper`, so classifying these without
        // knowing the receiver type cannot mis-type any other receiver — and
        // an unknown receiver type is exactly the situation a CHAINED builtin
        // creates, which is the case this whole function exists to fix.
        // Requiring `receiver_ty == Some(STRING)` here left the chained form
        // (`"  42  ".trim().to_i64()`) still returning the intermediate text's
        // HEAP POINTER as a "successful" integer.
        // doc/08_tracking/bug/seed_jit_string_to_i64_float_tagged_silent_wrong_2026-07-28.md
        "trim" | "trim_start" | "trim_end" | "to_upper" | "to_uppercase" | "to_lower" | "to_lowercase" | "char_at"
        | "replace" | "join" => Some(TypeId::STRING),
        // `slice`/`substring`/`concat` are shared with array receivers, where
        // the result is an array, not text — so they stay receiver-gated. A
        // wrong entry here could make a previously-correct call worse.
        "substring" | "slice" | "concat" | "reverse" | "rev" | "reversed" => {
            if receiver_ty == Some(TypeId::STRING) {
                Some(TypeId::STRING)
            } else {
                None
            }
        }
        m => super::methods::numeric_cast_target(m),
    }
}

/// Try to compile a builtin method call (String, Array methods)
/// Returns Some(result_value) if the method was handled, None otherwise
fn try_compile_builtin_method_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    receiver: VReg,
    method: &str,
    args: &[VReg],
) -> InstrResult<Option<cranelift_codegen::ir::Value>> {
    let receiver_val = get_vreg_or_default(ctx, builder, &receiver);

    // A BARE (unqualified) name is only emitted for an erased receiver, whose
    // value is a tagged RuntimeValue (see compile_method_call_static).
    let erased_receiver = !method.contains('.');
    // primitive_receiver_trait_impl_dispatch_2026-08-07 Defect A: a qualified
    // `<numeric|bool>.hash` call must reach the user's `impl Hash for <T>`;
    // the name-keyed `hash => rt_hash_text` builtin below would pass the raw
    // scalar as a text pointer (silent 0) and shadow the impl.
    if let Some((qual, "hash")) = method.rsplit_once('.') {
        if matches!(
            qual,
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64" | "bool"
        ) {
            return Ok(None);
        }
    }
    // Integer predicates / sign / pow and float classification on a typed
    // (qualified) numeric receiver: same inline lowering as
    // `compile_builtin_method`. An erased (bare) receiver is a tagged
    // RuntimeValue and keeps the dynamic route.
    // doc/08_tracking/bug/jit_primitive_method_parity_gaps_2026-11-13.md
    if let Some((qual, plain)) = method.rsplit_once('.') {
        if matches!(
            qual,
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64"
        ) {
            if let Some((val, _ty)) =
                super::methods::compile_scalar_parity_method(ctx, builder, qual, plain, receiver_val, args)?
            {
                return Ok(Some(val));
            }
        }
    }
    // Integer max/min/clamp/abs on a QUALIFIED integer receiver (`i64.max`,
    // `u32.clamp`, ...). A bare name means an erased tagged receiver — skip.
    if let Some((qual, m @ ("max" | "min" | "clamp" | "abs"))) = method.rsplit_once('.') {
        if matches!(qual, "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64") {
            let arg_vals: Vec<_> = args.iter().map(|a| get_vreg_or_default(ctx, builder, a)).collect();
            if let Some(v) =
                super::methods::emit_int_min_max(builder, m, receiver_val, &arg_vals, qual.starts_with('u'))
            {
                return Ok(Some(v));
            }
        }
    }
    // Extract qualifier + plain method name from qualified name (e.g., "text.len" -> "len")
    let receiver_qual = method.rsplit_once('.').map(|(q, _)| q);
    let method = method.rsplit('.').next().unwrap_or(method);

    if receiver_qual == Some("Array") && matches!(method, "reduce" | "fold") {
        if let Some(result) = try_pinned_fold(ctx, builder, receiver_val, args) {
            return Ok(Some(result));
        }
        if let Some(result) = try_typed_float_fold(ctx, builder, receiver_val, args) {
            return Ok(Some(result));
        }
    }

    // Handle slice specially since it has optional parameters
    if method == "slice" || method == "substring" {
        let Some(&slice_id) = ctx.runtime_funcs.get("rt_slice_text_bytes") else {
            return Ok(None);
        };
        let slice_ref = ctx.module.declare_func_in_func(slice_id, builder.func);

        // start argument (required)
        let start = if !args.is_empty() {
            get_vreg_or_default(ctx, builder, &args[0])
        } else {
            builder.ins().iconst(types::I64, 0)
        };

        // end argument (optional, defaults to collection length)
        let end = if args.len() > 1 {
            get_vreg_or_default(ctx, builder, &args[1])
        } else {
            // Open end: the runtime clamps to the receiver's own length, in its
            // own unit (BYTES for text here, elements for an array).
            builder.ins().iconst(types::I64, i64::MAX)
        };

        // step argument (optional, defaults to 1)
        let step = if args.len() > 2 {
            get_vreg_or_default(ctx, builder, &args[2])
        } else {
            builder.ins().iconst(types::I64, 1)
        };

        let call = adapted_call(builder, slice_ref, &[receiver_val, start, end, step]);
        return Ok(Some(builder.inst_results(call)[0]));
    }

    // is_empty: compile as rt_len(receiver) == 0
    if method == "is_empty" {
        let cp_len = string_cp_len_ref(ctx, builder);
        let tuple_len = tuple_len_ref(ctx, builder);
        let len_val = inline_runtime_len_value(builder, receiver_val, ctx.baremetal, ctx.fam_arrays, cp_len, tuple_len);
        let zero = builder.ins().iconst(types::I64, 0);
        let result = builder
            .ins()
            .icmp(cranelift_codegen::ir::condcodes::IntCC::Equal, len_val, zero);
        return Ok(Some(result));
    }

    // Numeric type conversion methods must produce a real native cast so later
    // boxing preserves the intended width and signedness.
    //
    // The cast names are matched EXACTLY in `methods::numeric_cast_target` so
    // non-cast `to_*` names (`to_upper`, `to_utf8`, etc.) fall through below.
    if let Some((converted, _to_ty)) =
        super::methods::compile_numeric_cast_method(ctx, builder, receiver, receiver_val, method, erased_receiver)?
    {
        return Ok(Some(converted));
    }

    // FR-COMPILER-012: scalar float intrinsics via MethodCallStatic path
    if crate::codegen::scalar_float_methods::is_native_unary(method) && !matches!(method, "trunc" | "round") {
        let src_ty = builder.func.dfg.value_type(receiver_val);
        let is_float = src_ty == types::F32 || src_ty == types::F64;
        if is_float {
            let result_val = match method {
                "sqrt" => builder.ins().sqrt(receiver_val),
                "abs" => builder.ins().fabs(receiver_val),
                "floor" => builder.ins().floor(receiver_val),
                "ceil" => builder.ins().ceil(receiver_val),
                _ => unreachable!(),
            };
            return Ok(Some(result_val));
        } else if method == "sqrt" {
            // Integer sqrt: convert to f64, compute sqrt
            let f64_val = super::core::int_to_float(
                builder,
                receiver_val,
                types::F64,
                super::core::vreg_is_signed(ctx, receiver),
            );
            let result_val = builder.ins().sqrt(f64_val);
            return Ok(Some(result_val));
        } else if method == "abs" {
            // Integer abs: native Cranelift `iabs` instruction.
            let result_val = builder.ins().iabs(receiver_val);
            return Ok(Some(result_val));
        }
        // floor/ceil/round have no integer meaning; fall through.
    }
    // `trunc` is also a first-class Cranelift float instruction (round toward
    // zero) — same treatment as the block above.
    if method == "trunc" {
        let src_ty = builder.func.dfg.value_type(receiver_val);
        if src_ty == types::F32 || src_ty == types::F64 {
            let result_val = builder.ins().trunc(receiver_val);
            return Ok(Some(result_val));
        }
    }
    // The remaining float math methods (`sin`/`cos`/`tan`/.../`pow`/`max`/
    // `min`) have no native Cranelift instruction; route them to the same
    // `rt_math_*` runtime symbols the free-function forms already use
    // (`mir/lower/lowering_expr_builtin.rs::lower_libm_math`), declared with
    // the real `f64 -> f64` ABI. This is the actual dispatch site for method
    // calls lowered via `MirInst::MethodCallStatic` (this function), which is
    // a separate table from the `MirInst::BuiltinMethod` one in
    // `codegen/instr/methods.rs::compile_builtin_method`.
    // See doc/08_tracking/bug/float_and_int_math_methods_missing_on_numeric_receivers_2026-08-10.md.
    {
        let unary_rt_name = crate::codegen::scalar_float_methods::rt_math_unary(method);
        let binary_rt_name = crate::codegen::scalar_float_methods::rt_math_binary(method);
        let src_ty = builder.func.dfg.value_type(receiver_val);
        let is_float = src_ty == types::F32 || src_ty == types::F64;
        if is_float {
            if let Some(rt_name) = unary_rt_name {
                let recv_f64 = if src_ty == types::F32 {
                    builder.ins().fpromote(types::F64, receiver_val)
                } else {
                    receiver_val
                };
                let mut result_val = call_runtime_1(ctx, builder, rt_name, recv_f64);
                if src_ty == types::F32 {
                    result_val = builder.ins().fdemote(types::F32, result_val);
                }
                return Ok(Some(result_val));
            }
            if let Some(rt_name) = binary_rt_name {
                if args.is_empty() {
                    return Ok(None);
                }
                let arg_val = get_vreg_or_default(ctx, builder, &args[0]);
                let arg_ty = builder.func.dfg.value_type(arg_val);
                let recv_f64 = if src_ty == types::F32 {
                    builder.ins().fpromote(types::F64, receiver_val)
                } else {
                    receiver_val
                };
                let arg_f64 = if arg_ty == types::F32 {
                    builder.ins().fpromote(types::F64, arg_val)
                } else if arg_ty != types::F64 {
                    // Integer arg (e.g. `f.max(5)`): convert to float.
                    super::core::int_to_float(builder, arg_val, types::F64, super::core::vreg_is_signed(ctx, args[0]))
                } else {
                    arg_val
                };
                let mut result_val = call_runtime_2(ctx, builder, rt_name, recv_f64, arg_f64);
                if src_ty == types::F32 {
                    result_val = builder.ins().fdemote(types::F32, result_val);
                }
                return Ok(Some(result_val));
            }
        }
    }

    // Map method names to runtime functions
    let runtime_func = match method {
        // String methods
        "starts_with" => "rt_string_starts_with",
        "ends_with" => "rt_string_ends_with",
        "concat" => "rt_string_concat",
        "contains" => "rt_contains",
        "char_at" => "rt_string_char_at",
        // See calls.rs: `at` is receiver-dispatched via `rt_at` so an array
        // receiver yields a real `Option` instead of a silent `nil`.
        "at" => "rt_at",
        "char_code_at" => "rt_string_char_code_at",
        "byte_at" => "rt_string_byte_at",
        "hash" if args.is_empty() => "rt_hash_text",
        // Array methods.
        //
        // Receiver-polymorphic (see calls.rs): the array-only helpers fail
        // closed on a text receiver, so a text `push`/`pop`/`clear` produced
        // `0` / nil / the UNCLEARED receiver here while the interpreter
        // returned a new text. `rt_push`/`rt_pop`/`rt_clear` dispatch on the
        // receiver and leave the array contract unchanged.
        "push" | "append" => "rt_push",
        "pop" => "rt_pop",
        "sum" if args.is_empty() => "rt_array_sum",
        "clear" => "rt_clear",
        // Bulk in-place span copy — JIT counterpart of the interpreter's
        // `arr.write_span(src, dst_off, src_off, count)` mutating method
        // (rt_array_write_span mutates the receiver heap array in place and
        // returns the count written). Array-only name; no other receiver
        // type defines it.
        "write_span" => "rt_array_write_span",
        // Bulk in-place volatile fill (`arr.fill_span(dst_off, count, value)`):
        // same array-only, raw-count contract as write_span.
        "fill_span" => "rt_array_fill_span",
        // Generic collection methods (work on String, Array, Tuple, Dict)
        "len" | "length" => "rt_len",
        // Result/Option methods.
        //
        // This is the bare/dynamic-dispatch fallback used when the receiver's
        // static type is erased (`Any`) or is a flat-nullable `T?` (HIR
        // `Pointer { inner: T }`, which stores its payload directly rather
        // than as a boxed `Option::Some` enum object). `rt_enum_payload`
        // returns tagged-nil (`RuntimeValue` bit pattern `3`, see
        // `create_enum_value` in codegen/instr/result.rs) whenever the
        // receiver is not a genuine heap-tagged `Enum` object — which is
        // always true for flat-nullable locals holding a present value.
        // Callers here then either pass that nil straight to `print` (empty
        // output instead of the value) or, when the statically-inferred
        // return type is an integer, wrap it in another `BoxInt`, which
        // re-tags the nil bit-pattern as if it were a raw int and prints the
        // tag pattern itself (`3`) instead of the real value — see
        // doc/08_tracking/bug/seed_interp_flat_nullable_unwrap_wrong_value_2026-07-16.md.
        // `rt_unwrap_or_self` has the correct fallback semantics: it returns
        // the enum's payload for a genuine boxed `Enum`, and otherwise
        // returns the receiver value unchanged (already the right answer for
        // a flat-nullable's raw/tagged payload).
        // `.unwrap()` must return the Ok/Some payload for ANY enum receiver
        // (Result, Option, ...) and TRAP on Err/None — real method-call
        // semantics, distinct from `rt_unwrap_or_self` below `unwrap_or`
        // uses, which backs the never-trapping `??` operator and only
        // special-cases the reserved Option enum id (returning every other
        // enum, including Result, unchanged). Routing `.unwrap()` through
        // that operator helper silently returned the boxed `Result` enum
        // itself for `Result.Ok(v).unwrap()` instead of `v` — see
        // doc/08_tracking/bug/native_unwrap_returns_enum_wrapper_instead_of_payload_2026-08-11.md.
        "unwrap" => if ctx.baremetal { "rt_unwrap_or_trap" } else { "rt_unwrap_or_trap_tagged" },
        // `.unwrap_or(default)` — real method-call semantics: return the
        // Ok/Some payload, or `default` on Err/None, for ANY enum receiver
        // (Result, Option, ...), never trapping. Distinct from
        // `rt_unwrap_or_self`, which the `??` operator alone must keep using
        // (see the `??` note above `.unwrap()`) — this call site now takes
        // TWO args (receiver, default), which the generic call-arg builder
        // below already threads through unmodified.
        // See doc/08_tracking/bug/native_unwrap_returns_enum_wrapper_instead_of_payload_2026-08-11.md.
        "unwrap_or" => "rt_unwrap_or_value",
        "unwrap_or_else" => "rt_unwrap_or_else",
        "unwrap_err" => if ctx.baremetal { "rt_enum_payload" } else { "rt_enum_payload_tagged" },
        // `opt.or(other)` / `opt.ok_or(err)` (interpreter_method/special/
        // types.rs): `Some` keeps the receiver / wraps its payload in `Ok`,
        // `None` yields `other` / `Err(err)`. Both sides are built eagerly and
        // chosen with `select` on `rt_is_some`. Before these arms the JIT
        // raised "Function 'Option.or' not found".
        // doc/08_tracking/bug/jit_primitive_method_parity_gaps_2026-11-13.md
        "or" | "ok_or" if args.len() == 1 => {
            let payload_fn = if ctx.baremetal {
                "rt_enum_payload"
            } else {
                "rt_enum_payload_tagged"
            };
            let needed: &[&str] = if method == "or" {
                &["rt_is_some"]
            } else {
                &["rt_is_some", payload_fn, "rt_enum_new"]
            };
            if needed.iter().any(|name| !ctx.runtime_funcs.contains_key(*name)) {
                return Ok(None);
            }
            let other = get_vreg_or_default(ctx, builder, &args[0]);
            let present = call_runtime_1(ctx, builder, "rt_is_some", receiver_val);
            if method == "or" {
                return Ok(Some(builder.ins().select(present, receiver_val, other)));
            }
            let disc = |name: &str| simple_runtime::value::hash_variant_discriminant(name) as i64;
            let payload = call_runtime_1(ctx, builder, payload_fn, receiver_val);
            let enum_id = builder.ins().iconst(types::I32, 0);
            let ok_disc = builder.ins().iconst(types::I32, disc("Ok"));
            let err_disc = builder.ins().iconst(types::I32, disc("Err"));
            let ok_val = call_runtime_3(ctx, builder, "rt_enum_new", enum_id, ok_disc, payload);
            let err_val = call_runtime_3(ctx, builder, "rt_enum_new", enum_id, err_disc, other);
            return Ok(Some(builder.ins().select(present, ok_val, err_val)));
        }
        // `.expect(msg)` — same Ok/Some-payload-or-trap semantics as
        // `.unwrap()` (see the comment above), but traps with the CALLER'S
        // message via the dedicated `rt_expect_or_trap(receiver, msg)`
        // runtime helper (mirrors the interpreter's
        // `interpreter_method/special/types.rs` `"expect"` arms) instead of
        // `.unwrap()`'s fixed "called unwrap on Err/None" text.
        //
        // This is a dedicated block (not a bare string like `unwrap` above)
        // because it takes 2 args (receiver + msg) instead of 1, so it
        // cannot reuse the shared tail below the big `match`, which always
        // declares a receiver-only signature. `.expect()` used to fail
        // entirely with "Function 'expect' not found": before this arm
        // existed, no runtime symbol of that name existed at all; the
        // interim single-receiver-arg version that followed then failed
        // closed on `ctx.runtime_funcs.get(...) else { return Ok(None) }`
        // when the symbol was not already pre-declared (which a bare
        // unannotated `.expect(msg)` call never triggers, since the
        // referenced-names pre-pass keys off `MirInst::Call`, not
        // `MirInst::MethodCallStatic`). Declare-on-demand instead of failing
        // closed.
        // See doc/08_tracking/bug/native_unwrap_returns_enum_wrapper_instead_of_payload_2026-08-11.md.
        "expect" => {
            let msg_val = args
                .first()
                .map(|a| get_vreg_or_default(ctx, builder, a))
                .unwrap_or_else(|| builder.ins().iconst(types::I64, 0));
            let func_id = if let Some(&fid) = ctx.runtime_funcs.get("rt_expect_or_trap") {
                fid
            } else {
                let call_conv = ctx.module.isa().default_call_conv();
                let mut sig = cranelift_codegen::ir::Signature::new(call_conv);
                sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                sig.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                match ctx
                    .module
                    .declare_function("rt_expect_or_trap", cranelift_module::Linkage::Import, &sig)
                {
                    Ok(fid) => fid,
                    Err(_) => return Ok(None),
                }
            };
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            let call = adapted_call(builder, func_ref, &[receiver_val, msg_val]);
            return Ok(Some(builder.inst_results(call)[0]));
        }
        "is_none" => {
            let Some(&func_id) = ctx.runtime_funcs.get("rt_is_none") else {
                return Ok(None);
            };
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            let call = adapted_call(builder, func_ref, &[receiver_val]);
            let bool_result = builder.inst_results(call)[0];
            let result = builder.ins().sextend(types::I64, bool_result);
            return Ok(Some(result));
        }
        "is_some" => {
            let Some(&func_id) = ctx.runtime_funcs.get("rt_is_some") else {
                return Ok(None);
            };
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            let call = adapted_call(builder, func_ref, &[receiver_val]);
            let bool_result = builder.inst_results(call)[0];
            let result = builder.ins().sextend(types::I64, bool_result);
            return Ok(Some(result));
        }
        "is_ok" | "is_err" => {
            let check_variant = if method == "is_ok" { "Ok" } else { "Err" };
            // Untyped receiver: MIR already lowered typed (incl. user-enum)
            // receivers with the owner's index, so this is builtin Result (#6953).
            let disc = crate::hir::builtin_owner_discriminant("Result", check_variant).unwrap_or(0);
            let Some(&check_id) = ctx.runtime_funcs.get("rt_enum_check_variant") else {
                return Ok(None);
            };
            let check_ref = ctx.module.declare_func_in_func(check_id, builder.func);
            let enum_id_val = builder.ins().iconst(types::I64, 0);
            let disc_val = builder.ins().iconst(types::I64, disc);
            let call = adapted_call(builder, check_ref, &[receiver_val, enum_id_val, disc_val]);
            let bool_result = builder.inst_results(call)[0];
            let result = builder.ins().sextend(types::I64, bool_result);
            return Ok(Some(result));
        }
        // `n.chr()` / `n.to_char()` — build a character from a code point.
        //
        // There was no arm for this anywhere on the Cranelift path, so the
        // call reached the last-resort branch in `compile_method_call_static`
        // and emitted `rt_function_not_found("i64.chr")`, which aborts with
        // "Function 'i64.chr' not found". The tree-walk interpreter
        // (interpreter_method/primitives.rs:212), the LLVM backend
        // (codegen/llvm/functions.rs:2406, functions/calls.rs:2049) and the
        // pure-Simple MIR lowering
        // (50.mir/_MirLoweringExpr/method_calls_literals.spl:1005) all
        // implement it, so ~100 `.chr()` call sites in src/lib were outages on
        // the default engine alone — including ASCII-only paths such as
        // base_encoding's `_char_from_code`.
        //
        // `method` here is the caller's `lookup_name`, which for a qualified
        // call is still the DOTTED name ("i64.chr"), hence the suffix test.
        // The receiver-type prefix is restricted to integer spellings so a
        // genuine `SomeStruct.chr` method is left to normal resolution.
        //
        // `rt_char_from_code` is the canonical registered runtime ABI for this
        // operation.  The legacy `text_dot_from_char_code` export has the
        // same implementation, but is intentionally absent from the static
        // provider manifest, so declaring it directly makes a strict JIT
        // module NULL-jump/fail closed.  Keep Cranelift aligned with the MIR
        // and runtime manifests rather than bypassing provider ownership.
        //
        // doc/08_tracking/bug/text_byte_len_vs_codepoint_index_family_2026-08-06.md
        m if args.is_empty() && is_int_chr_method(m) => {
            let fid = if let Some(&existing) = ctx.func_ids.get("rt_char_from_code") {
                existing
            } else {
                let mut sig = Signature::new(ctx.module.isa().default_call_conv());
                sig.params.push(AbiParam::new(types::I64));
                sig.returns.push(AbiParam::new(types::I64));
                match ctx.module.declare_function("rt_char_from_code", Linkage::Import, &sig) {
                    Ok(id) => {
                        ctx.func_ids.insert("rt_char_from_code".to_string(), id);
                        id
                    }
                    Err(_) => return Ok(None),
                }
            };
            let fref = ctx.module.declare_func_in_func(fid, builder.func);
            let call = adapted_call(builder, fref, &[receiver_val]);
            return Ok(Some(builder.inst_results(call)[0]));
        }
        // Map/filter/join
        "join" => "rt_string_join",
        "merge" => {
            if args.len() == 1 {
                let other_val = get_vreg_or_default(ctx, builder, &args[0]);
                // Array receiver only: the byte/element load is the right unit.
                let count = inline_runtime_len_value(builder, other_val, ctx.baremetal, ctx.fam_arrays, None, None);
                if let Some(&func_id) = ctx.runtime_funcs.get("rt_array_extend_i64") {
                    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
                    adapted_call(builder, func_ref, &[receiver_val, other_val, count]);
                    return Ok(Some(receiver_val));
                }
            }
            return Ok(None);
        }
        // `[T].reserve(additional)` — capacity hint; contents and `len` are
        // untouched and the array header never moves. Compiled as a NO-OP in
        // this JIT table: reserve is an optimization hint with no observable
        // effect, so no runtime call is emitted (the real grower
        // `rt_array_reserve` exists in the runtime for the static-linked
        // lanes; see codegen/runtime_sffi.rs and elf_utils.rs). Before this
        // arm, the call fell through to cross-module suffix resolution,
        // linked the unresolvable name "Array.reserve", and the runtime
        // aborted with "Function 'Array.reserve' not found" (exit 70) —
        // doc/08_tracking/bug/compiler_seed_missing_array_reserve_2026-11-12.md.
        "reserve" => {
            let _additional = args.first().map(|a| get_vreg_or_default(ctx, builder, a));
            return Ok(Some(receiver_val));
        }
        "map" => {
            // Receiver-polymorphic, exactly like `at` and `index_of` below.
            //
            // This used to call `rt_option_map` directly, under a comment
            // claiming it "also works for arrays since rt_option_map checks if
            // the value is an enum with Some/None". That claim was WRONG, and
            // wrong in the direction that produces a silent answer rather than
            // an error: `rt_is_none(array)` is false, so the early return does
            // not fire; `rt_enum_payload(array)` fails its Enum type test and
            // returns NIL; the closure is then invoked EXACTLY ONCE on that
            // NIL and the result is wrapped in `Some`. `[1,2,3].map(f)`
            // answered `Some(f(nil))` — one call instead of three, on a value
            // never in the receiver — with no error and exit 0.
            //
            // `rt_map` tests the receiver: arrays get `rt_array_map`, and
            // everything else keeps the exact previous `rt_option_map` result.
            if let Some(&func_id) = ctx.runtime_funcs.get("rt_map") {
                let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
                let closure_val = get_vreg_or_default(ctx, builder, &args[0]);
                let call = adapted_call(builder, func_ref, &[receiver_val, closure_val]);
                return Ok(Some(builder.inst_results(call)[0]));
            }
            return Ok(None);
        }
        "filter" => "rt_array_filter",
        // See calls.rs: `rt_array_sort` sorts IN PLACE and returns a bool, for
        // every receiver, and does not exist in runtime_native.c. The
        // interpreter mutates nothing and returns a new collection, which is
        // what `rt_sort` does.
        "sort" => "rt_sort",
        // See calls.rs: `rt_array_reverse` reverses IN PLACE and returns a
        // bool, for every receiver. The interpreter mutates nothing and returns
        // a new collection, which is what `rt_reverse` does.
        // MUTATING spelling — see calls.rs. `rev`/`reversed` keep `rt_reverse`.
        "reverse" => "rt_reverse_mut",
        "first" => "rt_array_first",
        "last" => "rt_array_last",
        // Receiver-polymorphic. This table had no array arm for `find` at all,
        // so `arr.find(pred)` took the string route and answered -1. `rt_find`
        // routes an array receiver with a callable closure to `rt_array_find`
        // and leaves every other shape on `rt_string_find`'s exact answer; the
        // return shape differs by receiver, which is the pre-existing contract.
        "find" => "rt_find",
        "any" => "rt_array_any",
        "all" => "rt_array_all",
        // `arr.reduce(init, f)` / `arr.fold(init, f)`: `(init, func)` order,
        // combiner called as `(acc, item)` -- pinned to the interpreter by
        // `rt_array_reduce` (runtime/src/value/collections.rs). Previously
        // only the LLVM backend dispatched it ("Function 'Array.reduce' not found").
        "reduce" | "fold" if args.len() == 2 => "rt_array_reduce",
        // `rt_array_enumerate` has always existed in the runtime but had no
        // dispatch arm, so `arr.enumerate()` raised "Function 'Array.enumerate'
        // not found" and still exited 0. It returns (index, item) tuples,
        // matching the interpreter.
        "enumerate" => "rt_array_enumerate",
        // String extra methods
        // `strip`/`trimmed` are interpreter-level aliases of `trim`
        // (interpreter_method/string.rs: `"trim" | "trimmed" | "strip"`).
        "trim" | "trimmed" | "strip" => "rt_string_trim",
        // `trim_left`/`trim_right`: interpreter aliases of trim_start/trim_end.
        "trim_start" | "trim_left" if args.len() == 1 => "rt_string_trim_start_matches",
        "trim_start" | "trim_left" => "rt_string_trim_start",
        "trim_end" | "trim_right" if args.len() == 1 => "rt_string_trim_end_matches",
        "trim_end" | "trim_right" => "rt_string_trim_end",
        // `split` is arity-aware, same as `substr` below: with a limit
        // argument the interpreter consumes it via bounded `splitn` semantics
        // (interpreter_helpers/method_dispatch.rs "split"), which the runtime
        // mirrors in `rt_string_split_limit`. Mapping a two-arg call straight
        // to `rt_string_split` dropped the limit on the floor (the extra arg
        // was passed but never read), so `"a:b:c".split(":", 2)` returned the
        // full 3-element split under the JIT while the interpreter honored
        // the bound. See doc/08_tracking/bug/text_split_limit_ignored_2026-07-20.md.
        "split" if args.len() == 2 => "rt_string_split_limit",
        "split" => "rt_string_split",
        "bytes" => "rt_string_bytes",
        "chars" => "rt_string_chars",
        "lines" | "split_lines" => "rt_string_lines",
        "replace" => "rt_string_replace",
        // See calls.rs: `.repeat()` had no runtime definition at all, so it
        // silently produced the SPECIAL_ERROR sentinel instead of a string.
        "repeat" => "rt_string_repeat",
        // See calls.rs: seven is_* spellings share four runtime entry points.
        "is_digit" | "is_numeric" => "rt_string_is_digit",
        "is_alpha" | "is_alphabetic" => "rt_string_is_alpha",
        "is_alphanumeric" | "is_alnum" => "rt_string_is_alnum",
        "is_whitespace" => "rt_string_is_whitespace",
        // See calls.rs: text methods that had no runtime definition at all.
        "char_count" => "rt_string_char_count",
        "to_digit" => "rt_string_to_digit",
        "byte_len" => "rt_string_len",
        "capitalize" => "rt_string_capitalize",
        "swapcase" => "rt_string_swapcase",
        "title" | "titlecase" => "rt_string_title",
        "chomp" => "rt_string_chomp",
        "trim_start_matches" => "rt_string_trim_start_matches",
        "trim_end_matches" => "rt_string_trim_end_matches",
        "removeprefix" | "remove_prefix" => "rt_string_remove_prefix",
        "removesuffix" | "remove_suffix" => "rt_string_remove_suffix",
        "squeeze" => "rt_string_squeeze",
        "replace_first" => "rt_string_replace_first",
        "push_str" => "rt_string_concat",
        "pad_left" | "pad_start" => "rt_string_pad_left",
        "pad_right" | "pad_end" => "rt_string_pad_right",
        "center" => "rt_string_center",
        "zfill" => "rt_string_zfill",
        "find_all" | "find_indices" => "rt_string_find_all",
        // Arity-aware, see calls.rs: tagged nil and the integer 3 are the same
        // bits, so `substr`'s optional int argument needs two symbols rather
        // than a padded default. `args` here EXCLUDES the receiver.
        "substr" if args.len() >= 2 => "rt_string_substr",
        "substr" => "rt_string_substr_from",
        // See calls.rs: receiver-dispatched in the runtime, because this table
        // is keyed on the method name alone.
        "rev" | "reversed" => "rt_reverse",
        "take" | "taken" => "rt_take",
        "drop" | "dropped" | "skip" => "rt_drop",
        "sorted" => "rt_string_sorted",
        "partition" => "rt_string_partition",
        "rpartition" => "rt_string_rpartition",
        // Full alias sets, matching interpreter_method/string.rs:76-77.
        "to_upper" | "upper" | "up" | "uppercase" | "to_uppercase" => "rt_string_to_upper",
        "to_lower" | "lower" | "down" | "lowercase" | "to_lowercase" => "rt_string_to_lower",
        // `parse_i64` intentionally omitted: parse_* returns an Option in the
        // interpreter but a raw i64 here. See the note in calls.rs.
        "to_int" | "to_i64" => "rt_string_to_int",
        "to_int_any_opt" => "rt_any_to_int_opt",
        "parse_int" | "parse_i32" | "parse_i64" => "rt_string_parse_int",
        "to_float" | "to_f64" | "parse_float" | "parse_f64" | "parse_f64_safe" => "rt_string_to_float",
        // Receiver-polymorphic: see rt_index_of.
        "index_of" => "rt_index_of",
        "find_str" => "rt_string_find",
        "rfind" | "last_index_of" => "rt_string_rfind",
        "to_string" | "to_text" | "str" => "rt_to_string",
        // Dict/collection methods
        "get" => "rt_get",
        // Receiver-dispatched. This table is keyed on the METHOD NAME ALONE and
        // carries no receiver type, so mapping `remove` straight to
        // `rt_dict_remove` made EVERY array `.remove(i)` a silent no-op that
        // returned nil (rt_dict_remove type-checks its receiver as a Dict and
        // takes an early-out on an Array). `rt_remove` inspects the receiver at
        // runtime, same as the `rt_pop` / `rt_reverse` / `rt_index_of` arms
        // above, and falls through to `rt_dict_remove` for non-arrays.
        // doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
        "remove" => "rt_collection_remove",
        // Keep `set` out of the broad bare-name gate: a user-defined
        // `set(k, v)` must retain normal method resolution. This arm is used
        // only after the existing erased-collection route selected it.
        "set" if args.len() == 2 => "rt_collection_set",
        "keys" => "rt_dict_keys",
        "values" => "rt_dict_values",
        // `d.items()` on an erased (bare) receiver: same runtime call the
        // typed-receiver MIR lowering path already uses
        // (mir/lower/lowering_expr_method.rs), returning an array of (key,
        // value) tuples matching the interpreter's `items()`/`entries()`
        // shape. `"entries"` is deliberately NOT added here — see the
        // `is_bare_builtin_collection_method` gate above for why (real
        // user-defined `entries()` methods on other types create a theft
        // risk that `items()` does not have). See doc/08_tracking/bug/
        // dict_items_for_loop_destructure_and_jit_missing_2026-09-12.md.
        "items" => "rt_dict_entries",
        // `has` is the canonical Dict/Set membership idiom in Simple source;
        // rt_contains tag-dispatches on the receiver at runtime (Array/Dict/
        // String; anything else yields 0), so it is safe for untyped receivers.
        "contains_key" | "has_key" | "has" => "rt_contains",
        "ptr"
            if args.is_empty()
                && (matches!(receiver_qual, Some("text" | "String" | "str" | "string"))
                    || (receiver_qual.is_none()
                        && ctx.vreg_types.get(&receiver).copied() == Some(crate::hir::TypeId::STRING))) =>
        {
            "rt_string_data"
        }
        "ptr" | "data_ptr"
            if args.is_empty()
                && matches!(receiver_qual, Some("Array" | "Slice" | "List" | "Tuple" | "array")) =>
        {
            "rt_array_data_ptr"
        }
        _ => return Ok(None),
    };

    if runtime_func == "rt_len" {
        let cp_len = string_cp_len_ref(ctx, builder);
        let tuple_len = tuple_len_ref(ctx, builder);
        return Ok(Some(inline_runtime_len_value(
            builder,
            receiver_val,
            ctx.baremetal,
            ctx.fam_arrays,
            cp_len,
            tuple_len,
        )));
    }

    // Check if runtime function exists; declare on-demand if missing
    let func_id = if let Some(&fid) = ctx.runtime_funcs.get(runtime_func) {
        fid
    } else {
        let call_conv = ctx.module.isa().default_call_conv();
        let mut sig = cranelift_codegen::ir::Signature::new(call_conv);
        for _ in 0..(args.len() + 1) {
            sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
        }
        sig.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
        match ctx
            .module
            .declare_function(runtime_func, cranelift_module::Linkage::Import, &sig)
        {
            Ok(fid) => {
                // The raw name may already identify a local function body.
                // Keep that mapping for its later definition; this call still
                // uses the runtime import's own FuncId.
                ctx.func_ids.or_insert(runtime_func.to_string(), fid);
                fid
            }
            Err(_) => return Ok(None),
        }
    };

    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);

    // Build call arguments: receiver first, then other args.
    // rt_array_push expects (array: RuntimeValue, value: RuntimeValue).
    // Values are already tagged RuntimeValues at this point — the MIR-level
    // BoxInt instruction handles integer tagging when needed. Do NOT
    // defensively re-box here, as that would double-tag values from function
    // calls, loads, and other sources that already return RuntimeValues.
    // Dict access routes through these tag-dispatched runtime fns, which hash the
    // key by its RtCore-tagged value. Bare collection-method args arrive UNBOXED
    // (raw native int) here, whereas the `d[k]` index path passes the key already
    // tagged — so a bare `d.get(k)`/`d.remove(k)` would hash a different key than
    // `d[k] = v` stored and silently miss (~1/4 of int keys: k ≡ 0,1 mod 8). Tag
    // the int key inline to match: rt_value_int(v) == (v << 3) | INT(0), and the
    // INT tag is 0, so a left shift by 3 suffices. Done inline, NOT via
    // wrap_value/rt_box_int, which is not linked into native AOT builds and would
    // `call 0x0`. String/heap keys are left as-is (matched by content at runtime).
    // rt_contains backs `has`/`contains_key`/`in`: for a dict it hash-looks-up
    // the key, so an int key must be tag-boxed to match how `d[k] = v` stored it
    // (otherwise `d.has(1)` misses every int key). Boxing is also correct for
    // Array.contains(int) and String.contains(int_char), whose runtime paths
    // compare against tagged RuntimeValues / call `.is_int()`.
    // `rt_collection_remove` replaced `rt_dict_remove` as the target for the
    // `remove` method name, and it MUST stay in this list. Bare collection-method
    // args arrive UNBOXED (raw native int) here, and `rt_collection_remove` takes
    // its key/index as a tagged `RuntimeValue` — dropping it from this allowlist
    // made `arr.remove(1)` and `arr.remove(2)` return nil while `arr.remove(0)`
    // worked, because the INT tag is 0 and so a raw 0 is indistinguishable from a
    // tagged 0. That "index 0 works, every other index silently fails" signature
    // is the tell for a missing tag on this path.
    // `rt_unwrap_or_value`'s second arg (`default`) is a RuntimeValue return
    // slot exactly like a dict value, and hits the same bare-arg-arrives-
    // UNBOXED-int problem as the dict-key case above: `Result.Err(e).unwrap_or
    // (9)` passed the raw untagged `9` straight through, which the runtime
    // then read back as a heap-pointer tag and printed `<invalid-heap:0x9>`
    // instead of `9`. See
    // doc/08_tracking/bug/native_unwrap_returns_enum_wrapper_instead_of_payload_2026-08-11.md.
    let box_dict_key = matches!(
        runtime_func,
        "rt_index_get" | "rt_get" | "rt_dict_remove" | "rt_collection_remove" | "rt_contains" | "rt_unwrap_or_value"
    );
    let key_is_int_or_bool = matches!(
        ctx.vreg_types.get(args.first().unwrap_or(&receiver)).copied(),
        Some(
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
        )
    );
    let mut call_args = vec![receiver_val];
    for (arg_i, arg) in args.iter().enumerate() {
        let raw = get_vreg_or_default(ctx, builder, arg);
        let val = if runtime_func == "rt_collection_set" {
            super::methods::wrap_value(ctx, builder, *arg, raw)
        } else if box_dict_key && arg_i == 0 && key_is_int_or_bool {
            // `raw << 3` shifts off the upper 3 bits and corrupts any i64
            // outside [-2^60, 2^60 - 1]. An unboxed bool arrives as raw 0/1,
            // colliding with TAG_INT/TAG_HEAP in rt_contains, rt_dict_remove,
            // rt_collection_remove, rt_index_get, rt_get, and
            // rt_unwrap_or_value (where absent returned true for `false`).
            // `wrap_value` emits `rt_value_int`/`rt_value_bool`, matching
            // `rt_collection_set`.
            super::methods::wrap_value(ctx, builder, *arg, raw)
        } else if runtime_func == "rt_unwrap_or_value"
            && arg_i == 0
            && (matches!(builder.func.dfg.value_type(raw), types::F32 | types::F64)
                || matches!(ctx.vreg_types.get(arg).copied(), Some(TypeId::F32 | TypeId::F64)))
        {
            // A float default arrives as a raw f64 (or its i64 bit pattern).
            // Passed unboxed, the absent case handed those raw bits back and the
            // caller decoded them as a tagged int: `-1.0` (0xBFF0..) printed as
            // `-577023702256844800` (== bits >> 3). Box it as a float.
            // See doc/08_tracking/bug/jit_unwrap_or_on_absent_optional_ignores_default_2026-08-17.md.
            let vt = builder.func.dfg.value_type(raw);
            let f = if vt == types::F32 {
                builder.ins().fpromote(types::F64, raw)
            } else if vt == types::I64 {
                builder.ins().bitcast(types::F64, MemFlags::new(), raw)
            } else {
                raw
            };
            call_runtime_1(ctx, builder, "rt_value_float", f)
        } else {
            raw
        };
        if runtime_func == "rt_array_push" && std::env::var("SIMPLE_DEBUG_PUSH").is_ok() {
            let val_ty = builder.func.dfg.value_type(val);
            let val_def = builder.func.dfg.value_def(val);
            let inst_text = match val_def {
                cranelift_codegen::ir::ValueDef::Result(inst, _) => {
                    Some(format!("{}", builder.func.dfg.display_inst(inst)))
                }
                _ => None,
            };
            eprintln!(
                "[DEBUG-PUSH] fn={} arg_vreg={:?} type_hint={:?} clif_ty={:?} value_def={:?} inst={:?}",
                ctx.func.name,
                arg,
                ctx.vreg_types.get(arg).copied(),
                val_ty,
                val_def,
                inst_text
            );
        }
        call_args.push(val);
    }

    if runtime_func == "rt_array_push" && call_args.len() == 2 {
        if let Some(inlined) = super::helpers::emit_inline_array_push(ctx, builder, call_args[0], call_args[1], true) {
            return Ok(Some(inlined));
        }
    }

    super::calls::guard_array_index_before_call(ctx, builder, runtime_func, &call_args);
    let call = adapted_call(builder, func_ref, &call_args);
    let results = builder.inst_results(call);

    // Methods that mutate in-place (clear, reverse, sort) return the receiver.
    // push is special: rt_array_push may return a NEW pointer when the array
    // grows, so we must use the actual return value from the call.
    // NOTE: `rt_array_reverse` / `rt_array_sort` remain listed because they ARE
    // in-place if some caller names them directly. Nothing dispatches the
    // `reverse` or `sort` METHOD to them any more — both now route to the
    // copying `rt_reverse` / `rt_sort`, which must yield their RETURN value,
    // not the receiver.
    let in_place_mutating_no_push = matches!(
        runtime_func,
        "rt_array_clear" | "rt_array_reserve" | "rt_array_reverse" | "rt_array_sort"
    );

    if runtime_func == "rt_array_push" {
        // rt_array_push returns bool (success/failure), NOT a new array pointer.
        // The array is mutated in-place. Return the bool result.
        if results.is_empty() {
            Ok(Some(receiver_val))
        } else {
            let push_result = results[0];
            let result_type = builder.func.dfg.value_type(push_result);
            if result_type != types::I64 {
                Ok(Some(super::helpers::safe_extend_to_i64(builder, push_result)))
            } else {
                Ok(Some(push_result))
            }
        }
    } else if in_place_mutating_no_push {
        Ok(Some(receiver_val))
    } else if results.is_empty() {
        Ok(Some(builder.ins().iconst(types::I64, 0)))
    } else if runtime_func == "rt_array_write_span" || runtime_func == "rt_array_fill_span" {
        // The runtimes return the RAW i64 count (C twin, pure-Simple lowering and
        // the seed runtime agree); `write_span` is typed `Any` here, so the
        // result is consumed as a tagged value. Tag it: `(v << 3) | INT(0)`,
        // exactly `rt_value_int(v)`.
        // doc/08_tracking/bug/native_write_span_return_count_decoded_as_tagged_2026-10-05.md
        let count = super::helpers::safe_extend_to_i64(builder, results[0]);
        Ok(Some(builder.ins().ishl_imm(count, 3)))
    } else {
        let result = results[0];
        // Extend smaller return types (e.g., I8 from rt_contains) to I64
        let result_type = builder.func.dfg.value_type(result);
        if result_type != types::I64 {
            Ok(Some(super::helpers::safe_extend_to_i64(builder, result)))
        } else {
            Ok(Some(result))
        }
    }
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn compile_method_call_virtual<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    receiver: VReg,
    vtable_slot: usize,
    trait_name: Option<&str>,
    param_types: &[TypeId],
    return_type: TypeId,
    args: &[VReg],
) {
    // Duck-typed dispatch sentinel (impl-less trait — no object carries the
    // vtable): print a named diagnostic and trap instead of jumping through
    // field data. Dead sites cost nothing; live ones fail loudly (bug
    // jit_game2d_backend_method_dispatch_sigsegv_2026-07-02).
    if vtable_slot == crate::mir::DUCK_DISPATCH_UNSUPPORTED_SLOT as usize {
        if let Ok((msg_ptr, msg_len)) = create_string_constant(
            ctx,
            builder,
            "runtime error: duck-typed virtual method call (trait has no `impl Trait for ...` in unit; no vtable) — \
             run with SIMPLE_EXECUTION_MODE=interpreter; see bug jit_game2d_backend_method_dispatch_sigsegv_2026-07-02",
        ) {
            call_runtime_2_void(ctx, builder, "rt_eprintln_str", msg_ptr, msg_len);
        }
        crate::codegen::jit_sandbox::emit_raise_before_trap(builder, ctx.func, ctx.module.isa().default_call_conv());
        builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(13));
        // Unreachable continuation: satisfy the SSA builder with a fresh block.
        let cont = builder.create_block();
        builder.switch_to_block(cont);
        builder.seal_block(cont);
        if let Some(d) = dest {
            let nil = builder.ins().iconst(types::I64, 3);
            ctx.vreg_values.insert(*d, nil);
        }
        return;
    }

    let recv_ptr = get_vreg_or_default(ctx, builder, &receiver);
    // The receiver is a tagged heap value (objects are 8-byte aligned; the low
    // 3 bits hold the value tag). Mask the tag off before dereferencing to read
    // the vtable pointer stored at object[0] — the same untag compile_field_get
    // applies. Without this the load reads `object | tag` (off by the tag) and
    // the indirect call jumps to garbage. The tagged `recv_ptr` is still passed
    // as `self` below; methods untag internally on field access.
    let tag_mask = builder.ins().iconst(types::I64, !0x7i64);
    let recv_obj = builder.ins().band(recv_ptr, tag_mask);
    if crate::codegen::xlate_view::is_jit_module::<M>() {
        emit_jit_vtable_receiver_guard(ctx, builder, recv_obj, vtable_slot);
    }
    let vtable_ptr = builder.ins().load(types::I64, MemFlags::new(), recv_obj, 0);
    let vtable_ptr = redirect_to_trait_vtable(ctx, builder, vtable_ptr, trait_name);
    let slot_offset = (vtable_slot as i32) * 8;
    let method_ptr = builder.ins().load(types::I64, MemFlags::new(), vtable_ptr, slot_offset);

    // User functions use the uniform I64 ABI (shared::build_mir_signature).
    // indirect_call_with_result promotes/bitcasts float args into I64 slots,
    // and body.rs decodes the I64 result back to `return_type`.
    let mut sig = Signature::new(ctx.module.isa().default_call_conv());
    sig.params.push(AbiParam::new(types::I64));
    for _ in param_types {
        sig.params.push(AbiParam::new(types::I64));
    }
    if return_type != TypeId::VOID {
        sig.returns.push(AbiParam::new(types::I64));
    }

    let sig_ref = builder.import_signature(sig);

    let mut call_args = vec![recv_ptr];
    for arg in args {
        call_args.push(get_vreg_or_default(ctx, builder, arg));
    }

    indirect_call_with_result(ctx, builder, sig_ref, method_ptr, &call_args, dest);
}

/// JIT-only receiver guard for `MethodCallVirtual`.
///
/// Only a class that declares a trait carries a vtable word at offset 0
/// (`compile_struct_init`). A duck-conforming class (same methods, no `with`)
/// starts with field 0, and a NIL receiver masks to address 0. Jumping through
/// either one SIGSEGVs (bug
/// jit_vtable_call_on_structural_conformer_sigsegv_2026-11-13). Under
/// `JITModule` the unit is the whole program, so every vtable an object can
/// carry is a local data object in `vtable_data_ids`. Compare the receiver's
/// word against that set, and on a miss abort through `rt_method_not_found`
/// (exit 70) instead of calling field data. The guard is not emitted for AOT:
/// there, vtables can live in other objects and the local set is incomplete.
/// On a hit the builder is left in the continuation block.
fn emit_jit_vtable_receiver_guard<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    recv_obj: cranelift_codegen::ir::Value,
    vtable_slot: usize,
) {
    let mut vtables: Vec<cranelift_module::DataId> = ctx.vtable_data_ids.values().copied().collect();
    vtables.sort_unstable();
    vtables.dedup();

    let ok = builder.create_block();
    let miss = builder.create_block();
    let probe = builder.create_block();
    let nonnull = builder.ins().icmp_imm(IntCC::NotEqual, recv_obj, 0);
    builder.ins().brif(nonnull, probe, &[], miss, &[]);

    builder.switch_to_block(probe);
    builder.seal_block(probe);
    let word = builder.ins().load(types::I64, MemFlags::new(), recv_obj, 0);
    for data_id in vtables {
        let global = ctx.module.declare_data_in_func(data_id, builder.func);
        let expected = builder.ins().global_value(types::I64, global);
        let hit = builder.ins().icmp(IntCC::Equal, word, expected);
        let next = builder.create_block();
        builder.ins().brif(hit, ok, &[], next, &[]);
        builder.switch_to_block(next);
        builder.seal_block(next);
    }
    builder.ins().jump(miss, &[]);

    builder.switch_to_block(miss);
    builder.seal_block(miss);
    let type_bytes: &[u8] = b"<receiver without a trait vtable>";
    let method_text = format!("vtable slot {} in {}", vtable_slot, ctx.func.name);
    let not_found = ctx.runtime_funcs.get("rt_method_not_found").copied();
    let type_data = super::helpers::declare_named_bytes(ctx, type_bytes);
    let method_data = super::helpers::declare_named_bytes(ctx, method_text.as_bytes());
    if let (Some(not_found_id), Ok(type_data), Ok(method_data)) = (not_found, type_data, method_data) {
        let type_global = ctx.module.declare_data_in_func(type_data, builder.func);
        let type_ptr = builder.ins().global_value(types::I64, type_global);
        let type_len = builder.ins().iconst(types::I64, type_bytes.len() as i64);
        let method_global = ctx.module.declare_data_in_func(method_data, builder.func);
        let method_ptr = builder.ins().global_value(types::I64, method_global);
        let method_len = builder.ins().iconst(types::I64, method_text.len() as i64);
        let not_found_ref = ctx.module.declare_func_in_func(not_found_id, builder.func);
        adapted_call(builder, not_found_ref, &[type_ptr, type_len, method_ptr, method_len]);
    }
    // rt_method_not_found exits; without it, a trap is still a clean stop
    // compared with jumping through field data.
    crate::codegen::jit_sandbox::emit_raise_before_trap(builder, ctx.func, ctx.module.isa().default_call_conv());
    builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(13));

    builder.switch_to_block(ok);
    builder.seal_block(ok);
}

/// Owner struct name of a `Type_dot_method` / `Type.method` candidate key
/// (`"mod__Type_dot_kind"` -> `"Type"`).
fn candidate_owner_type(key: &str, method: &str) -> Option<String> {
    let dot = format!("_dot_{method}");
    let raw = format!(".{method}");
    let prefix = key
        .strip_suffix(dot.as_str())
        .or_else(|| key.strip_suffix(raw.as_str()))?;
    let owner = prefix.rsplit("__").next().unwrap_or(prefix);
    if owner.is_empty() {
        None
    } else {
        Some(owner.to_string())
    }
}

/// Runtime dispatch for a bare method on an ERASED receiver (`x: Any`, a
/// trait-typed parameter) whose candidates are ambiguous by name.
///
/// A struct that implements a trait carries that trait's vtable pointer at
/// offset 0 (`compile_struct_init`, keyed on `ctx.vtable_data_ids`). That
/// pointer is a per-struct constant address, i.e. a runtime type identity.
/// When EVERY candidate's owner has such a vtable, emit
///
/// ```text
/// vt = load [recv & !7]
/// if vt == &__vtable__A -> A.method(recv, args)
/// if vt == &__vtable__B -> B.method(recv, args)
/// else                  -> rt_method_not_found (aborts, like the interpreter)
/// ```
///
/// This is exactly what the interpreter does by class name, expressed on the
/// JIT's object layout. Nothing is guessed: a receiver of an unlisted type
/// reaches `rt_method_not_found` instead of a silently wrong candidate.
/// Returns `Ok(false)` (emit nothing) when any candidate has no vtable, so
/// the caller's `[CODEGEN-AMBIGUOUS-METHOD]` refusal stays in force.
fn try_emit_vtable_type_switch<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    receiver: VReg,
    args: &[VReg],
    method: &str,
    candidates: &[(String, FuncId)],
) -> InstrResult<bool> {
    let mut arms: Vec<(cranelift_module::DataId, FuncId)> = Vec::new();
    let dbg = std::env::var_os("SIMPLE_DEBUG_METHOD_DISPATCH").is_some();
    if dbg {
        eprintln!(
            "[CODEGEN-VTABLE-SWITCH] in '{}' method '{}' candidates={:?} vtable_owners={:?}",
            ctx.func.name,
            method,
            candidates.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(),
            ctx.vtable_data_ids.keys().collect::<Vec<_>>()
        );
    }
    for (key, func_id) in candidates {
        let Some(owner) = candidate_owner_type(key, method) else {
            return Ok(false);
        };
        let Some(&data_id) = ctx.vtable_data_ids.get(&owner) else {
            return Ok(false);
        };
        if arms.iter().any(|(d, _)| *d == data_id) {
            // Two candidates stamped with the same vtable cannot be told
            // apart at runtime; refuse rather than pick.
            return Ok(false);
        }
        arms.push((data_id, *func_id));
    }
    if arms.is_empty() {
        return Ok(false);
    }
    // The miss arm below calls rt_method_not_found. Runtime functions are
    // declared per MIR-instruction family (common_backend.rs), so refuse the
    // switch -- before emitting any IR -- rather than panicking on a missing
    // map entry; the caller then takes its ordinary dispatch path.
    if !ctx.runtime_funcs.contains_key("rt_method_not_found") {
        return Ok(false);
    }

    let recv = get_vreg_or_default(ctx, builder, &receiver);
    let arg_vals: Vec<cranelift_codegen::ir::Value> =
        args.iter().map(|a| get_vreg_or_default(ctx, builder, a)).collect();

    let untag = builder.ins().iconst(types::I64, !7i64);
    let ptr = builder.ins().band(recv, untag);
    let merge = builder.create_block();
    builder.append_block_param(merge, types::I64);
    let miss = builder.create_block();
    let probe = builder.create_block();
    let nonnull = builder.ins().icmp_imm(IntCC::NotEqual, ptr, 0);
    builder.ins().brif(nonnull, probe, &[], miss, &[]);

    builder.switch_to_block(probe);
    builder.seal_block(probe);
    let vt = builder.ins().load(types::I64, MemFlags::new(), ptr, 0);
    for (data_id, func_id) in &arms {
        let global = ctx.module.declare_data_in_func(*data_id, builder.func);
        let expected = builder.ins().global_value(types::I64, global);
        let hit = builder.ins().icmp(IntCC::Equal, vt, expected);
        let call_block = builder.create_block();
        let next = builder.create_block();
        builder.ins().brif(hit, call_block, &[], next, &[]);

        builder.switch_to_block(call_block);
        builder.seal_block(call_block);
        let func_ref = ctx.module.declare_func_in_func(*func_id, builder.func);
        let sig_ref = builder.func.dfg.ext_funcs[func_ref].signature;
        let sig_params = builder.func.dfg.signatures[sig_ref].params.len();
        let mut call_args = if sig_params == arg_vals.len() {
            vec![]
        } else {
            vec![recv]
        };
        call_args.extend(arg_vals.iter().copied());
        let call_args = super::calls::adapt_args_to_signature(builder, func_ref, call_args);
        let call = adapted_call(builder, func_ref, &call_args);
        let results = builder.inst_results(call).to_vec();
        let result = match results.first() {
            None => builder.ins().iconst(types::I64, 0),
            Some(&r) => {
                let ty = builder.func.dfg.value_type(r);
                if ty == types::I64 {
                    r
                } else if ty == types::F64 {
                    builder.ins().bitcast(types::I64, MemFlags::new(), r)
                } else if ty.is_int() {
                    builder.ins().uextend(types::I64, r)
                } else {
                    r
                }
            }
        };
        builder.ins().jump(merge, &[result]);

        builder.switch_to_block(next);
        builder.seal_block(next);
    }
    // No arm matched: fall into the abort path.
    builder.ins().jump(miss, &[]);

    builder.switch_to_block(miss);
    builder.seal_block(miss);
    let type_bytes = b"<erased receiver>";
    let type_data = super::helpers::declare_named_bytes(ctx, type_bytes)?;
    let type_global = ctx.module.declare_data_in_func(type_data, builder.func);
    let type_ptr = builder.ins().global_value(types::I64, type_global);
    let type_len = builder.ins().iconst(types::I64, type_bytes.len() as i64);
    let method_bytes = method.as_bytes();
    let method_data = super::helpers::declare_named_bytes(ctx, method_bytes)?;
    let method_global = ctx.module.declare_data_in_func(method_data, builder.func);
    let method_ptr = builder.ins().global_value(types::I64, method_global);
    let method_len = builder.ins().iconst(types::I64, method_bytes.len() as i64);
    let not_found_id = ctx.runtime_funcs["rt_method_not_found"];
    let not_found_ref = ctx.module.declare_func_in_func(not_found_id, builder.func);
    let nf = adapted_call(builder, not_found_ref, &[type_ptr, type_len, method_ptr, method_len]);
    let nf_val = builder.inst_results(nf)[0];
    builder.ins().jump(merge, &[nf_val]);

    builder.switch_to_block(merge);
    builder.seal_block(merge);
    let out = builder.block_params(merge)[0];
    if let Some(d) = dest {
        ctx.vreg_values.insert(*d, out);
    }
    if std::env::var_os("SIMPLE_DEBUG_METHOD_DISPATCH").is_some() {
        eprintln!(
            "[CODEGEN-VTABLE-SWITCH] in '{}' bare method '{}' dispatched at runtime over {} vtable arm(s)",
            ctx.func.name,
            method,
            arms.len()
        );
    }
    Ok(true)
}

/// An object's header word holds its FIRST trait impl's vtable. When the call
/// goes through another trait, the struct's table for THAT trait is a
/// different data object; swap the loaded header for it so `vtable_slot`
/// indexes the right table. Traits that are every implementor's header table
/// emit nothing here. Bug seed_jit_second_trait_dispatches_through_first_vtable_2026-12-01.
fn redirect_to_trait_vtable<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    header: cranelift_codegen::ir::Value,
    trait_name: Option<&str>,
) -> cranelift_codegen::ir::Value {
    let Some(pairs) = trait_name.and_then(|t| ctx.vtable_trait_redirects.get(t)) else {
        return header;
    };
    if pairs.is_empty() {
        return header;
    }
    let pairs = pairs.clone();
    let merge = builder.create_block();
    builder.append_block_param(merge, types::I64);
    for (header_table, trait_table) in pairs {
        let header_global = ctx.module.declare_data_in_func(header_table, builder.func);
        let expected = builder.ins().global_value(types::I64, header_global);
        let table_global = ctx.module.declare_data_in_func(trait_table, builder.func);
        let table = builder.ins().global_value(types::I64, table_global);
        let hit = builder.ins().icmp(IntCC::Equal, header, expected);
        let next = builder.create_block();
        builder.ins().brif(hit, merge, &[table], next, &[]);
        builder.switch_to_block(next);
        builder.seal_block(next);
    }
    builder.ins().jump(merge, &[header]);
    builder.switch_to_block(merge);
    builder.seal_block(merge);
    builder.block_params(merge)[0]
}

/// Todo 1124: per function, which f64 boxes its indirect calls may free. A
/// call frees one only when the callee closure's boundary facts allow it:
/// the facts word `rt_closure_boundary_facts` reads back, stamped at creation
/// (`compile_closure_create`) from `crate::mir::LambdaBoundaryFacts`. The
/// facts travel with the closure, so this holds for a closure the function
/// was handed (a parameter, a struct field, a factory's result) as much as
/// for one it created. Disabled for a function without indirect calls or
/// with releases off (the JIT sandbox).
#[derive(Default)]
pub(crate) struct ClosureReleasePlan {
    /// The function's indirect calls may read facts and free boxes.
    pub(crate) enabled: bool,
    /// `BoxFloat` dests defined once and read once, by an `IndirectCall`
    /// later in the same block: a box made for that call alone.
    pub(crate) call_owned_boxes: std::collections::HashSet<VReg>,
    /// `IndirectCall` dests read once, by an `UnboxFloat` later in the same
    /// block.
    pub(crate) unbox_only_results: std::collections::HashSet<VReg>,
    /// Per block: closures created there whose value is only ever called
    /// there (`dead_closures_by_block`), freed with
    /// `rt_closure_release_fresh` after the block's last instruction.
    pub(crate) dead_closures_at_end: std::collections::HashMap<crate::mir::BlockId, Vec<VReg>>,
    /// Every closure of `dead_closures_at_end`.
    pub(crate) dead_closures: std::collections::HashSet<VReg>,
}

pub(crate) fn closure_release_plan(func: &crate::mir::MirFunction) -> ClosureReleasePlan {
    use crate::mir::MirInst;
    use std::collections::HashMap;
    let mut plan = ClosureReleasePlan::default();
    if func.closure_box_releases {
        plan.dead_closures_at_end = dead_closures_by_block(func);
        plan.dead_closures = plan.dead_closures_at_end.values().flatten().copied().collect();
    }
    let has_indirect_call = func
        .blocks
        .iter()
        .any(|block| block.instructions.iter().any(|inst| matches!(inst, MirInst::IndirectCall { .. })));
    if !func.closure_box_releases || !has_indirect_call {
        return plan;
    }
    plan.enabled = true;
    let mut uses: HashMap<VReg, usize> = HashMap::new();
    let mut defs: HashMap<VReg, usize> = HashMap::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            inst.for_each_use(|v| *uses.entry(v).or_insert(0) += 1);
            inst.for_each_def(|v| *defs.entry(v).or_insert(0) += 1);
        }
        for v in block.terminator.uses() {
            *uses.entry(v).or_insert(0) += 1;
        }
    }
    let once = |map: &HashMap<VReg, usize>, v: &VReg| map.get(v).copied() == Some(1);
    for block in &func.blocks {
        let mut boxed_here: std::collections::HashSet<VReg> = std::collections::HashSet::new();
        let mut pending_results: std::collections::HashSet<VReg> = std::collections::HashSet::new();
        for inst in &block.instructions {
            match inst {
                MirInst::BoxFloat { dest, .. } if once(&defs, dest) && once(&uses, dest) => {
                    boxed_here.insert(*dest);
                }
                MirInst::IndirectCall { dest, args, .. } => {
                    for arg in args {
                        if boxed_here.remove(arg) {
                            plan.call_owned_boxes.insert(*arg);
                        }
                    }
                    if let Some(d) = dest {
                        if once(&defs, d) && once(&uses, d) {
                            pending_results.insert(*d);
                        }
                    }
                }
                MirInst::UnboxFloat { value, .. } if pending_results.remove(value) => {
                    plan.unbox_only_results.insert(*value);
                }
                _ => {}
            }
        }
    }
    plan
}

/// Todo 1124: closures that die at the end of the block that created them.
///
/// MIR has no scopes, so "a `val f` in a loop body" is proved, not assumed.
/// A `ClosureCreate { dest: D, func_name: F }` in block B qualifies when its
/// value can only ever be CALLED, in B, after its creation:
/// - D is defined once, and every use of D is in B after the create and is
///   (a) the callee of an `IndirectCall` (not also an argument),
///   (b) the context argument (slot 0, and no other slot) of a direct
///       `Call` of `F` -- the lambda's own body, which reads its captures
///       through it and cannot hand it on, or
///   (c) a `Store` of D into the address of one local slot L;
/// - every `LocalAddr` of L in the whole function is in B after the create,
///   and each such address is used only by `Load`s from it and `Store`s of D
///   into it; within B every `Load` of L comes after a `Store` of D (so it
///   never reads the previous iteration's freed closure), and each loaded
///   value is used, in B, only as in (a) or (b).
/// Anything else -- a copy, a capture by another closure, an argument to any
/// other call, a store into a field, array or global, a return, a use in a
/// terminator or another block -- disqualifies it.
pub(crate) fn dead_closures_by_block(
    func: &crate::mir::MirFunction,
) -> std::collections::HashMap<crate::mir::BlockId, Vec<VReg>> {
    use crate::mir::MirInst;
    use std::collections::HashMap;
    let creates_closure = func
        .blocks
        .iter()
        .any(|block| block.instructions.iter().any(|inst| matches!(inst, MirInst::ClosureCreate { .. })));
    let factory_calls = func.fresh_closure_call_ids.as_ref();
    if !creates_closure && factory_calls.is_none_or(|calls| calls.is_empty()) {
        return HashMap::new();
    }
    const TERMINATOR: usize = usize::MAX;
    let mut defs: HashMap<VReg, usize> = HashMap::new();
    let mut uses: HashMap<VReg, Vec<(usize, usize)>> = HashMap::new();
    let mut addr_local: HashMap<VReg, usize> = HashMap::new();
    let mut local_addrs: HashMap<usize, Vec<(usize, usize, VReg)>> = HashMap::new();
    for (bi, block) in func.blocks.iter().enumerate() {
        for (ii, inst) in block.instructions.iter().enumerate() {
            inst.for_each_def(|v| *defs.entry(v).or_insert(0) += 1);
            inst.for_each_use(|v| uses.entry(v).or_default().push((bi, ii)));
            if let MirInst::LocalAddr { dest, local_index } = inst {
                addr_local.insert(*dest, *local_index);
                local_addrs.entry(*local_index).or_default().push((bi, ii, *dest));
            }
        }
        for v in block.terminator.uses() {
            uses.entry(v).or_default().push((bi, TERMINATOR));
        }
    }
    let once = |v: &VReg| defs.get(v).copied() == Some(1);
    // `inst` uses `v` only to call the closure.
    let calls_only = |inst: &MirInst, v: VReg, func_name: Option<&str>, indexed: bool| match inst {
        MirInst::IndirectCall { callee, args, param_types, return_type, signature_declared, .. } => {
            *callee == v && !args.contains(&v) && (!indexed || (*signature_declared && args.len() == 1
                && param_types.as_slice() == [TypeId::I64] && *return_type == TypeId::I64))
        }
        MirInst::Call { target, args, .. } => {
            Some(target.name()) == func_name && args.first() == Some(&v) && !args[1..].contains(&v)
        }
        // Todo 1124 (b): `Array.reduce`/`fold`/`filter`/`find` are in
        // `RUNTIME_FUNCS` and take `prefer_builtin_first` in
        // `compile_method_call_static`, so codegen always lowers them to
        // `rt_array_reduce` / `rt_array_filter` / `rt_find`, none of which
        // retains the callback closure. A user `Array.*` dispatch never
        // reaches these names.
        MirInst::MethodCallStatic { func_name: m, args, .. } if func_name.is_some() => {
            let cb_pos = match (m.as_str(), args.len()) {
                ("Array.reduce" | "Array.fold", 2) => Some(1),
                ("Array.filter" | "Array.find", 1) => Some(0),
                _ => None,
            };
            cb_pos.is_some_and(|k| args[k] == v && !args[..k].contains(&v) && !args[k + 1..].contains(&v))
        }
        _ => false,
    };
    let mut out: HashMap<crate::mir::BlockId, Vec<VReg>> = HashMap::new();
    for (bi, block) in func.blocks.iter().enumerate() {
        'closure: for (ci, inst) in block.instructions.iter().enumerate() {
            let (dest, func_name) = match inst {
                MirInst::ClosureCreate { dest, func_name, .. } => (dest, Some(func_name.as_str())),
                MirInst::Call { dest: Some(d), .. } if factory_calls.is_some_and(|ids| ids.contains_key(d)) => (d, None),
                _ => continue,
            };
            let d = *dest;
            let indexed = factory_calls.and_then(|ids| ids.get(&d)).is_some_and(|(_, len)| len.is_some());
            if !once(&d) {
                continue;
            }
            let mut slot: Option<usize> = None;
            for &(ub, ui) in uses.get(&d).map(Vec::as_slice).unwrap_or(&[]) {
                if ub != bi || ui == TERMINATOR || ui <= ci {
                    continue 'closure;
                }
                let user = &block.instructions[ui];
                if calls_only(user, d, func_name, indexed) {
                    continue;
                }
                let MirInst::Store { addr, value, .. } = user else {
                    continue 'closure;
                };
                let Some(&local) = addr_local.get(addr) else {
                    continue 'closure;
                };
                if *value != d || *addr == d || slot.is_some_and(|l| l != local) {
                    continue 'closure;
                }
                slot = Some(local);
            }
            if let Some(local) = slot {
                let addrs = &local_addrs[&local];
                let mut addr_set: Vec<VReg> = Vec::new();
                for &(ab, ai, a) in addrs {
                    if ab != bi || ai <= ci || !once(&a) {
                        continue 'closure;
                    }
                    addr_set.push(a);
                }
                // Every use of an address of L: a Store of D, or a Load whose
                // value only calls the closure -- and only after a Store.
                for &a in &addr_set {
                    for &(ub, ui) in uses.get(&a).map(Vec::as_slice).unwrap_or(&[]) {
                        if ub != bi || ui == TERMINATOR {
                            continue 'closure;
                        }
                        match &block.instructions[ui] {
                            MirInst::Store { addr, value, .. } if *addr == a && *value == d => {}
                            MirInst::Load { addr, .. } if *addr == a => {}
                            _ => continue 'closure,
                        }
                    }
                }
                let mut stored = false;
                for inst in &block.instructions[ci + 1..] {
                    match inst {
                        MirInst::Store { addr, .. } if addr_set.contains(addr) => stored = true,
                        MirInst::Load { dest: v, addr, .. } if addr_set.contains(addr) => {
                            if !stored || !once(v) {
                                continue 'closure;
                            }
                            for &(ub, ui) in uses.get(v).map(Vec::as_slice).unwrap_or(&[]) {
                                if ub != bi || ui == TERMINATOR || !calls_only(&block.instructions[ui], *v, func_name, indexed) {
                                    continue 'closure;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            out.entry(block.id).or_default().push(d);
        }
    }
    out
}

/// The callee closure's boundary facts for a call with `nargs` arguments
/// (`rt_closure_boundary_facts`), and the `i8` flag "the facts describe this
/// arity". A closure without facts answers 0, whose arity field never
/// matches, so nothing is freed.
fn closure_boundary_facts<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    closure_ptr: cranelift_codegen::ir::Value,
    nargs: usize,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
    use crate::mir::LambdaBoundaryFacts as Facts;
    let facts = call_runtime_1(ctx, builder, "rt_closure_boundary_facts", closure_ptr);
    let arity = builder.ins().band_imm(facts, Facts::ARITY_MASK);
    let valid = builder.ins().icmp_imm(IntCC::Equal, arity, Facts::arity_field(nargs));
    (facts, valid)
}

/// `valid && (facts & bit) != 0`, as an `i8` flag.
fn facts_flag(
    builder: &mut FunctionBuilder,
    facts: cranelift_codegen::ir::Value,
    valid: cranelift_codegen::ir::Value,
    bit: i64,
) -> cranelift_codegen::ir::Value {
    let masked = builder.ins().band_imm(facts, bit);
    let set = builder.ins().icmp_imm(IntCC::NotEqual, masked, 0);
    builder.ins().band(valid, set)
}

/// `if flag { rt_float_release_fresh(boxed) }`, continuing in a new block.
/// The runtime refuses (answers 0) anything but a registered `HeapFloat`.
pub(crate) fn emit_release_if<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    flag: cranelift_codegen::ir::Value,
    boxed: cranelift_codegen::ir::Value,
) {
    let release = builder.create_block();
    let cont = builder.create_block();
    builder.ins().brif(flag, release, &[], cont, &[]);
    builder.switch_to_block(release);
    builder.seal_block(release);
    call_runtime_1(ctx, builder, "rt_float_release_fresh", boxed);
    builder.ins().jump(cont, &[]);
    builder.switch_to_block(cont);
    builder.seal_block(cont);
}
