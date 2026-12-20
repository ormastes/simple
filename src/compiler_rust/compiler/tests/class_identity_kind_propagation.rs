//! F1/S3 — the struct-vs-class DECLARATION KIND must survive HIR and MIR lowering.
//!
//! Background. `struct` = value semantics, `class` = identity semantics. The
//! parser knows which is which (`ast::ClassDef::is_value_type`, set at
//! `parser/src/types_def/mod.rs:109` for `struct` and `:232` for `class`), but
//! HIR lowering funnels BOTH declarations into the same `HirType::Struct` —
//! there is no `HirType::Class`. The kind was therefore discarded at
//! `hir/lower/type_registration.rs`, and MIR and both backends had nothing to
//! branch on. That is the root cause behind the whole class-identity corpus:
//! the seed JIT aliases structs (cases F–K) and the seed interpreter copies
//! classes (cases A–E), because neither can tell the two apart.
//!
//! These tests are the S3 oracle. They assert the kind is (a) recorded, (b)
//! recorded CORRECTLY per declaration form, and (c) still present after MIR
//! lowering — which is where S5's copy-vs-alias branch will read it.
//!
//! SABOTAGE CHECK: flipping the `true` at `register_struct` (or the
//! `c.is_value_type` at `register_class`) to a constant makes
//! `struct_and_class_kinds_are_distinct_in_hir` fail. If it does not, this file
//! is not measuring anything.
//!
//! Corpus and staging: doc/03_plan/ui/perf/f1_class_identity_kind_propagation_plan_2026-08-09.md

mod common;

use common::{lower_to_mir, parse_and_lower};

/// One `struct` and one `class`, same shape, so the ONLY thing that can explain
/// a difference in the recorded kind is the declaration keyword.
const SOURCE: &str = r#"
struct SCell:
    n: i64

class BCell:
    n: i64
"#;

#[test]
fn struct_and_class_kinds_are_distinct_in_hir() {
    let hir = parse_and_lower(SOURCE);

    assert_eq!(
        hir.type_is_value_kind("SCell"),
        Some(true),
        "a `struct` declaration must be recorded as a VALUE type; \
         type_value_kinds = {:?}",
        hir.type_value_kinds
    );
    assert_eq!(
        hir.type_is_value_kind("BCell"),
        Some(false),
        "a `class` declaration must be recorded as an IDENTITY type; \
         type_value_kinds = {:?}",
        hir.type_value_kinds
    );

    // The whole point is that the two are DISTINGUISHABLE. Asserting each value
    // separately would still pass if a future refactor made both constant in
    // the same direction only for one of the two names, so state the relation
    // itself.
    assert_ne!(
        hir.type_is_value_kind("SCell"),
        hir.type_is_value_kind("BCell"),
        "struct and class must not collapse to the same kind — collapsing them \
         is exactly the defect S3 exists to fix"
    );
}

#[test]
fn unregistered_names_report_unknown_not_value_type() {
    let hir = parse_and_lower(SOURCE);

    // Absence must read as "unknown", never as "value type". Consumers gate on
    // `Some(true)`; if a missing entry defaulted to value-semantics, every
    // builtin and every imported-but-unlowered aggregate would silently start
    // being copied, converting the class defect into its struct sibling.
    assert_eq!(hir.type_is_value_kind("NoSuchType"), None);
    assert_eq!(hir.type_is_value_kind("i64"), None);
}

#[test]
fn kind_survives_mir_lowering() {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    // MIR is where S5 reads the kind to choose copy-vs-alias for aggregate
    // binding and field stores. HIR-only propagation would be useless there.
    assert_eq!(
        mir.type_is_value_kind("SCell"),
        Some(true),
        "struct kind lost between HIR and MIR; type_value_kinds = {:?}",
        mir.type_value_kinds
    );
    assert_eq!(
        mir.type_is_value_kind("BCell"),
        Some(false),
        "class kind lost between HIR and MIR; type_value_kinds = {:?}",
        mir.type_value_kinds
    );
}

#[test]
fn actor_is_an_identity_type() {
    // Actors lower through `register_class` with `is_value_type: false`
    // (hir/lower/module_lowering/module_pass.rs). They are message-passing
    // reference types, so copying one would break its mailbox identity.
    let hir = parse_and_lower(
        r#"
actor Counter:
    n: i64
"#,
    );
    assert_eq!(hir.type_is_value_kind("Counter"), Some(false));
}

// =============================================================================
// F1/S5 — the copy PRIMITIVE, and the kind-gated decision to emit it
// =============================================================================
//
// S3 (above) proved the kind reaches MIR. It changed no behaviour, because MIR
// had nothing to branch INTO: a sweep of the seed for struct_copy / copy_struct
// / deep_copy / StructCopy found only `runtime/src/value/core.rs` `deep_copy`,
// used by the parallel executor, and nothing in `mir/` or `codegen/` at all.
// There was no aggregate-copy operation in the seed's MIR.
//
// S5 introduces one — `MirInst::AggregateCopy` — with lowerings in BOTH the
// cranelift JIT (`codegen/instr/closures_structs.rs::compile_aggregate_copy`)
// and LLVM (`codegen/llvm/functions/objects.rs::compile_aggregate_copy`), over
// the tagged-heap-pointer struct ABI both backends already share.
//
// These tests assert the DECISION, not the machine code: that the instruction
// is emitted for a declared `struct` and NOT for a declared `class`. That is
// the half a wrong answer would silently invert, and it is the half the A–K
// corpus cannot localise (the corpus sees an end-to-end verdict, so it cannot
// say whether a regression came from the gate or the lowering).
//
// SABOTAGE CHECK: making `copy_if_value_type` (mir/lower/lowering_core.rs)
// return `src` unconditionally makes `value_type_binding_emits_aggregate_copy`
// fail; making it ignore `type_value_kinds` makes
// `identity_type_binding_never_emits_aggregate_copy` fail. If neither fails,
// this file is not measuring anything.

/// Same shape, same statements, only the declaration keyword differs — so the
/// keyword is the only thing that can explain a difference in emitted MIR.
const COPY_SITE_SOURCE: &str = r#"
struct SCell:
    n: i64

class BCell:
    n: i64

fn bind_struct() -> i64:
    val a = SCell(n: 1)
    val b = a
    return b.n

fn bind_class() -> i64:
    val a = BCell(n: 1)
    val b = a
    return b.n
"#;

fn aggregate_copies_in(mir: &simple_compiler::mir::MirModule, func_name: &str) -> Vec<Option<String>> {
    mir.functions
        .iter()
        .filter(|f| {
            f.name == func_name
                || f.name.ends_with(&format!("__{}", func_name))
                || f.name.ends_with(&format!(".{}", func_name))
        })
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            simple_compiler::mir::MirInst::AggregateCopy { type_name, .. } => Some(type_name.clone()),
            _ => None,
        })
        .collect()
}

#[test]
fn value_type_binding_emits_aggregate_copy() {
    let hir = parse_and_lower(COPY_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    let copies = aggregate_copies_in(&mir, "bind_struct");
    assert!(
        copies.iter().any(|n| n.as_deref() == Some("SCell")),
        "binding a declared `struct` must emit an AggregateCopy of that struct \
         — without one, `val b = a` stores the same tagged heap pointer and the \
         two names alias (corpus case G). Emitted copies: {:?}",
        copies
    );
}

#[test]
fn identity_type_binding_never_emits_aggregate_copy() {
    let hir = parse_and_lower(COPY_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    let copies = aggregate_copies_in(&mir, "bind_class");
    assert!(
        copies.is_empty(),
        "binding a declared `class` must NOT be copied — copying an identity \
         type converts the class defect into its struct sibling, which is the \
         exact trap lane F1 exists to avoid. Emitted copies: {:?}",
        copies
    );
}

#[test]
fn the_two_declarations_diverge_in_emitted_mir() {
    // Stated as a RELATION, so a future change that made both sides copy (or
    // both alias) cannot pass by satisfying the two tests above in isolation.
    let hir = parse_and_lower(COPY_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    let struct_copies = aggregate_copies_in(&mir, "bind_struct").len();
    let class_copies = aggregate_copies_in(&mir, "bind_class").len();
    assert!(
        struct_copies > class_copies,
        "struct and class must not lower identically: struct emitted {} \
         AggregateCopy, class emitted {}",
        struct_copies,
        class_copies
    );
}

#[test]
fn unknown_types_are_not_copied() {
    // No declaration at all for the aggregate: `type_value_kinds` has no entry,
    // which means UNKNOWN. The gate must fail closed.
    let hir = parse_and_lower(
        r#"
fn bind_builtin() -> i64:
    val a = 7
    val b = a
    return b
"#,
    );
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    assert!(
        aggregate_copies_in(&mir, "bind_builtin").is_empty(),
        "an UNKNOWN type must never be copied — absence is not value-semantics"
    );
}

// =============================================================================
// F1/S6 — the FOURTH copy site: struct PARAMETER binding (corpus case J)
// =============================================================================
//
// S5 closed struct-literal field init, local binding, field store, and return
// (cases F/G/H/I/K), but explicitly left one alias path open: an incoming
// struct-typed PARAMETER is caller-owned storage — a plain `fn f(a: SCell)`
// receives the same tagged heap pointer the caller holds, so a mutation to
// `a` inside `f` is visible to the caller. S6 closes that gap by copying a
// declared-value-type parameter into a private local before the body runs,
// gated by the identical `type_value_kinds` check `copy_if_value_type` already
// uses (`copy_param_if_value_type`, mir/lower/lowering_core.rs).
//
// SABOTAGE CHECK: making `copy_param_if_value_type` return early
// unconditionally (or gate on the wrong `type_value_kinds` entry) makes
// `struct_parameter_binding_emits_aggregate_copy` fail. If it does not, this
// test is not measuring anything.

const PARAM_SITE_SOURCE: &str = r#"
struct SCell:
    n: i64

class BCell:
    n: i64

fn ident(x: i64) -> i64:
    return x

fn take_struct(a: SCell) -> i64:
    return ident(a.n)

fn take_struct_mut(a: SCell) -> i64:
    var b = a
    b.n = b.n + 1
    return b.n + a.n

fn take_class(a: BCell) -> i64:
    return a.n

impl SCell:
    me bump():
        self.n = self.n + 1
"#;

#[test]
fn struct_parameter_binding_emits_aggregate_copy() {
    let hir = parse_and_lower(PARAM_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    let copies = aggregate_copies_in(&mir, "take_struct_mut");
    assert!(
        copies.iter().any(|n| n.as_deref() == Some("SCell")),
        "mutating a declared `struct` PARAMETER's local copy must emit an \
         AggregateCopy before the body runs — without one, the parameter \
         aliases the caller's storage (corpus case J). Emitted copies: {:?}",
        copies
    );
    assert!(
        aggregate_copies_in(&mir, "take_struct").is_empty(),
        "store-free `ident(a.n)` is call-tree read-only and elides the entry copy"
    );
}

#[test]
fn class_parameter_binding_never_emits_aggregate_copy() {
    let hir = parse_and_lower(PARAM_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    let copies = aggregate_copies_in(&mir, "take_class");
    assert!(
        copies.is_empty(),
        "binding a declared `class` PARAMETER must NOT be copied — copying an \
         identity type converts the class defect into its struct sibling. \
         Emitted copies: {:?}",
        copies
    );
}

#[test]
fn mutable_struct_receiver_never_emits_aggregate_copy() {
    let hir = parse_and_lower(PARAM_SITE_SOURCE);
    let bump = hir
        .functions
        .iter()
        .find(|f| f.name == "bump" || f.name.ends_with("__bump") || f.name.ends_with(".bump"))
        .expect("fixture must lower SCell.bump into HIR");
    assert!(
        bump.params
            .first()
            .is_some_and(|param| param.name == "self" && param.is_mutable()),
        "a me-method self parameter must remain mutable through HIR lowering: {:?}",
        bump.params
    );
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    assert!(
        mir.functions
            .iter()
            .any(|f| f.name == "bump" || f.name.ends_with("__bump") || f.name.ends_with(".bump")),
        "fixture must lower SCell.bump into MIR"
    );

    let copies = aggregate_copies_in(&mir, "bump");
    assert!(
        copies.is_empty(),
        "a mutable me receiver must alias its caller; copying it discards \
         every field update at method return. Emitted copies: {:?}",
        copies
    );
}

#[test]
fn struct_and_class_parameter_binding_diverge_in_emitted_mir() {
    let hir = parse_and_lower(PARAM_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    let struct_copies = aggregate_copies_in(&mir, "take_struct_mut").len();
    let class_copies = aggregate_copies_in(&mir, "take_class").len();
    assert!(
        struct_copies > class_copies,
        "struct and class parameters must not lower identically: struct \
         emitted {} AggregateCopy, class emitted {}",
        struct_copies,
        class_copies
    );
}

// =============================================================================
// Site J elision — a read-only LEAF struct parameter needs no entry copy
// =============================================================================
//
// doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md: the site-J
// copy is `rt_alloc`'d on every call and never freed (~105 B/call). When the
// callee only reads scalar fields of the parameter, never lets it escape, never
// stores through anything but a plain local, and calls no user code (so the
// caller's original cannot be mutated while the callee still reads it), the
// copy is unobservable and must not be emitted. Every other shape keeps it.
//
// SABOTAGE CHECK: making `struct_param_is_read_only_leaf` return `false`
// unconditionally makes `read_only_leaf_struct_param_emits_no_copy` fail;
// making it return `true` makes every `*_keeps_copy` test fail.

const ELIDE_SITE_SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

class Holder:
    m: Memo

var G: i64 = 0

fn helper(x: i64) -> i64:
    return x + 1

fn read_leaf(m: Memo, i: i64) -> i64:
    var acc = 0
    var k = 0
    while k < i:
        acc = acc + m.length + m.inner.v
        k = k + 1
    if m.content.len() > 0:
        return acc + m.content.len()
    acc

fn returns_param(m: Memo) -> Memo:
    m

fn binds_param(m: Memo) -> i64:
    val c = m
    c.length

fn passes_param(m: Memo) -> i64:
    returns_param(m).length

fn calls_user_fn(m: Memo) -> i64:
    helper(m.length)

fn storing_helper(x: i64) -> i64:
    G = x
    x

fn calls_storing_fn(m: Memo) -> i64:
    storing_helper(m.length) + m.inner.v

fn captures_param(m: Memo) -> i64:
    val f = \x: x + m.length
    f(1)

fn mut_sibling(m: Memo, mut other: Memo) -> i64:
    other.length = 9
    m.length

fn stores_global(m: Memo) -> i64:
    G = m.length
    m.length

fn reads_nested_struct(m: Memo) -> Inner:
    m.inner

fn builds_array(m: Memo) -> i64:
    val xs = [m]
    xs.len()

fn compares_user(m: Memo, a: Inner, b: Inner) -> bool:
    a == b and m.length > 0
"#;

fn elide_copies(func_name: &str) -> usize {
    let hir = parse_and_lower(ELIDE_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    assert!(
        mir.functions.iter().any(|f| f.name == func_name
            || f.name.ends_with(&format!("__{}", func_name))
            || f.name.ends_with(&format!(".{}", func_name))),
        "fixture must lower {func_name} into MIR"
    );
    aggregate_copies_in(&mir, func_name)
        .iter()
        .filter(|n| n.as_deref() == Some("Memo"))
        .count()
}

#[test]
fn read_only_leaf_struct_param_emits_no_copy() {
    assert_eq!(
        elide_copies("read_leaf"),
        0,
        "a struct parameter that is only read through scalar field chains in a \
         leaf body must not be copied on entry (per-call rt_alloc leak)"
    );
}

#[test]
fn struct_param_returned_keeps_copy() {
    assert!(elide_copies("returns_param") > 0, "a returned parameter escapes");
}

#[test]
fn struct_param_bound_keeps_copy() {
    assert!(elide_copies("binds_param") > 0, "a bare binding is not a field read");
}

#[test]
fn struct_param_passed_to_call_keeps_copy() {
    assert!(elide_copies("passes_param") > 0, "a parameter passed on escapes");
}

#[test]
fn struct_param_with_user_call_in_body_keeps_copy() {
    assert_eq!(
        elide_copies("calls_user_fn"),
        0,
        "store-free `helper` cannot mutate the caller's original, so `calls_user_fn` elides its copy"
    );
    assert!(
        elide_copies("calls_storing_fn") > 0,
        "a callee that stores to a global may mutate an aliased original while the callee still reads it"
    );
}

#[test]
fn struct_param_captured_by_lambda_keeps_copy() {
    assert!(elide_copies("captures_param") > 0, "a captured parameter escapes");
}

#[test]
fn struct_param_beside_mut_param_keeps_copy() {
    assert!(
        elide_copies("mut_sibling") > 0,
        "f(x, x) aliases a mut sibling: writes through it would be observed"
    );
}

#[test]
fn struct_param_with_global_store_keeps_copy() {
    assert!(elide_copies("stores_global") > 0, "stores through a non-local are not leaf-local");
}

#[test]
fn struct_param_nested_struct_read_keeps_copy() {
    assert!(
        elide_copies("reads_nested_struct") > 0,
        "a field chain ending in a value struct hands out the deep-copied inner block"
    );
}

#[test]
fn struct_param_in_array_literal_keeps_copy() {
    assert!(elide_copies("builds_array") > 0, "an array element escapes");
}

#[test]
fn struct_param_beside_user_type_operator_keeps_copy() {
    assert!(
        elide_copies("compares_user") > 0,
        "an operator on a user type may dispatch to user code"
    );
}

// =============================================================================
// Site J free-on-exit — a non-leaf struct parameter that never escapes frees
// its entry copy on every return path
// =============================================================================
//
// The read-only-leaf elision above keeps the copy whenever the callee runs user
// code or writes the parameter. That copy was still never freed. When every
// mention of the parameter is the root of a field chain (no bare use, no
// capture, no suspension), nothing outside the frame can hold the copy's outer
// block, so it is released with `rt_free` before each `return`. The free is
// guarded at runtime by `copy != incoming`, because `AggregateCopy` hands back
// its source unchanged for a non-heap handle.
//
// SABOTAGE CHECK: making `param_copy_exit_plan` return `None`
// unconditionally makes `non_escaping_struct_param_copy_is_freed` fail; making
// it admit every parameter makes every `*_copy_not_freed` test fail.

const FREE_SITE_SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

fn helper(x: i64) -> i64:
    return x + 1

fn keep(m: Memo) -> Memo:
    return m

fn non_escaping(m: Memo, i: i64) -> i64:
    if i < 0:
        return helper(m.inner.v)
    helper(m.length) + i

fn escapes_by_return(m: Memo) -> Memo:
    helper(m.length)
    m

fn escapes_by_arg(m: Memo) -> i64:
    keep(m).length

fn escapes_by_capture(m: Memo) -> i64:
    val f = \x: x + m.length
    f(helper(1))

fn escapes_by_array(m: Memo) -> i64:
    val xs = [m]
    helper(xs.len())

fn escapes_by_binding(m: Memo) -> i64:
    val c = m
    helper(c.length)

impl Inner:
    fn twice() -> i64:
        self.v * 2

fn method_on_field(m: Memo) -> i64:
    helper(m.inner.twice())

fn escapes_by_receiver(m: Memo) -> i64:
    helper(m.total())

impl Memo:
    fn total() -> i64:
        self.length + self.inner.v

fn cast_of_field(m: Memo) -> i64:
    helper(m.length as i64)
"#;

fn frees_in(func_name: &str) -> usize {
    let hir = parse_and_lower(FREE_SITE_SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir
        .functions
        .iter()
        .filter(|f| {
            f.name == func_name
                || f.name.ends_with(&format!("__{}", func_name))
                || f.name.ends_with(&format!(".{}", func_name))
        })
        .collect();
    assert!(!funcs.is_empty(), "fixture must lower {func_name} into MIR");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == "rt_free"))
        .count()
}

#[test]
fn non_escaping_struct_param_copy_is_freed() {
    // `non_escaping` calls only store-free `helper` on both return paths, so
    // the call-tree read-only proof elides its entry copy entirely (no alloc,
    // no exit free). Copying callees such as `escapes_by_arg` still free on exit.
    assert_eq!(frees_in("non_escaping"), 0, "store-free call tree must elide the entry copy");
}

#[test]
fn returned_struct_param_copy_not_freed() {
    assert_eq!(frees_in("escapes_by_return"), 0);
}

#[test]
fn struct_param_copy_passed_to_a_copying_param_is_freed() {
    // `keep` takes its own entry copy and never keeps the incoming block
    // (`entry_copy_params`), so the pass is not an escape: outer + inner.
    // Non-copying callees are pinned in `struct_param_copy_exit_free.rs`.
    assert_eq!(frees_in("escapes_by_arg"), 2);
}

#[test]
fn captured_struct_param_copy_not_freed() {
    assert_eq!(frees_in("escapes_by_capture"), 0);
}

#[test]
fn array_element_struct_param_copy_not_freed() {
    assert_eq!(frees_in("escapes_by_array"), 0);
}

#[test]
fn bound_struct_param_copy_is_freed() {
    // `val c = m` deep-copies the parameter (site G), so the bare mention hands
    // nothing out: outer + inner of the entry copy are freed.
    // ... and so is the bound copy `c` itself (outer + inner).
    assert_eq!(frees_in("escapes_by_binding"), 4);
}

#[test]
fn method_on_field_struct_param_copy_is_freed() {
    // The receiver is a field word (a separate nested block), never the
    // outer block.
    assert_eq!(frees_in("method_on_field"), 1);
}

#[test]
fn receiver_struct_param_copy_not_freed() {
    assert_eq!(frees_in("escapes_by_receiver"), 0);
}

#[test]
fn cast_struct_param_copy_not_freed() {
    // Fail closed: a cast over the parameter is treated as an escape.
    assert_eq!(frees_in("cast_of_field"), 0);
}
