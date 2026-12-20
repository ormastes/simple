//! Compilability analysis for hybrid execution.
//!
//! This module determines which parts of a program can be compiled to native
//! code versus which parts require interpreter fallback. It walks the AST
//! and identifies features that the codegen cannot yet handle.

use std::collections::{HashMap, HashSet};

use simple_parser::ast::{BinOp, Block, Expr, FunctionDef, MatchArm, Node, Pattern, Type, UnaryOp};

use crate::value::{ACTOR_BUILTINS, BLOCKING_BUILTINS, GENERATOR_BUILTINS};

/// Reason why a construct requires interpreter fallback
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FallbackReason {
    /// Dynamic type operations (reflection, type checking at runtime)
    DynamicTypes,
    /// Collection operations requiring runtime support
    CollectionOps,
    /// List/dict comprehension. HIR lowering has no comprehension form (the
    /// lenient lane turns it into `nil`), so only the interpreter evaluates it.
    Comprehension,
    /// Block-local `enum` declared inside a function or block body. HIR
    /// hoists at most one flat enum to module scope (`nested_def_hoist.rs`)
    /// and drops shadowing declarations, so block-local enum statics silently
    /// hit the wrong enum on the JIT lane.
    BlockLocalEnum,
    /// Array/tuple/dict literals
    CollectionLiteral,
    /// String operations (beyond simple constants)
    StringOps,
    /// GC allocation in nogc context
    GcInNogcContext,
    /// Blocking operations in async context
    BlockingInAsync,
    /// Actor/concurrency primitives
    ActorOps,
    /// User-defined macros
    UserMacros,
    /// Pattern matching
    PatternMatch,
    /// Lambda/closure expressions
    Closure,
    /// Class/struct instantiation
    ObjectConstruction,
    /// Method calls on objects
    MethodCall,
    /// Field access on dynamic objects
    FieldAccess,
    /// Generator/yield expressions
    Generator,
    /// Async/await expressions
    AsyncAwait,
    /// Decorator application
    Decorators,
    /// Try operator (?)
    TryOperator,
    /// With statements
    WithStatement,
    /// Context blocks
    ContextBlock,
    /// Extern functions not in known safe list
    UnknownExtern(String),
    /// Feature not yet implemented in codegen
    NotYetImplemented(String),
}

/// Which execution lane `analyze_module`/`analyze_function` is classifying for.
///
/// The classifier's job is to flag constructs that would otherwise get
/// rewritten to `MirInst::InterpCall` (see `mir::apply_hybrid_transform`) and
/// decide whether that rewrite is *safe* for the target the AST is being
/// compiled for:
///
/// - `HybridJit`: the compiled code runs inside a host process that has a
///   live interpreter bridge (`bin/simple run`, in-process JIT, dynload —
///   see `codegen/instr/core.rs` `compile_interp_call` and
///   `runtime/src/value/sffi/interpreter_bridge.rs`). `InterpCall` resolves
///   there, so it is fine to keep flagging constructs conservatively.
/// - `AotNative`: the compiled code is linked into a standalone native
///   binary (`compile --native`) with **no embedded interpreter**.
///   `InterpCall` unconditionally returns NIL there (exit code 3, missing
///   program body — see
///   doc/08_tracking/bug/native_aot_missing_program_body_exit3_2026-07-19.md),
///   so only constructs that genuinely lack native codegen may be flagged.
///   Constructs proven to lower to ordinary native calls (e.g. `Expr::FString`
///   interpolation, which lowers to `rt_value_to_string`/`rt_value_format_string`
///   + `rt_string_concat` — plain runtime calls handled by both the Cranelift
///   and LLVM backends, see `codegen/instr/collections.rs::compile_fstring_format`
///   and `codegen/llvm/functions.rs` `MirInst::FStringFormat`) must NOT be
///   flagged in this mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilabilityMode {
    /// Conservative: flag every construct without a fully-verified native
    /// path, because falling back to `InterpCall` is safe (interpreter is
    /// embedded in the host process).
    HybridJit,
    /// Permissive: only flag constructs with NO native codegen at all,
    /// because `InterpCall` silently no-ops (NIL) in a standalone binary.
    AotNative,
}

/// Compilability status for a function or expression
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompilabilityStatus {
    /// Can be fully compiled to native code
    Compilable,
    /// Requires interpreter fallback
    RequiresInterpreter(Vec<FallbackReason>),
}

impl CompilabilityStatus {
    /// Check if this is compilable
    pub fn is_compilable(&self) -> bool {
        matches!(self, CompilabilityStatus::Compilable)
    }

    /// Get the fallback reasons (empty if compilable)
    pub fn reasons(&self) -> &[FallbackReason] {
        match self {
            CompilabilityStatus::Compilable => &[],
            CompilabilityStatus::RequiresInterpreter(reasons) => reasons,
        }
    }

    /// Merge with another status (union of reasons)
    pub fn merge(&mut self, other: CompilabilityStatus) {
        match (self, other) {
            (CompilabilityStatus::Compilable, CompilabilityStatus::Compilable) => {}
            (status @ CompilabilityStatus::Compilable, CompilabilityStatus::RequiresInterpreter(reasons)) => {
                *status = CompilabilityStatus::RequiresInterpreter(reasons);
            }
            (CompilabilityStatus::RequiresInterpreter(existing), CompilabilityStatus::RequiresInterpreter(new)) => {
                for reason in new {
                    if !existing.contains(&reason) {
                        existing.push(reason);
                    }
                }
            }
            (CompilabilityStatus::RequiresInterpreter(_), CompilabilityStatus::Compilable) => {}
        }
    }
}

/// Analyzes a module to determine compilability of each function
pub fn analyze_module(items: &[Node], mode: CompilabilityMode) -> HashMap<String, CompilabilityStatus> {
    let mut results = HashMap::new();

    for item in items {
        match item {
            Node::Function(f) => {
                let status = analyze_function(f, mode);
                results.insert(f.name.clone(), status);
            }
            // Methods declared inside a `class`/`struct` body are functions too and
            // are compiled by the same backend, so they must be classified here as
            // well; a top-level function of the same name always wins.
            Node::Class(c) => {
                for m in &c.methods {
                    let status = analyze_function(m, mode);
                    results.entry(m.name.clone()).or_insert(status);
                }
            }
            _ => {}
        }
    }

    results
}

/// First function or method in `items` whose body declares a block-local
/// `enum`, which HIR/JIT cannot block-scope (`FallbackReason::BlockLocalEnum`).
pub fn first_block_local_enum_fn(items: &[Node]) -> Option<String> {
    for item in items {
        match item {
            Node::Function(f) => {
                if analyze_function(f, CompilabilityMode::HybridJit)
                    .reasons()
                    .contains(&FallbackReason::BlockLocalEnum)
                {
                    return Some(f.name.clone());
                }
            }
            Node::Class(c) => {
                for m in &c.methods {
                    if analyze_function(m, CompilabilityMode::HybridJit)
                        .reasons()
                        .contains(&FallbackReason::BlockLocalEnum)
                    {
                        return Some(format!("{}.{}", c.name, m.name));
                    }
                }
            }
            Node::Struct(s) => {
                for m in &s.methods {
                    if analyze_function(m, CompilabilityMode::HybridJit)
                        .reasons()
                        .contains(&FallbackReason::BlockLocalEnum)
                    {
                        return Some(format!("{}.{}", s.name, m.name));
                    }
                }
            }
            Node::Impl(i) => {
                for m in &i.methods {
                    if analyze_function(m, CompilabilityMode::HybridJit)
                        .reasons()
                        .contains(&FallbackReason::BlockLocalEnum)
                    {
                        return Some(m.name.clone());
                    }
                }
            }
            Node::Enum(e) => {
                for m in &e.methods {
                    if analyze_function(m, CompilabilityMode::HybridJit)
                        .reasons()
                        .contains(&FallbackReason::BlockLocalEnum)
                    {
                        return Some(format!("{}.{}", e.name, m.name));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// Names of functions/externs whose declared return type marshals to a boxed
/// heap `RuntimeValue` (tuple or text) that must stay boxed when the call is
/// routed through the interpreter bridge (`InterpCall`). Unboxing such a value
/// to a raw i64 strips its NaN-box tag and corrupts downstream `rt_tuple_get` /
/// `rt_string_*` reads (e.g. `val (status, body, err) = rt_http_request(...)`
/// under default JIT). Consumed by the hybrid transform; see
/// `compile_interp_call` in codegen/instr/core.rs.
pub fn boxed_return_functions(items: &[Node]) -> HashSet<String> {
    let mut names = HashSet::new();
    for item in items {
        // `extern fn` declarations (the SFFI runtime calls routed through the
        // interpreter bridge) parse as `Node::Extern`, not `Node::Function`.
        let (name, ret) = match item {
            Node::Function(f) => (&f.name, &f.return_type),
            Node::Extern(e) => (&e.name, &e.return_type),
            _ => continue,
        };
        if let Some(ret) = ret {
            if return_type_keeps_boxed(ret) {
                names.insert(name.clone());
                if let Node::Function(f) = item {
                    if let Some(target) = crate::hir::lower::module_lowering::ast_extern_runtime_target(f) {
                        names.insert(target);
                    }
                }
            }
        }
    }
    names
}

/// Whether a return type must stay boxed across the interpreter bridge.
///
/// Conservative on purpose: only unambiguous heap composites — tuples, `text`
/// and arrays — are flipped to boxed. Named/handle types stay unboxed (some
/// externs return a raw i64 handle typed as a named struct, and boxing those
/// would regress them); scalars and floats keep their historical raw-i64 unbox
/// (f64 remains a separate, pre-existing gap). An optional inherits the ABI of
/// its inner value: `text?` must retain a boxed `Some(text)`, while `i64?`
/// keeps the historical scalar representation. `Option<T>` and `Result<T, E>`
/// are boxed enum handles at the ABI boundary regardless of payload type; all
/// other generic/named handles retain their historical raw-i64 behavior.
///
/// `Type::Array` was the missing arm behind
/// `doc/08_tracking/bug/jit_rt_tls13_sha256_returns_empty_2026-08-05.md`:
/// `extern fn rt_tls13_sha256(data: [u8]) -> [u8]` has no native `T`-linkage
/// symbol (it is an interpreter-table-only extern), so the hybrid transform
/// rewrote every call to it into `InterpCall`. With `boxed_result == false`,
/// `compile_interp_call` applied `rt_value_raw_i64` to the marshalled heap
/// array, stripping its tag — the caller then read `len() == 0` for EVERY
/// input, silently, at exit 0, on the default engine of `bin/simple run`.
/// The interpreter bridge already marshals `Value::Array` into a real runtime
/// array (`runtime_bridge.rs::values_to_runtime_array`), so the boxed handle
/// is exactly what compiled `rt_len`/index reads expect.
fn return_type_keeps_boxed(ty: &Type) -> bool {
    match ty {
        Type::Tuple(_) => true,
        // `[u8]`, `[i64]`, `[u8; 32]` — every array spelling parses to
        // `Type::Array`, and all of them marshal to a heap runtime array.
        Type::Array { .. } => true,
        Type::Simple(name) => matches!(
            name.as_str(),
            "text" | "str" | "string" | "String" | "Str" | "Dict" | "Map" | "Set" | "List" | "Option" | "Result"
        ),
        Type::Generic { name, .. } => {
            matches!(name.as_str(), "Option" | "Result" | "Dict" | "Map" | "Set" | "List")
        }
        Type::Optional(inner) => return_type_keeps_boxed(inner),
        Type::Capability { inner, .. } => return_type_keeps_boxed(inner),
        _ => false,
    }
}

/// Analyze a single function for compilability
pub fn analyze_function(f: &FunctionDef, mode: CompilabilityMode) -> CompilabilityStatus {
    if is_known_compilable_green_thread_helper(&f.name) {
        return CompilabilityStatus::Compilable;
    }

    let mut reasons = Vec::new();

    // Check for runtime decorators (compiler-directive/metadata decorators are
    // handled at compile time and never require interpreter fallback).
    if f.decorators.iter().any(|dec| {
        !matches!(&dec.name, Expr::Identifier(name) if crate::decorator_apply::is_directive_decorator(name))
    }) {
        reasons.push(FallbackReason::Decorators);
    }

    // Effect annotations are capability/verification metadata. They do not by
    // themselves require interpreter fallback; concrete unsupported constructs
    // such as `await`, `yield`, or blocking builtin calls add reasons below.

    // Analyze the function body
    analyze_block(&f.body, &mut reasons, mode);

    if reasons.is_empty() {
        CompilabilityStatus::Compilable
    } else {
        CompilabilityStatus::RequiresInterpreter(reasons)
    }
}

/// Stage 1 of native `match` support: is every arm a payload-free-or-simply-
/// bound enum variant test (or a wildcard)?
///
/// Such a match is lowered by HIR into a `rt_enum_discriminant` call plus an
/// `Eq` / `Terminator::If` chain — every one of which native isel already
/// emits — so flagging it as interpreter-only is a stale over-approximation.
/// A `case ... if cond:` guard adds nothing but a plain boolean `And` onto
/// that same condition (`lower_match_guard` in
/// `hir/lower/stmt_lowering.rs`), so it does not change this analysis; the
/// guard expression itself is still walked by `analyze_expr` at both match
/// call sites so a guard containing an unsupported construct (a closure, GC
/// allocation, etc.) is still caught on its own merits.
///
/// Deliberately NOT accepted here (see
/// `doc/03_plan/compiler/native_pattern_match_staging.md`):
///
/// * `Pattern::Identifier` / `MutIdentifier` / `MoveIdentifier` — a bare
///   identifier in `case` position is an **irrefutable binding**, not a variant
///   test. Accepting it would make the native lane inherit that defect.
/// * `Or` / `Range` / `Typed` / `Rest` / `Literal` sub-patterns anywhere in a
///   payload, and `Struct`/`Tuple`/`Array` at the top level (not inside an
///   enum payload) — no verified native lowering yet.
/// Match shapes with a verified native lowering (AotNative only).
fn is_native_match(arms: &[MatchArm]) -> bool {
    is_native_payload_free_enum_match(arms) || is_native_int_literal_match(arms)
}

/// Every arm an integer literal (`case 3:`) or the wildcard, with at least one
/// literal. Both HIR match lowerings turn a non-nil `Pattern::Literal` into a
/// plain `subject == literal` compare feeding a `Terminator::If` chain
/// (`hir/lower/stmt_lowering.rs`, `hir/lower/expr/control.rs`), which native
/// codegen already emits. String/nil/float literals stay out of scope.
fn is_native_int_literal_match(arms: &[MatchArm]) -> bool {
    let mut saw_literal = false;
    for arm in arms {
        match &arm.pattern {
            Pattern::Literal(lit) if matches!(**lit, Expr::Integer(_) | Expr::TypedInteger(_, _)) => {
                saw_literal = true;
            }
            Pattern::Wildcard => {}
            _ => return false,
        }
    }
    saw_literal
}

fn is_native_payload_free_enum_match(arms: &[MatchArm]) -> bool {
    let mut saw_variant = false;
    for arm in arms {
        match &arm.pattern {
            Pattern::Enum { payload, .. } => {
                // `Color.Red` (None) and `Color.Red()` (empty) are payload-free.
                // A payload of plain `Identifier`/`MutIdentifier`/`Wildcard`
                // sub-patterns (the common `Ok(v)` / `Err(msg)` shape), or of
                // `Tuple`/`Array`/`Struct` sub-patterns that themselves bottom
                // out in only those same leaves (`Circle((r, g))`,
                // `Dot(Point { x: a, y: b })`), is also native-compilable: HIR
                // lowering already emits `EnumPayload` extraction plus nested
                // `bind_sequence`/`bind_struct_fields` binder emission for
                // these (`hir/lower/stmt_lowering.rs`), and native codegen
                // already implements the underlying MIR ops end-to-end
                // (`MirInst::EnumPayload` in `codegen/instr/enum_union.rs`,
                // tuple/array element loads and struct field loads in
                // `codegen/instr/closures_structs.rs`). Anything that bottoms
                // out in something other than a plain binding (a literal
                // payload test, an `Or`/`Range` sub-pattern, ...) stays out of
                // scope for this pass — see
                // doc/08_tracking/bug/native_match_enum_payload_binding_2026-08-11.md.
                if let Some(payload_patterns) = payload {
                    for p in payload_patterns {
                        if !is_native_safe_binding_pattern(p) {
                            return false;
                        }
                    }
                }
                saw_variant = true;
            }
            Pattern::Wildcard => {}
            _ => return false,
        }
    }
    saw_variant
}

/// Is `pattern` a pure-binding pattern (never a refutable test) whose native
/// lowering is verified end-to-end? Bare `Identifier`/`MutIdentifier`/
/// `Wildcard` always qualify; `Tuple`/`Array`/`Struct` qualify only when every
/// element/field they contain also qualifies, recursively — this is exactly
/// the shape exercised by
/// `test/fixtures/native_match_enum_payload/{nested_repro,nested_struct_repro}.spl`.
fn is_native_safe_binding_pattern(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Identifier(_) | Pattern::MutIdentifier(_) | Pattern::Wildcard => true,
        Pattern::Tuple(elements) | Pattern::Array(elements) => elements.iter().all(is_native_safe_binding_pattern),
        Pattern::Struct { fields, .. } => fields.iter().all(|(_, p)| is_native_safe_binding_pattern(p)),
        _ => false,
    }
}

/// Analyze a block of statements (Block contains Vec<Node>)
fn analyze_block(block: &Block, reasons: &mut Vec<FallbackReason>, mode: CompilabilityMode) {
    for node in &block.statements {
        analyze_node(node, reasons, mode);
    }
}

/// Analyze a single AST node (statement or definition)
fn analyze_node(node: &Node, reasons: &mut Vec<FallbackReason>, mode: CompilabilityMode) {
    match node {
        Node::Expression(expr) => {
            analyze_expr(expr, reasons, mode);
        }
        Node::Let(let_stmt) => {
            if let Some(expr) = &let_stmt.value {
                analyze_expr(expr, reasons, mode);
            }
        }
        Node::Const(const_stmt) => {
            analyze_expr(&const_stmt.value, reasons, mode);
        }
        Node::Assignment(assign) => {
            analyze_expr(&assign.target, reasons, mode);
            analyze_expr(&assign.value, reasons, mode);
        }
        Node::Return(ret) => {
            if let Some(expr) = &ret.value {
                analyze_expr(expr, reasons, mode);
            }
        }
        Node::If(if_stmt) => {
            analyze_expr(&if_stmt.condition, reasons, mode);
            analyze_block(&if_stmt.then_block, reasons, mode);
            for (_pattern, cond, block) in &if_stmt.elif_branches {
                analyze_expr(cond, reasons, mode);
                analyze_block(block, reasons, mode);
            }
            if let Some(else_block) = &if_stmt.else_block {
                analyze_block(else_block, reasons, mode);
            }
        }
        Node::While(while_stmt) => {
            analyze_expr(&while_stmt.condition, reasons, mode);
            analyze_block(&while_stmt.body, reasons, mode);
        }
        Node::For(for_stmt) => {
            analyze_expr(&for_stmt.iterable, reasons, mode);
            analyze_block(&for_stmt.body, reasons, mode);
        }
        Node::Loop(loop_stmt) => {
            analyze_block(&loop_stmt.body, reasons, mode);
        }
        Node::Break(_) | Node::Continue(_) => {}
        Node::Match(match_stmt) => {
            analyze_expr(&match_stmt.subject, reasons, mode);
            // Arm bodies were previously never walked: the blanket
            // `PatternMatch` reason made it moot. Now that a match can be
            // accepted natively, their contents must be analyzed too.
            for arm in &match_stmt.arms {
                if let Some(guard) = &arm.guard {
                    analyze_expr(guard, reasons, mode);
                }
                analyze_block(&arm.body, reasons, mode);
            }
            if !(mode == CompilabilityMode::AotNative && is_native_match(&match_stmt.arms)) {
                add_reason(reasons, FallbackReason::PatternMatch);
            }
        }
        Node::With(with_stmt) => {
            analyze_expr(&with_stmt.resource, reasons, mode);
            analyze_block(&with_stmt.body, reasons, mode);
            add_reason(reasons, FallbackReason::WithStatement);
        }
        Node::Context(ctx_stmt) => {
            analyze_expr(&ctx_stmt.context, reasons, mode);
            analyze_block(&ctx_stmt.body, reasons, mode);
            add_reason(reasons, FallbackReason::ContextBlock);
        }
        Node::Function(f) => {
            // A nested function definition is lowered as a local closure
            // binding (`hir/lower/stmt_lowering.rs`, `Node::Function`), so it is
            // the same construct as the `Expr::Lambda` arm below -- which is
            // deliberately NOT flagged, for the reason stated in its comment:
            // closures lower through MIR `ClosureCreate` and a blanket fallback
            // here "prevents valid native code from being emitted at all".
            //
            // Flagging every nested fn was correct while lowering dropped them.
            // It no longer is, and the inconsistency was measurable: a capturing
            // lambda compiled to standalone SMF while the byte-equivalent nested
            // fn was refused with `outer: [Closure]`.
            //
            // The body still decides on its own merits -- an interpreter-only
            // construct INSIDE the nested fn must still flag the enclosing
            // function, or it would be admitted to an artifact that cannot fall
            // back to an interpreter.
            analyze_block(&f.body, reasons, mode);

            // Self-recursion is the one shape lowering still leaves on the
            // interpreter path: HIR closures have no letrec, so the fn's own
            // name is unbound inside the converted body. On the JIT lane that
            // costs a module drop; in a standalone artifact there is nothing to
            // drop TO, so it must stay flagged. Same predicate as the lowering
            // guard, computed with the same scope-aware collector.
            let mut bound: Vec<String> = Vec::new();
            let mut free_reads = HashSet::new();
            crate::hir::lower::expr::control::collect_identifiers_function(f, &mut bound, &mut free_reads);
            if free_reads.contains(&f.name) {
                add_reason(reasons, FallbackReason::Closure);
            }
        }
        Node::Enum(e) => {
            if mode != CompilabilityMode::AotNative || !e.methods.is_empty() {
                add_reason(reasons, FallbackReason::BlockLocalEnum);
            }
        }
        // Definitions in blocks are not typical, skip for now
        _ => {}
    }
}

/// Analyze an expression
fn analyze_expr(expr: &Expr, reasons: &mut Vec<FallbackReason>, mode: CompilabilityMode) {
    match expr {
        // Compilable literals
        Expr::Integer(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Nil => {}

        // Typed literals
        Expr::TypedInteger(_, _) | Expr::TypedFloat(_, _) | Expr::TypedString(_, _) => {}

        // String literals are compilable, but string operations may not be
        Expr::String(_) => {}

        // Symbols need runtime support
        Expr::Symbol(_) => {
            add_reason(reasons, FallbackReason::NotYetImplemented("symbol".into()));
        }

        // Variables are compilable
        Expr::Identifier(_) => {}

        // Binary operations - mostly compilable except membership test
        Expr::Binary { op, left, right } => {
            analyze_expr(left, reasons, mode);
            analyze_expr(right, reasons, mode);
            if op == &BinOp::In {
                add_reason(reasons, FallbackReason::CollectionOps);
            }
        }

        // Unary operations - mostly compilable except ref operations
        Expr::Unary { op, operand } => {
            analyze_expr(operand, reasons, mode);
            match op {
                UnaryOp::Ref | UnaryOp::RefMut | UnaryOp::Deref => {
                    add_reason(reasons, FallbackReason::NotYetImplemented("ref".into()));
                }
                _ => {}
            }
        }

        // Function calls - may be compilable depending on the callee
        Expr::Call { callee, args, .. } => {
            analyze_expr(callee, reasons, mode);
            let compiled_closure_arg = matches!(
                callee.as_ref(),
                Expr::Identifier(name)
                    if matches!(
                        name.as_str(),
                        "multicore_green_spawn" | "task_spawn" | "thread_spawn"
                    )
            );
            for arg in args {
                if compiled_closure_arg {
                    analyze_expr_as_compiled_closure_arg(&arg.value, reasons, mode);
                } else {
                    analyze_expr(&arg.value, reasons, mode);
                }
            }
            // Check if it's a known compilable builtin
            if let Expr::Identifier(name) = callee.as_ref() {
                if is_blocking_builtin(name) {
                    add_reason(reasons, FallbackReason::AsyncAwait);
                }
                // Actor operations: spawn, send, recv are compilable
                // Only join and reply need interpreter fallback
                if is_non_compilable_actor_builtin(name) {
                    add_reason(reasons, FallbackReason::ActorOps);
                }
                if is_generator_builtin(name) {
                    add_reason(reasons, FallbackReason::Generator);
                }
            }
        }

        // Method calls now lower through MIR static/virtual call forms and the
        // current native path already handles the reduced helper/object cases
        // used by green-thread and multicore-green probes. Keep walking the
        // receiver/args for unsupported nested constructs, but do not blanket-
        // fallback just because the syntax is `value.method(...)`.
        Expr::MethodCall { receiver, args, .. } => {
            analyze_expr(receiver, reasons, mode);
            for arg in args {
                analyze_expr(&arg.value, reasons, mode);
            }
        }

        // Typed field access lowers directly to MIR FieldGet. Keep walking the
        // receiver for nested unsupported constructs, but do not force
        // interpreter fallback just because a field is read.
        Expr::FieldAccess { receiver, .. } => {
            analyze_expr(receiver, reasons, mode);
        }

        // Indexed access now lowers through MIR `rt_array_get` / `rt_index_get`
        // and can stay on the native path. Keep walking nested operands for any
        // genuinely unsupported constructs, but do not force fallback just
        // because an element is indexed out of a collection.
        Expr::Index { receiver, index } => {
            analyze_expr(receiver, reasons, mode);
            analyze_expr(index, reasons, mode);
        }

        // Tuple index access: tuple.0, tuple.1
        Expr::TupleIndex { receiver, .. } => {
            analyze_expr(receiver, reasons, mode);
            // Tuple index with literal index is compilable if receiver is
        }

        // `recv[a:b:c]` lowers to the ordinary runtime call `rt_slice`
        // (`hir/lower/expr/collections.rs::lower_slice`), which has a native
        // runtime spec (`codegen/runtime_sffi.rs`) in both backends. Standalone
        // artifacts must not refuse it; HybridJit keeps its conservative flag.
        Expr::Slice {
            receiver,
            start,
            end,
            step,
        } => {
            analyze_expr(receiver, reasons, mode);
            if let Some(s) = start {
                analyze_expr(s, reasons, mode);
            }
            if let Some(e) = end {
                analyze_expr(e, reasons, mode);
            }
            if let Some(st) = step {
                analyze_expr(st, reasons, mode);
            }
            if mode != CompilabilityMode::AotNative {
                add_reason(reasons, FallbackReason::CollectionOps);
            }
        }

        // Array/tuple literals lower to MIR ArrayLit/TupleLit and stay on the
        // native path. Keep walking nested expressions for unsupported
        // constructs, but do not force hybrid fallback just because a helper
        // constructs an array or tuple.
        Expr::Array(items) => {
            for item in items {
                analyze_expr(item, reasons, mode);
            }
        }

        Expr::Tuple(items) => {
            for item in items {
                analyze_expr(item, reasons, mode);
            }
        }

        Expr::VecLiteral(items) => {
            for item in items {
                analyze_expr(item, reasons, mode);
            }
            add_reason(reasons, FallbackReason::CollectionLiteral);
        }

        // Dict literals lower to MIR Call sequences (rt_dict_new + rt_index_set)
        // and stay on the native path, same as Array/Tuple above. Forcing a
        // hybrid-interpreter fallback here (as a leftover from before the
        // Array/Tuple fix) routes the *caller's* call to any Dict-returning
        // function through InterpCall. InterpCall's return handling only
        // special-cases scalar/f64/rt_-or-spl_-prefixed externs and the
        // tuple/text `boxed_result` allowlist (see `return_type_keeps_boxed`
        // in this file and `compile_interp_call` in codegen/instr/core.rs);
        // a plain user function returning a generic/composite type like Dict
        // falls through to "keep boxed", leaving the interpreter's boxed
        // RuntimeValue wrapper in the destination vreg instead of the native
        // tagged Dict handle. Downstream native Dict method calls then read
        // the wrong representation, corrupting len()/contains_key()/indexing
        // (see doc/08_tracking/bug/s59_cranelift_dict_return_abi_root_cause_2026-07-17.md).
        // Keep walking nested expressions for unsupported constructs, but do
        // not force hybrid fallback just because a helper constructs a dict.
        Expr::Dict(entries) => {
            for (key, value) in entries {
                analyze_expr(key, reasons, mode);
                analyze_expr(value, reasons, mode);
            }
        }

        // Range needs collection runtime
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                analyze_expr(s, reasons, mode);
            }
            if let Some(e) = end {
                analyze_expr(e, reasons, mode);
            }
        }

        // Closures lower through MIR ClosureCreate and current native codegen
        // handles direct closure values. Capture codegen may still have narrower
        // runtime bugs, but blanket hybrid fallback here prevents valid native
        // code from being emitted at all.
        Expr::Lambda { body, .. } => {
            analyze_expr(body, reasons, mode);
        }

        // If expressions are compilable
        Expr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            analyze_expr(condition, reasons, mode);
            analyze_expr(then_branch, reasons, mode);
            if let Some(else_e) = else_branch {
                analyze_expr(else_e, reasons, mode);
            }
        }

        // Match expressions
        Expr::Match { subject, arms } => {
            analyze_expr(subject, reasons, mode);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    analyze_expr(guard, reasons, mode);
                }
                analyze_block(&arm.body, reasons, mode);
            }
            if !(mode == CompilabilityMode::AotNative && is_native_match(arms)) {
                add_reason(reasons, FallbackReason::PatternMatch);
            }
        }

        // Struct/class initialization lowers to MIR StructInit and is part of
        // the current native surface.
        Expr::StructInit { fields, spread, .. } => {
            for (_, value) in fields {
                analyze_expr(value, reasons, mode);
            }
            if let Some(spread_expr) = spread {
                analyze_expr(spread_expr, reasons, mode);
            }
        }

        // New/pointer operations
        Expr::New { expr, .. } => {
            analyze_expr(expr, reasons, mode);
            add_reason(reasons, FallbackReason::NotYetImplemented("new".into()));
        }

        // Spawn expression
        Expr::Spawn(inner) => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::ActorOps);
        }

        // Await expressions
        Expr::Await(inner) => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::AsyncAwait);
        }

        // Yield expressions
        Expr::Yield(value) => {
            if let Some(v) = value {
                analyze_expr(v, reasons, mode);
            }
            add_reason(reasons, FallbackReason::Generator);
        }

        // Try operator. `expr?` lowers to an enum-discriminant test plus an
        // early `return` of the error (`hir/lower/expr/control.rs::lower_try`)
        // -- plain runtime calls and branches with native codegen, the same
        // shape `?? return` (UnwrapOrReturn below) was admitted for.
        Expr::Try(inner) => {
            analyze_expr(inner, reasons, mode);
            if mode != CompilabilityMode::AotNative {
                add_reason(reasons, FallbackReason::TryOperator);
            }
        }

        // Force unwrap operator
        Expr::ForceUnwrap(inner) => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::TryOperator);
        }

        // Existence check operator
        Expr::ExistsCheck(inner) => {
            analyze_expr(inner, reasons, mode);
            // ExistsCheck requires runtime type inspection
            add_reason(reasons, FallbackReason::TryOperator);
        }

        // Macro invocations
        Expr::MacroInvocation { .. } => {
            add_reason(reasons, FallbackReason::UserMacros);
        }

        // F-strings: every plain double-quoted string literal parses as an
        // FString. A pure-literal FString (only `Literal` parts, no `{expr}`
        // interpolation) is just a string constant — it lowers to a single
        // `ConstString` and the native backend compiles it directly, so it must
        // NOT force interpreter fallback.
        //
        // Genuine interpolation (an `Expr`/`ExprWithFormat` part) lowers to
        // `rt_value_to_string`/`rt_value_format_string` + `rt_string_concat`
        // calls (`hir/lower/expr/literals.rs::lower_fstring`), which are
        // ordinary runtime calls with real Cranelift AND LLVM codegen
        // (`codegen/instr/collections.rs::compile_fstring_format`,
        // `codegen/llvm/functions.rs` `MirInst::FStringFormat` case) — there is
        // no native-codegen gap here. In `AotNative` mode (no embedded
        // interpreter — see `CompilabilityMode`) this must NOT force interpreter
        // fallback, since `InterpCall` would silently resolve to NIL instead
        // (doc/08_tracking/bug/native_aot_missing_program_body_exit3_2026-07-19.md).
        // `HybridJit` mode keeps flagging it conservatively, matching prior
        // behavior for the in-process/`run` lane.
        Expr::FString { parts, .. } => {
            let mut has_interpolation = false;
            for part in parts {
                match part {
                    simple_parser::ast::FStringPart::Expr(e)
                    | simple_parser::ast::FStringPart::ExprWithFormat(e, _) => {
                        has_interpolation = true;
                        analyze_expr(e, reasons, mode);
                    }
                    _ => {}
                }
            }
            if has_interpolation && mode != CompilabilityMode::AotNative {
                add_reason(reasons, FallbackReason::StringOps);
            }
        }

        // i18n strings - need runtime locale lookup
        Expr::I18nString { .. } => {
            add_reason(reasons, FallbackReason::NotYetImplemented("i18n string".into()));
        }

        Expr::I18nTemplate { parts, args, .. } => {
            for part in parts {
                match part {
                    simple_parser::ast::FStringPart::Expr(e)
                    | simple_parser::ast::FStringPart::ExprWithFormat(e, _) => {
                        analyze_expr(e, reasons, mode);
                    }
                    _ => {}
                }
            }
            for (_, value) in args {
                analyze_expr(value, reasons, mode);
            }
            add_reason(reasons, FallbackReason::NotYetImplemented("i18n template".into()));
        }

        Expr::I18nRef(_) => {
            add_reason(reasons, FallbackReason::NotYetImplemented("i18n reference".into()));
        }

        // Comprehensions need collection and iterator runtime
        Expr::ListComprehension {
            expr,
            iterable,
            condition,
            ..
        } => {
            analyze_expr(expr, reasons, mode);
            analyze_expr(iterable, reasons, mode);
            if let Some(cond) = condition {
                analyze_expr(cond, reasons, mode);
            }
            // List comprehensions are desugared to an array-building loop in HIR
            // (`lower_list_comprehension`), so they no longer force a fallback.
            add_reason(reasons, FallbackReason::CollectionOps);
        }

        Expr::DictComprehension {
            key,
            value,
            iterable,
            condition,
            ..
        } => {
            analyze_expr(key, reasons, mode);
            analyze_expr(value, reasons, mode);
            analyze_expr(iterable, reasons, mode);
            if let Some(cond) = condition {
                analyze_expr(cond, reasons, mode);
            }
            // Dict comprehensions are desugared to a dict-building loop in HIR
            // (`lower_dict_comprehension`), so they no longer force a fallback.
            add_reason(reasons, FallbackReason::CollectionOps);
        }

        // Path expressions now lower through HIR/MIR and should not force
        // blanket interpreter fallback on their own.
        Expr::Path(_) => {}

        // Spread operator
        Expr::Spread(inner) => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::CollectionOps);
        }

        Expr::StructSpread(inner) => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::CollectionOps);
        }

        Expr::DictSpread(inner) => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::CollectionOps);
        }

        // Functional update
        Expr::FunctionalUpdate { target, args, .. } => {
            analyze_expr(target, reasons, mode);
            for arg in args {
                analyze_expr(&arg.value, reasons, mode);
            }
            add_reason(reasons, FallbackReason::MethodCall);
        }

        // Contract expressions - not yet implemented
        Expr::ContractResult => {
            add_reason(reasons, FallbackReason::NotYetImplemented("contract result".into()));
        }
        Expr::ContractOld(inner) => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::NotYetImplemented("contract old()".into()));
        }
        Expr::Forall { range, predicate, .. } => {
            analyze_expr(range, reasons, mode);
            analyze_expr(predicate, reasons, mode);
            add_reason(
                reasons,
                FallbackReason::NotYetImplemented("forall quantifier (verification only)".into()),
            );
        }
        Expr::Exists { range, predicate, .. } => {
            analyze_expr(range, reasons, mode);
            analyze_expr(predicate, reasons, mode);
            add_reason(
                reasons,
                FallbackReason::NotYetImplemented("exists quantifier (verification only)".into()),
            );
        }

        // DoBlock - a sequence of statements (used for BDD DSL colon-blocks)
        Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => {
            for node in nodes {
                analyze_node(node, reasons, mode);
            }
        }

        // Cast expression: expr as Type
        Expr::Cast { expr: inner, .. } => {
            analyze_expr(inner, reasons, mode);
        }

        // Simple Math: Grid and Tensor literals (#1920-#1929)
        // These require PyTorch runtime and will be lowered to torch.tensor() calls
        Expr::GridLiteral { rows, .. } => {
            for row in rows {
                for cell in row {
                    analyze_expr(cell.as_ref(), reasons, mode);
                }
            }
            add_reason(
                reasons,
                FallbackReason::NotYetImplemented("grid literal (requires PyTorch)".into()),
            );
        }
        Expr::TensorLiteral { .. } => {
            // Tensor literals are complex and require PyTorch runtime
            add_reason(
                reasons,
                FallbackReason::NotYetImplemented("tensor literal (requires PyTorch)".into()),
            );
        }

        // Custom block expressions: m{...}, sh{...}, sql{...}, re{...}, etc.
        // These require block-specific runtime handlers
        Expr::BlockExpr { kind, .. } => {
            add_reason(reasons, FallbackReason::NotYetImplemented(format!("{} block", kind)));
        }

        // Go statement (concurrency)
        Expr::Go { args, body, .. } => {
            for arg in args {
                analyze_expr(arg, reasons, mode);
            }
            analyze_expr(body, reasons, mode);
            // Go expressions are now fully implemented via HIR lowering
        }

        // Array repeat: [value; count]. Lowers to an array literal or the
        // runtime fill `rt_array_repeat` (`lower_array_repeat`), both native.
        Expr::ArrayRepeat { value, count } => {
            analyze_expr(value, reasons, mode);
            analyze_expr(count, reasons, mode);
            if mode != CompilabilityMode::AotNative {
                add_reason(reasons, FallbackReason::CollectionLiteral);
            }
        }
        Expr::GenericInst { expr, .. } => {
            analyze_expr(expr, reasons, mode);
        }

        // Safe unwrap operators - require Option/Result runtime handling
        Expr::UnwrapOr { expr: inner, default } => {
            analyze_expr(inner, reasons, mode);
            analyze_expr(default, reasons, mode);
            add_reason(reasons, FallbackReason::TryOperator);
        }
        Expr::UnwrapElse {
            expr: inner,
            fallback_fn,
        } => {
            analyze_expr(inner, reasons, mode);
            analyze_expr(fallback_fn, reasons, mode);
            add_reason(reasons, FallbackReason::TryOperator);
        }
        Expr::UnwrapOrReturn { expr: inner, default } => {
            analyze_expr(inner, reasons, mode);
            analyze_expr(default, reasons, mode);
            if mode != CompilabilityMode::AotNative {
                add_reason(reasons, FallbackReason::TryOperator);
            }
        }

        // Safe cast operators - require type checking at runtime
        Expr::CastOr {
            expr: inner, default, ..
        } => {
            analyze_expr(inner, reasons, mode);
            analyze_expr(default, reasons, mode);
            add_reason(reasons, FallbackReason::TryOperator);
        }
        Expr::CastElse {
            expr: inner,
            fallback_fn,
            ..
        } => {
            analyze_expr(inner, reasons, mode);
            analyze_expr(fallback_fn, reasons, mode);
            add_reason(reasons, FallbackReason::TryOperator);
        }
        Expr::CastOrReturn { expr: inner, .. } => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::TryOperator);
        }

        // Null coalescing: expr ?? default. Lowers to a presence test and a
        // branch (`hir/lower/expr/control.rs::lower_coalesce`), no interpreter.
        Expr::Coalesce { expr: inner, default } => {
            analyze_expr(inner, reasons, mode);
            analyze_expr(default, reasons, mode);
            if mode != CompilabilityMode::AotNative {
                add_reason(reasons, FallbackReason::TryOperator);
            }
        }

        // Optional chaining: expr?.field or expr?.method(args)
        Expr::OptionalChain { expr: inner, .. } => {
            analyze_expr(inner, reasons, mode);
            add_reason(reasons, FallbackReason::FieldAccess);
        }
        Expr::OptionalMethodCall { receiver, args, .. } => {
            analyze_expr(receiver, reasons, mode);
            for arg in args {
                analyze_expr(&arg.value, reasons, mode);
            }
            add_reason(reasons, FallbackReason::MethodCall);
        }

        // Atom literals (backtick symbols)
        Expr::Atom(_) => {
            add_reason(reasons, FallbackReason::NotYetImplemented("atom literal".into()));
        }

        // Catch-all for new expression kinds
        _ => {
            add_reason(reasons, FallbackReason::NotYetImplemented("expr (unknown)".into()));
        }
    }
}

fn analyze_expr_as_compiled_closure_arg(expr: &Expr, reasons: &mut Vec<FallbackReason>, mode: CompilabilityMode) {
    if let Expr::Lambda { body, .. } = expr {
        analyze_expr(body, reasons, mode);
    } else {
        analyze_expr(expr, reasons, mode);
    }
}

/// Add a reason if not already present
fn add_reason(reasons: &mut Vec<FallbackReason>, reason: FallbackReason) {
    if !reasons.contains(&reason) {
        reasons.push(reason);
    }
}

/// Check if a builtin is blocking (can't be used in async)
fn is_blocking_builtin(name: &str) -> bool {
    BLOCKING_BUILTINS.contains(&name)
}

/// Check if a builtin is an actor operation
fn is_actor_builtin(name: &str) -> bool {
    ACTOR_BUILTINS.contains(&name)
}

/// Check if an actor builtin requires interpreter fallback
/// All actor operations (spawn, send, recv, join, reply) are now compilable
fn is_non_compilable_actor_builtin(_name: &str) -> bool {
    false
}

/// Check if a builtin is a generator operation
fn is_generator_builtin(name: &str) -> bool {
    GENERATOR_BUILTINS.contains(&name)
}

fn is_known_compilable_green_thread_helper(name: &str) -> bool {
    matches!(
        name,
        "green_spawn"
            | "green_spawn_value"
            | "green_ready_count"
            | "green_run_one"
            | "green_run_all"
            | "cooperative_green_spawn"
            | "cooperative_green_spawn_value"
            | "cooperative_green_ready_count"
            | "cooperative_green_run_one"
            | "cooperative_green_run_all"
    )
}

/// Get the set of currently compilable builtins
pub fn compilable_builtins() -> HashSet<&'static str> {
    let mut builtins = HashSet::new();
    // Currently compilable: basic arithmetic, comparisons, control flow
    // These are handled directly by codegen without runtime calls
    builtins.insert("print"); // Will need runtime eventually
    builtins.insert("println");
    builtins
}

/// Check if a function is likely to be side-effect free and small enough to inline
pub fn is_inlinable(_f: &FunctionDef) -> bool {
    // For now, no inlining - this could be expanded later
    false
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use simple_parser::Parser;

    fn parse_and_analyze(source: &str) -> HashMap<String, CompilabilityStatus> {
        let mut parser = Parser::new(source);
        let module = parser.parse().unwrap();
        analyze_module(&module.items, CompilabilityMode::HybridJit)
    }

    fn parse_and_analyze_aot(source: &str) -> HashMap<String, CompilabilityStatus> {
        let mut parser = Parser::new(source);
        let module = parser.parse().unwrap();
        analyze_module(&module.items, CompilabilityMode::AotNative)
    }

    #[test]
    fn test_simple_function_compilable() {
        let results = parse_and_analyze("fn add(a: i64, b: i64) -> i64:\n    return a + b\n");
        assert!(results.get("add").unwrap().is_compilable());
    }

    #[test]
    fn test_function_with_array_compilable() {
        let results = parse_and_analyze("fn make_array():\n    return [1, 2, 3]\n");
        let status = results.get("make_array").unwrap();
        assert!(
            status.is_compilable(),
            "array literal helper should compile natively, got {:?}",
            status.reasons()
        );
    }

    /// Regression test for
    /// `doc/08_tracking/bug/jit_rt_tls13_sha256_returns_empty_2026-08-05.md`.
    ///
    /// `rt_tls13_sha256` has no native `T`-linkage symbol (it exists only in
    /// the interpreter's extern table), so the hybrid transform rewrites every
    /// call to it into `InterpCall`. `return_type_keeps_boxed` had no
    /// `Type::Array` arm, so `boxed_result` was false and
    /// `compile_interp_call` unboxed the marshalled heap array with
    /// `rt_value_raw_i64` — the caller then read a 0-length digest for EVERY
    /// input under the Cranelift JIT, silently, at exit 0.
    ///
    /// This asserts the classification directly. The end-to-end guard that
    /// scores real FIPS 180-4 digests under each NAMED engine is
    /// `test/01_unit/bugs/jit_tls13_sha256_fips_kat_spec.spl`.
    #[test]
    fn array_returning_extern_keeps_its_interp_call_result_boxed() {
        let source = "extern fn rt_tls13_sha256(data: [u8]) -> [u8]\n\
                      extern fn rt_text_lines(s: text) -> [text]\n\
                      extern fn rt_scalar_handle(s: text) -> i64\n";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse extern declarations");
        let boxed = boxed_return_functions(&module.items);

        assert!(
            boxed.contains("rt_tls13_sha256"),
            "an extern returning `[u8]` must keep its InterpCall result boxed; \
             unboxing it to a raw i64 strips the array tag and yields len 0. \
             boxed set was {:?}",
            boxed
        );
        assert!(
            boxed.contains("rt_text_lines"),
            "`[text]` is the same array shape as `[u8]`; boxed set was {:?}",
            boxed
        );
        assert!(
            !boxed.contains("rt_scalar_handle"),
            "a scalar-returning extern must keep its historical raw-i64 unbox; \
             boxed set was {:?}",
            boxed
        );
    }

    #[test]
    fn optional_text_return_keeps_its_interp_call_result_boxed() {
        let source = "fn read_line() -> text?:\n    return nil\n\
                      fn maybe_number() -> i64?:\n    return nil\n";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse optional return declarations");
        let boxed = boxed_return_functions(&module.items);

        assert!(
            boxed.contains("read_line"),
            "`text?` may carry a heap string and must remain boxed across InterpCall"
        );
        assert!(
            !boxed.contains("maybe_number"),
            "`i64?` retains the scalar/nil runtime representation"
        );
    }

    #[test]
    fn generic_option_and_result_extern_returns_keep_their_enum_handles_boxed() {
        let source = "extern fn maybe_text() -> Option<text>\n\
                      extern fn maybe_i64() -> Option<i64>\n\
                      extern fn maybe_nested() -> Option<Result<text, i64>>\n\
                      extern fn result_value() -> Result<Option<text>, text>\n\
                      extern fn generic_handle() -> Box<text>\n\
                      extern fn class_handle() -> Socket\n";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse generic extern declarations");
        let boxed = boxed_return_functions(&module.items);

        assert!(boxed.contains("maybe_text"));
        assert!(boxed.contains("maybe_i64"), "Option<i64> is an enum handle, not a raw scalar");
        assert!(boxed.contains("maybe_nested"));
        assert!(boxed.contains("result_value"));
        assert!(!boxed.contains("generic_handle"));
        assert!(!boxed.contains("class_handle"));
    }

    // Regression test for the seed cranelift Dict-return ABI miscompile
    // (doc/08_tracking/bug/s59_cranelift_dict_return_abi_root_cause_2026-07-17.md,
    // doc/08_tracking/bug/seed_native_cranelift_dict_return_abi_2026-07-17.md).
    //
    // Before the fix, `Expr::Dict` unconditionally added
    // `FallbackReason::CollectionLiteral`, marking any function containing a
    // Dict literal as non-compilable — even though Dict literals lower to
    // ordinary MIR `Call` sequences (rt_dict_new + rt_index_set) and compile
    // natively just like Array/Tuple literals (which were already exempted
    // from this same fallback reason in the same match statement). That
    // misclassification forced every *caller* of a Dict-returning function
    // through `InterpCall`, whose return-value handling only special-cases
    // scalar/f64/rt_-or-spl_-prefixed externs plus the tuple/text
    // `boxed_result` allowlist — leaving the interpreter bridge's boxed
    // RuntimeValue wrapper (instead of the native tagged Dict handle) in the
    // destination vreg, which corrupted downstream `Dict.len()` /
    // `contains_key()` / indexing.
    #[test]
    fn test_function_with_dict_compilable() {
        let results = parse_and_analyze(
            "fn make_dict() -> Dict<text, i64>:\n    var d: Dict<text, i64> = {}\n    d[\"a\"] = 11\n    d\n",
        );
        let status = results.get("make_dict").unwrap();
        assert!(
            status.is_compilable(),
            "dict literal helper should compile natively (same as array/tuple), got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_io_effect_array_return_helper_compilable() {
        let results = parse_and_analyze(
            "@io\nfn run_once() -> [i64]:\n    val value = 7\n    println(\"after=1\")\n    return [value]\n",
        );
        let status = results.get("run_once").unwrap();
        assert!(
            status.is_compilable(),
            "io helper with native println and array return should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_function_with_method_call_compilable() {
        let results = parse_and_analyze("fn get_len(arr: i64):\n    return arr.len()\n");
        let status = results.get("get_len").unwrap();
        assert!(
            status.is_compilable(),
            "method call should stay on the native path, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_scalar_range_loop_worker_compilable() {
        let results = parse_and_analyze(
            r#"val ITERS: i64 = 10
fn worker(seed: i64) -> i64:
    var x = seed
    for i in 0..ITERS:
        x = (x * 1103515245 + 12345) % 2147483648
    x
"#,
        );
        let status = results.get("worker").unwrap();
        assert!(
            status.is_compilable(),
            "scalar range-loop worker should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_multicore_green_spawn_wrapper_compilable() {
        let results = parse_and_analyze(
            r#"fn worker() -> i64:
    42

fn spawn_worker():
    multicore_green_spawn(\: worker())
"#,
        );
        let status = results.get("spawn_worker").unwrap();
        assert!(
            status.is_compilable(),
            "runtime-pool spawn wrapper should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_green_spawn_value_helper_compilable() {
        let results = parse_and_analyze(
            r#"class GreenScheduler:
    next_id: usize
    ready_count: usize
    done_count: usize

class GreenThreadHandle:
    task_id: usize
    value_mode: usize
    value_order: usize
    value_result: i64

var GREEN_SCHEDULER: GreenScheduler = GreenScheduler(next_id: 1, ready_count: 0, done_count: 0)

fn green_spawn_value(result: i64) -> GreenThreadHandle:
    val task_id = GREEN_SCHEDULER.next_id
    GREEN_SCHEDULER.next_id = GREEN_SCHEDULER.next_id + 1
    val value_order = GREEN_SCHEDULER.ready_count + 1
    GREEN_SCHEDULER.ready_count = GREEN_SCHEDULER.ready_count + 1
    GreenThreadHandle(task_id: task_id, value_mode: 1, value_order: value_order, value_result: result)
"#,
        );
        let status = results.get("green_spawn_value").unwrap();
        assert!(
            status.is_compilable(),
            "green_spawn_value helper should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_cooperative_green_spawn_value_wrapper_compilable() {
        let results = parse_and_analyze(
            r#"fn green_spawn_value(result: i64) -> i64:
    result

fn cooperative_green_spawn_value(result: i64) -> i64:
    green_spawn_value(result)
"#,
        );
        let status = results.get("cooperative_green_spawn_value").unwrap();
        assert!(
            status.is_compilable(),
            "cooperative wrapper should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_self_field_and_method_helpers_compilable() {
        let results = parse_and_analyze(
            r#"class Counter:
    value: i64

    fn is_ready() -> bool:
        self.value > 0

    fn read() -> i64:
        if self.is_ready():
            return self.value
        0
"#,
        );
        let is_ready = results.get("is_ready").unwrap();
        assert!(
            is_ready.is_compilable(),
            "self field helper should compile natively, got {:?}",
            is_ready.reasons()
        );
        let read = results.get("read").unwrap();
        assert!(
            read.is_compilable(),
            "self method helper should compile natively, got {:?}",
            read.reasons()
        );
    }

    #[test]
    fn test_closure_holder_factory_compilable() {
        let results = parse_and_analyze(
            r#"class Counter:
    value: i64

class Holder:
    thunk: fn() -> i64

fn make_holder(seed: i64) -> Holder:
    var counter = Counter(value: seed)
    val thunk = \:
        counter.value = counter.value + 1
        counter.value
    Holder(thunk: thunk)
"#,
        );
        let status = results.get("make_holder").unwrap();
        assert!(
            status.is_compilable(),
            "closure holder factory should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_function_value_array_helper_compilable() {
        let results = parse_and_analyze(
            r#"var FUNCS: [fn() -> i64] = []

fn worker() -> i64:
    7

fn get0() -> fn() -> i64:
    FUNCS[0]
"#,
        );
        let status = results.get("get0").unwrap();
        assert!(
            status.is_compilable(),
            "function-value array helper should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_function_value_loop_return_helper_compilable() {
        let results = parse_and_analyze(
            r#"var IDS: [i64] = []
var FUNCS: [fn() -> i64] = []

fn worker() -> i64:
    7

fn get_func(id: i64) -> fn() -> i64:
    for i in 0..IDS.len():
        if IDS[i] == id:
            return FUNCS[i]
    worker
"#,
        );
        let status = results.get("get_func").unwrap();
        assert!(
            status.is_compilable(),
            "loop-return function-value helper should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_struct_array_helper_field_return_compilable() {
        let results = parse_and_analyze(
            r#"class Boxed:
    value: i64

fn run_one() -> i64:
    val items = [Boxed(value: 7)]
    val item = items[0]
    item.value
"#,
        );
        let status = results.get("run_one").unwrap();
        assert!(
            status.is_compilable(),
            "struct-array helper should compile natively, got {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_empty_handle_array_for_join_helper_compilable() {
        let results = parse_and_analyze(
            r#"class Handle:
    value: i64

    fn join() -> i64:
        self.value

fn spawn_handle() -> Handle:
    Handle(value: 7)

fn run_one() -> i64:
    var handles = []
    handles.append(spawn_handle())
    var total = 0
    for handle in handles:
        total = total + handle.join()
    total
"#,
        );
        let status = results.get("run_one").unwrap();
        assert!(
            status.is_compilable(),
            "empty handle-array for-loop helper should compile natively, got {:?}",
            status.reasons()
        );
    }

    // Regression test for the AOT-native "missing program body / exit 3" bug
    // (doc/08_tracking/bug/native_aot_missing_program_body_exit3_2026-07-19.md):
    // interpolated FString lowers to plain rt_value_to_string/rt_string_concat
    // runtime calls with real Cranelift and LLVM codegen, so it must not be
    // flagged for the standalone-native-binary path (no embedded interpreter,
    // InterpCall silently returns NIL there). The in-process/hybrid-JIT lane
    // keeps the conservative flag unchanged.
    #[test]
    fn test_fstring_interpolation_flagged_hybrid_not_aot() {
        let source = "fn greet(name: text) -> text:\n    return \"hello {name}\"\n";

        let hybrid_results = parse_and_analyze(source);
        let hybrid_status = hybrid_results.get("greet").unwrap();
        assert!(
            !hybrid_status.is_compilable(),
            "interpolated FString should still require interpreter fallback in HybridJit mode"
        );
        assert!(hybrid_status.reasons().contains(&FallbackReason::StringOps));

        let aot_results = parse_and_analyze_aot(source);
        let aot_status = aot_results.get("greet").unwrap();
        assert!(
            aot_status.is_compilable(),
            "interpolated FString should compile natively in AotNative mode (native codegen \
             exists for rt_value_to_string/rt_string_concat), got {:?}",
            aot_status.reasons()
        );
    }

    #[test]
    fn test_fstring_pure_literal_compilable_both_modes() {
        let source = "fn greet() -> text:\n    return \"hello world\"\n";

        let hybrid_results = parse_and_analyze(source);
        assert!(hybrid_results.get("greet").unwrap().is_compilable());

        let aot_results = parse_and_analyze_aot(source);
        assert!(aot_results.get("greet").unwrap().is_compilable());
    }

    #[test]
    fn test_unwrap_or_return_flagged_hybrid_not_aot() {
        let source = "fn choose(value: i64?) -> i64:\n    val unwrapped = value ?? return -1\n    return unwrapped\n";

        let hybrid_results = parse_and_analyze(source);
        let hybrid_status = hybrid_results.get("choose").unwrap();
        assert!(hybrid_status.reasons().contains(&FallbackReason::TryOperator));

        let aot_results = parse_and_analyze_aot(source);
        let aot_status = aot_results.get("choose").unwrap();
        assert!(
            aot_status.is_compilable(),
            "native HIR lowering must not become an interpreter call in AOT mode: {:?}",
            aot_status.reasons()
        );
    }

    /// Shapes the crypto/compress dynSMF bundles use: each has native HIR
    /// lowering, so AotNative must admit it while HybridJit keeps its flag.
    #[test]
    fn test_native_lowered_constructs_flagged_hybrid_not_aot() {
        let cases = [
            (
                "try_op",
                "fn half(x: i64) -> Result<i64, text>:\n    Ok(x)\n\nfn try_op(x: i64) -> Result<i64, text>:\n    val h = half(x)?\n    Ok(h)\n",
                FallbackReason::TryOperator,
            ),
            (
                "coalesce",
                "fn coalesce(v: i64?) -> i64:\n    v ?? 9\n",
                FallbackReason::TryOperator,
            ),
            (
                "slice",
                "fn slice(s: text) -> text:\n    s[1:3]\n",
                FallbackReason::CollectionOps,
            ),
            (
                "repeat",
                "fn repeat(n: i64) -> [i64]:\n    [0; n]\n",
                FallbackReason::CollectionLiteral,
            ),
            (
                "int_match",
                "fn int_match(c: i64) -> i64:\n    match c:\n        case 0: 10\n        case 1: 11\n        case _: -1\n",
                FallbackReason::PatternMatch,
            ),
        ];
        for (name, source, reason) in cases {
            let hybrid = parse_and_analyze(source);
            assert!(
                hybrid.get(name).unwrap().reasons().contains(&reason),
                "{name}: HybridJit must keep {reason:?}"
            );
            let aot = parse_and_analyze_aot(source);
            let status = aot.get(name).unwrap();
            assert!(status.is_compilable(), "{name}: AotNative refused: {:?}", status.reasons());
        }
    }

    /// The relaxations above must not admit their neighbours: `.?`, a string
    /// literal match, and an interpreter-only construct nested inside `?`.
    #[test]
    fn test_aot_relaxation_keeps_unlowered_neighbours_flagged() {
        let exists = parse_and_analyze_aot("fn exists(o: i64?) -> bool:\n    o.?\n");
        assert!(exists.get("exists").unwrap().reasons().contains(&FallbackReason::TryOperator));

        let str_match =
            parse_and_analyze_aot("fn str_match(s: text) -> i64:\n    match s:\n        case \"a\": 1\n        case _: 0\n");
        assert!(str_match.get("str_match").unwrap().reasons().contains(&FallbackReason::PatternMatch));

        let nested = parse_and_analyze_aot(
            "fn g() -> Result<i64, text>:\n    Ok(1)\n\nfn nested() -> Result<i64, text>:\n    val v = (await g())?\n    Ok(v)\n",
        );
        assert!(nested.get("nested").unwrap().reasons().contains(&FallbackReason::AsyncAwait));
    }

    #[test]
    fn test_unwrap_or_return_analyzes_fallback_expression() {
        let source = "fn fallback() -> i64:\n    return 1\n\nfn choose(value: i64?) -> i64:\n    val unwrapped = value ?? return await fallback()\n    return unwrapped\n";
        let results = parse_and_analyze_aot(source);
        let status = results.get("choose").unwrap();
        assert!(
            status.reasons().contains(&FallbackReason::AsyncAwait),
            "fallback subtree was skipped: {:?}",
            status.reasons()
        );
    }

    /// A nested `fn` is lowered as a local closure binding, exactly like a
    /// lambda -- so it must be classified exactly like one. Until 2026-09-19
    /// this arm flagged EVERY nested fn, which was correct while lowering
    /// dropped them and wrong afterwards: a capturing lambda compiled to
    /// standalone SMF while the byte-equivalent nested fn was refused with
    /// `outer: [Closure]`.
    #[test]
    fn test_non_recursive_nested_fn_is_not_interpreter_only() {
        let source = "fn outer() -> i64:\n    val k = 5\n    fn at(a: i64) -> i64:\n        a + k\n    return at(37)\n";
        let results = parse_and_analyze_aot(source);
        let status = results.get("outer").unwrap();
        assert!(
            status.is_compilable(),
            "a nested fn lowers to the same closure a lambda does: {:?}",
            status.reasons()
        );
    }

    /// The one shape lowering still leaves on the interpreter path: HIR closures
    /// have no letrec, so a self-recursive nested fn's own name is unbound
    /// inside the converted body. A standalone artifact has no interpreter to
    /// fall back to, so this MUST stay flagged. If letrec ever lands, this test
    /// is the thing that says so.
    #[test]
    fn test_self_recursive_nested_fn_stays_interpreter_only() {
        let source = "fn outer() -> i64:\n    fn fact(n: i64) -> i64:\n        if n <= 1:\n            return 1\n        return n * fact(n - 1)\n    return fact(4)\n";
        let results = parse_and_analyze_aot(source);
        let status = results.get("outer").unwrap();
        assert!(
            status.reasons().contains(&FallbackReason::Closure),
            "a self-recursive nested fn has no letrec and must not reach a standalone artifact: {:?}",
            status.reasons()
        );
    }

    /// The nested fn's body still decides on its own merits. Flagging the fn
    /// wholesale used to mask this; now that it does not, an interpreter-only
    /// construct INSIDE the nested fn must still flag the enclosing function,
    /// or it would be admitted to an artifact that cannot fall back.
    #[test]
    fn test_nested_fn_body_constructs_still_flag_the_enclosing_function() {
        let source =
            "fn helper() -> i64:\n    return 1\n\nfn outer() -> i64:\n    fn inner() -> i64:\n        return await helper()\n    return inner()\n";
        let results = parse_and_analyze_aot(source);
        let status = results.get("outer").unwrap();
        assert!(
            status.reasons().contains(&FallbackReason::AsyncAwait),
            "the nested fn's body subtree was skipped: {:?}",
            status.reasons()
        );
    }

    #[test]
    fn test_compilability_status_merge() {
        let mut status = CompilabilityStatus::Compilable;
        status.merge(CompilabilityStatus::Compilable);
        assert!(status.is_compilable());

        status.merge(CompilabilityStatus::RequiresInterpreter(vec![FallbackReason::Closure]));
        assert!(!status.is_compilable());
        assert!(status.reasons().contains(&FallbackReason::Closure));

        status.merge(CompilabilityStatus::RequiresInterpreter(vec![
            FallbackReason::MethodCall,
        ]));
        assert!(status.reasons().contains(&FallbackReason::Closure));
        assert!(status.reasons().contains(&FallbackReason::MethodCall));
    }

    #[test]
    fn test_blocking_builtins() {
        assert!(is_blocking_builtin("await"));
        assert!(is_blocking_builtin("join"));
        assert!(!is_blocking_builtin("print"));
    }

    #[test]
    fn test_directive_decorators_are_compilable_in_aot() {
        let source = "@representation_boundary(kind: \"ffi\", reason: \"test\")\nfn ok_boundary(x: i64) -> i64:\n    x + 1\n\n@my_runtime_decorator\nfn needs_interp(x: i64) -> i64:\n    x + 1\n";
        let results = parse_and_analyze_aot(source);
        assert!(
            results.get("ok_boundary").unwrap().is_compilable(),
            "directive decorator @representation_boundary should be compilable: {:?}",
            results.get("ok_boundary").unwrap().reasons()
        );
        assert!(
            results.get("needs_interp").unwrap().reasons().contains(&FallbackReason::Decorators),
            "runtime decorator should still require interpreter"
        );
    }

    #[test]
    fn test_actor_builtins() {
        assert!(is_actor_builtin("spawn"));
        assert!(is_actor_builtin("send"));
        assert!(!is_actor_builtin("print"));
    }

    #[test]
    fn test_block_local_enum_statics_flagged_for_jit_demotion() {
        let source = "\
enum Opt:
    Yes
    No
    static fn make() -> i64:
        7000

fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
        static fn make() -> i64:
            Opt.c() + 10
    var r = Opt.make()
    if true:
        enum Opt:
            A
            B
        r = r * 100
    r

fn main() -> i64:
    local()
";
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().unwrap();
        let results = analyze_module(&module.items, CompilabilityMode::HybridJit);
        assert!(
            results.get("local").unwrap().reasons().contains(&FallbackReason::BlockLocalEnum),
            "block-local enum must be flagged with BlockLocalEnum: {:?}",
            results.get("local").unwrap().reasons()
        );
        assert!(
            !results.get("main").unwrap().reasons().contains(&FallbackReason::BlockLocalEnum),
            "main without local enum must not be flagged"
        );
        assert_eq!(first_block_local_enum_fn(&module.items).as_deref(), Some("local"));
    }
}
