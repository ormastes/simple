//! Hybrid execution transformation pass.
//!
//! This module transforms MIR to support hybrid execution, where some functions
//! are compiled to native code and others fall back to the interpreter.
//!
//! The transformation:
//! 1. Analyzes which functions are compilable
//! 2. Replaces Call instructions to non-compilable functions with InterpCall

use std::collections::HashSet;

use simple_parser::ast::{Node, Type};

use super::{MirFunction, MirInst, MirModule};
use crate::hir::{HirType, TypeId, TypeRegistry};

/// Apply hybrid execution transformation to a MIR module.
///
/// This transforms Call instructions to non-compilable functions into InterpCall
/// instructions that will invoke the interpreter at runtime.
///
/// # Arguments
/// * `module` - The MIR module to transform
/// * `non_compilable_functions` - Set of function names that require interpreter fallback
/// * `boxed_return_functions` - Names whose declared return type is a heap/composite
///   value (tuple/text/array); their `InterpCall` keeps the boxed result instead of
///   unboxing to a raw i64.
///
/// # Returns
/// The transformed module
pub fn apply_hybrid_transform(
    module: &mut MirModule,
    non_compilable_functions: &HashSet<String>,
    boxed_return_functions: &HashSet<String>,
) {
    let runtime_targets: HashSet<String> = module.functions.iter()
        .filter_map(super::extern_alias::bodied_runtime_symbol).map(str::to_owned).collect();
    for func in &mut module.functions {
        transform_function(func, non_compilable_functions, boxed_return_functions, &runtime_targets);
    }
}

/// Every function name the module can reach by name: `Call` targets (raw,
/// module-prefix-stripped and SFFI alias), `InterpCall`, function values
/// (`GlobalLoad`/`GlobalStore` — an extern fn name is a global), closures,
/// static method calls, global function-pointer initializers and vtable slots.
///
/// Callers use it to drop extern DECLARATIONS nothing references (src/lib
/// declares platform-foreign externs unconditionally) from the splice set.
/// [`apply_hybrid_transform`] only rewrites exact `Call` targets, all of which
/// are included, so filtering by this set never changes the transformed MIR.
/// The non-`Call` names are a deliberate over-approximation that keeps the
/// splice receipt naming function-value uses (which `first_named_fn_value_load`
/// in the JIT rejects module-wide).
pub fn referenced_function_names(module: &MirModule) -> HashSet<String> {
    use crate::codegen::instr::calls::{sffi_alias_target, strip_call_module_prefix};
    let mut names = HashSet::new();
    for func in &module.functions {
        for block in &func.blocks {
            for inst in &block.instructions {
                match inst {
                    MirInst::Call { target, .. } => {
                        let raw = target.name();
                        names.insert(raw.to_string());
                        let base = strip_call_module_prefix(raw);
                        names.insert(base.to_string());
                        if let Some(alias) = sffi_alias_target(base) {
                            names.insert(alias.to_string());
                        }
                    }
                    MirInst::InterpCall { func_name, .. }
                    | MirInst::ClosureCreate { func_name, .. }
                    | MirInst::MethodCallStatic { func_name, .. } => {
                        names.insert(func_name.clone());
                    }
                    MirInst::GlobalLoad { global_name, .. } | MirInst::GlobalStore { global_name, .. } => {
                        names.insert(global_name.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    names.extend(module.global_init_functions.values().cloned());
    for (_, _, _, slots, _) in &module.vtable_impls {
        names.extend(slots.iter().flatten().cloned());
    }
    names
}

/// A bridge key outside the Simple identifier grammar distinguishes a resolved
/// runtime import from a fallback call to an interpreted Simple function.
pub(crate) const RUNTIME_ONLY_BRIDGE_PREFIX: &str = "@extern:";

/// Transform a single function for hybrid execution.
fn transform_function(func: &mut MirFunction, non_compilable: &HashSet<String>,
    boxed_returns: &HashSet<String>, runtime_targets: &HashSet<String>) {
    for block in &mut func.blocks {
        let mut new_instructions = Vec::new();

        for inst in block.instructions.drain(..) {
            match inst {
                MirInst::Call { dest, target, args } => {
                    let func_name = target.name();
                    if non_compilable.contains(func_name) {
                        // Replace with InterpCall
                        new_instructions.push(MirInst::InterpCall {
                            boxed_result: boxed_returns.contains(func_name),
                            dest,
                            func_name: if runtime_targets.contains(func_name) {
                                format!("{RUNTIME_ONLY_BRIDGE_PREFIX}{func_name}")
                            } else {
                                func_name.to_string()
                            },
                            args,
                        });
                    } else {
                        // Keep original Call
                        new_instructions.push(MirInst::Call { dest, target, args });
                    }
                }
                other => new_instructions.push(other),
            }
        }

        block.instructions = new_instructions;
    }
}

/// Row of the values that cross as a bare address.
const STRUCT_ROW: &str = "seed_smf_struct_crossing_corrupts_memory_2026-12-23";
/// Row of the float payloads that cross without a mark.
const FLOAT_ROW: &str = "seed_smf_unmarked_float_payload_crossing_2026-12-23";

/// A call from compiled code into the interpreter whose signature holds a type
/// that the bridge cannot convert, and the bug row that says why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BridgeCrossing {
    pub caller: String,
    pub callee: String,
    pub type_name: String,
    pub bug: &'static str,
}

/// The first call that hands a value across the interpreter bridge, or gets one
/// back, that the bridge cannot convert. Run it after [`apply_hybrid_transform`].
///
/// A struct, class or trait value is the bare address of its fields in compiled
/// code: such a call reads and frees foreign memory ([`STRUCT_ROW`]). A lone
/// float payload is the bare number, and only a concrete user enum or `Option`
/// shows that it is one ([`FLOAT_ROW`]). Only calls that
/// compiled code can reach count: a call inside a function that is itself only
/// interpreted never crosses. A module without `main` is a library; it is
/// entered through `library_names` (functions, or owners of methods), or
/// through any function when they are not known. A value behind `any` or a type
/// parameter is not visible here.
pub fn first_unconvertible_crossing(
    module: &MirModule,
    items: &[Node],
    library_names: Option<&HashSet<String>>,
) -> Option<BridgeCrossing> {
    let mut crossings = Vec::new();
    for func in &module.functions {
        for inst in func.blocks.iter().flat_map(|block| &block.instructions) {
            let MirInst::InterpCall { func_name, .. } = inst else {
                continue;
            };
            if let Some((type_name, bug)) = unconvertible_in_signature(module, items, func_name) {
                crossings.push(BridgeCrossing {
                    caller: func.name.clone(),
                    callee: func_name.clone(),
                    type_name,
                    bug,
                });
            }
        }
    }
    let has_main = module.functions.iter().any(|func| func.name == "main");
    if crossings.is_empty() || (!has_main && library_names.is_none()) {
        return crossings.into_iter().next();
    }
    let mut compiled = module.clone();
    if let (false, Some(names)) = (has_main, library_names) {
        for func in &mut compiled.functions {
            let owner = func.name.split('.').next().unwrap_or(&func.name);
            if names.contains(owner) {
                // One of the root attributes of `reachable_function_names`.
                func.attributes.push("export".to_string());
            }
        }
    }
    for block in compiled.functions.iter_mut().flat_map(|func| &mut func.blocks) {
        block
            .instructions
            .retain(|inst| !matches!(inst, MirInst::InterpCall { .. }));
    }
    let reachable = super::reachable_function_names(&compiled);
    crossings
        .into_iter()
        .find(|crossing| reachable.contains(&crossing.caller))
}

fn unconvertible_in_signature(module: &MirModule, items: &[Node], name: &str) -> Option<(String, &'static str)> {
    let func = module.functions.iter().find(|func| func.name == name)?;
    let mut seen = HashSet::new();
    let in_mir = func
        .params
        .iter()
        .map(|param| param.ty)
        .chain([func.return_type])
        .find_map(|ty| unconvertible_in_type(&module.type_registry, ty, &mut seen));
    in_mir.or_else(|| {
        // A trait type is erased to ANY in the MIR; only the source names it.
        let traits: HashSet<&str> = items
            .iter()
            .filter_map(|item| match item {
                Node::Trait(def) => Some(def.name.as_str()),
                _ => None,
            })
            .collect();
        let def = items.iter().find_map(|item| match item {
            Node::Function(def) if def.name == name => Some(def),
            _ => None,
        })?;
        def.params
            .iter()
            .filter_map(|param| param.ty.as_ref())
            .chain(def.return_type.as_ref())
            .find_map(|ty| trait_in_type(ty, &traits))
            .map(|name| (name, STRUCT_ROW))
    })
}

fn unconvertible_in_type(
    types: &TypeRegistry,
    id: TypeId,
    seen: &mut HashSet<TypeId>,
) -> Option<(String, &'static str)> {
    if !seen.insert(id) {
        return None;
    }
    let inner: Vec<TypeId> = match types.get(id)? {
        HirType::Struct { name, .. } | HirType::Mixin { name, .. } => return Some((name.clone(), STRUCT_ROW)),
        HirType::Enum {
            name,
            variants,
            generic_params,
            type_bindings,
            ..
        } if name != "Option" && {
            let erased = name == "Result" || !generic_params.is_empty() || !type_bindings.is_empty();
            let is_float = |ty: &TypeId| *ty == TypeId::F32 || (erased && *ty == TypeId::F64);
            type_bindings.values().any(is_float)
                || variants
                    .iter()
                    .any(|(_, fields)| matches!(fields.as_deref(), Some([ty]) if is_float(ty)))
        } =>
        {
            return Some((name.clone(), FLOAT_ROW));
        }
        HirType::Pointer { inner, .. } | HirType::Promise { inner } => vec![*inner],
        HirType::Array { element, .. } => vec![*element],
        HirType::Tuple(fields) => fields.clone(),
        HirType::LabeledTuple(fields) => fields.iter().map(|(_, ty)| *ty).collect(),
        HirType::Dict { key, value } => vec![*key, *value],
        HirType::Union { variants } => variants.clone(),
        HirType::Enum {
            variants,
            type_bindings,
            ..
        } => variants
            .iter()
            .filter_map(|(_, fields)| fields.as_ref())
            .flatten()
            .chain(type_bindings.values())
            .copied()
            .collect(),
        _ => return None,
    };
    inner.into_iter().find_map(|ty| unconvertible_in_type(types, ty, seen))
}

fn trait_in_type(ty: &Type, traits: &HashSet<&str>) -> Option<String> {
    match ty {
        Type::DynTrait(name) => Some(name.clone()),
        Type::Simple(name) => traits.contains(name.as_str()).then(|| name.clone()),
        Type::Generic { name, args } => traits
            .contains(name.as_str())
            .then(|| name.clone())
            .or_else(|| args.iter().find_map(|arg| trait_in_type(arg, traits))),
        Type::Optional(inner) | Type::Capability { inner, .. } | Type::Pointer { inner, .. } => {
            trait_in_type(inner, traits)
        }
        Type::Array { element, .. } => trait_in_type(element, traits),
        Type::Tuple(parts) | Type::Union(parts) => parts.iter().find_map(|part| trait_in_type(part, traits)),
        _ => None,
    }
}

/// Check if a function is in the non-compilable set or calls non-compilable functions.
///
/// This is a transitive check - if function A calls function B which is non-compilable,
/// then A effectively needs hybrid support (though A itself may still be compilable).
pub fn needs_hybrid_support(func: &MirFunction, non_compilable: &HashSet<String>) -> bool {
    for block in &func.blocks {
        for inst in &block.instructions {
            if let MirInst::Call { target, .. } = inst {
                if non_compilable.contains(target.name()) {
                    return true;
                }
            }
        }
    }
    false
}

/// Get statistics about hybrid execution in a module.
#[derive(Debug, Clone, Default)]
pub struct HybridStats {
    /// Total number of functions
    pub total_functions: usize,
    /// Number of fully compilable functions
    pub compilable_functions: usize,
    /// Number of functions requiring interpreter fallback
    pub interpreter_functions: usize,
    /// Total call sites
    pub total_calls: usize,
    /// Call sites that will use InterpCall
    pub interp_calls: usize,
}

impl HybridStats {
    /// Calculate hybrid execution statistics for a module.
    pub fn from_module(module: &MirModule, non_compilable: &HashSet<String>) -> Self {
        let mut stats = HybridStats {
            total_functions: module.functions.len(),
            ..HybridStats::default()
        };

        for func in &module.functions {
            if non_compilable.contains(&func.name) {
                stats.interpreter_functions += 1;
            } else {
                stats.compilable_functions += 1;
            }

            for block in &func.blocks {
                for inst in &block.instructions {
                    if let MirInst::Call { target, .. } = inst {
                        stats.total_calls += 1;
                        if non_compilable.contains(target.name()) {
                            stats.interp_calls += 1;
                        }
                    } else if let MirInst::InterpCall { .. } = inst {
                        stats.total_calls += 1;
                        stats.interp_calls += 1;
                    }
                }
            }
        }

        stats
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::TypeId;
    use crate::mir::{CallTarget, VReg};

    fn make_call(dest: u32, name: &str) -> MirInst {
        MirInst::Call {
            dest: Some(VReg(dest)),
            target: CallTarget::Pure(name.to_string()),
            args: vec![],
        }
    }

    fn make_test_function(name: &str, instructions: Vec<MirInst>) -> MirFunction {
        let mut func = MirFunction::new(name.to_string(), TypeId::I64, simple_parser::Visibility::Private);

        // Use the entry block (BlockId(0)) that was created by MirFunction::new
        let entry_block = func.entry_block;
        {
            let block = func.block_mut(entry_block).unwrap();
            block.instructions = instructions;
            block.terminator = crate::mir::Terminator::Return(Some(VReg(0)));
        }

        func
    }

    #[test]
    fn test_transform_replaces_non_compilable_calls() {
        let mut func = make_test_function(
            "test",
            vec![make_call(0, "compilable_fn"), make_call(1, "non_compilable_fn")],
        );

        let mut non_compilable = HashSet::new();
        non_compilable.insert("non_compilable_fn".to_string());

        transform_function(&mut func, &non_compilable, &HashSet::new(), &HashSet::new());

        let instructions = &func.blocks[0].instructions;
        assert_eq!(instructions.len(), 2);

        // First call should remain as Call
        assert!(matches!(instructions[0], MirInst::Call { .. }));

        // Second call should be transformed to InterpCall
        assert!(matches!(instructions[1], MirInst::InterpCall { .. }));
        if let MirInst::InterpCall { func_name, .. } = &instructions[1] {
            assert_eq!(func_name, "non_compilable_fn");
        }
    }

    #[test]
    fn referenced_function_names_covers_calls_and_function_values() {
        let mut module = MirModule::new();
        module.functions.push(make_test_function(
            "main",
            vec![
                make_call(0, "called_extern"),
                MirInst::GlobalLoad {
                    dest: VReg(1),
                    global_name: "fn_value_extern".to_string(),
                    ty: TypeId::I64,
                },
            ],
        ));
        module
            .global_init_functions
            .insert("g".to_string(), "init_fn_extern".to_string());
        let names = referenced_function_names(&module);
        for name in ["called_extern", "fn_value_extern", "init_fn_extern"] {
            assert!(names.contains(name), "{name} missing from {names:?}");
        }
        module.extern_fn_names.insert("declared_only_extern".to_string());
        assert!(!referenced_function_names(&module).contains("declared_only_extern"));
    }

    #[test]
    fn test_needs_hybrid_support() {
        let func = make_test_function("test", vec![make_call(0, "complex_fn")]);

        let mut non_compilable = HashSet::new();
        assert!(!needs_hybrid_support(&func, &non_compilable));

        non_compilable.insert("complex_fn".to_string());
        assert!(needs_hybrid_support(&func, &non_compilable));
    }

    /// Regression test for the seed cranelift Dict-return ABI miscompile
    /// (doc/08_tracking/bug/s59_cranelift_dict_return_abi_root_cause_2026-07-17.md).
    ///
    /// Reproduces the actual mechanism end to end at the boundary between
    /// `compilability::analyze_module` (real AST-driven classification) and
    /// this module's `transform_function` (the MIR rewrite that turned the
    /// bug into a corrupted runtime value): before the fix, a Dict-returning
    /// function was classified non-compilable purely for containing a Dict
    /// literal, which caused any caller's `Call` to it to be rewritten into
    /// `InterpCall`. `InterpCall`'s return handling (codegen/instr/core.rs
    /// `compile_interp_call`) only special-cases scalar/f64/rt_-or-spl_
    /// externs plus the tuple/text `boxed_result` allowlist, so a plain user
    /// function's boxed interpreter RuntimeValue leaked into the native
    /// vreg instead of the native tagged Dict handle — corrupting
    /// `len()`/`contains_key()`/indexing downstream. This test parses the
    /// real two-function repro, runs the real `analyze_module` classifier,
    /// and asserts the caller's call to the Dict-returning callee survives
    /// `transform_function` as a plain `Call`, not `InterpCall`.
    #[test]
    fn dict_returning_function_call_stays_native_not_interp_call() {
        use crate::compilability::{analyze_module, CompilabilityMode};
        use simple_parser::Parser;

        let source = "fn ret_built() -> Dict<text, i64>:\n    \
                       var d: Dict<text, i64> = {}\n    \
                       d[\"a\"] = 11\n    \
                       d\n\n\
                       fn main() -> i64:\n    \
                       val d = ret_built()\n    \
                       0\n";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse repro source");
        let statuses = analyze_module(&module.items, CompilabilityMode::HybridJit);

        let ret_built_status = statuses.get("ret_built").expect("ret_built should be analyzed");
        assert!(
            ret_built_status.is_compilable(),
            "ret_built (Dict-returning, Dict-literal body) must be classified compilable \
             (same as an equivalent Array/Tuple-returning helper); got reasons {:?}",
            ret_built_status.reasons()
        );

        let non_compilable: HashSet<String> = statuses
            .iter()
            .filter(|(_, status)| !status.is_compilable())
            .map(|(name, _)| name.clone())
            .collect();
        assert!(
            !non_compilable.contains("ret_built"),
            "ret_built must not be in the non_compilable set fed to apply_hybrid_transform"
        );

        // Mirror the real MIR shape (a caller with a `Call` to the
        // Dict-returning callee) and run it through the actual hybrid
        // transform used by the compile pipeline.
        let mut caller = make_test_function("main", vec![make_call(0, "ret_built")]);
        transform_function(&mut caller, &non_compilable, &HashSet::new(), &HashSet::new());

        assert!(
            matches!(caller.blocks[0].instructions[0], MirInst::Call { .. }),
            "caller's call to a Dict-returning function must stay a native Call, \
             not be rewritten to InterpCall: {:?}",
            caller.blocks[0].instructions[0]
        );
    }

    /// Regression test for the S68/S71 "composite-return InterpCall" gap
    /// (doc/08_tracking/bug/s68_cranelift_interpcall_boxed_result_generic_return_gap_2026-07-18.md).
    ///
    /// Unlike `dict_returning_function_call_stays_native_not_interp_call`
    /// above (which shows a *Dict-literal* alone no longer forces
    /// `InterpCall`), this reproduces the residual gap: a Dict-returning
    /// function that uses the Try operator (`?`) — the trigger the S71 audit
    /// found in *all 24* Dict-returning pure-Simple compiler functions — is
    /// still, correctly, classified non-compilable, so the caller's `Call`
    /// IS rewritten to `InterpCall`. That's expected and unavoidable without
    /// widening the classifier (out of scope here). What must never regress
    /// silently is the value crossing that `InterpCall` boundary: this test
    /// locks in that the routing precondition (Dict-returning function with
    /// TryOperator forced through InterpCall) still holds, so the
    /// `value_to_runtime` fix in `runtime_bridge.rs` (which is what actually
    /// keeps the boxed result correct — see its `value_to_runtime_dict_*`
    /// tests) stays load-bearing rather than dead code.
    #[test]
    fn dict_returning_function_with_try_operator_still_routes_through_interp_call() {
        use crate::compilability::{analyze_module, CompilabilityMode};
        use simple_parser::Parser;

        let source = "fn ret_via_try() -> Dict<text, i64>:\n    \
                       var d: Dict<text, i64> = {}\n    \
                       val x = maybe_int()?\n    \
                       d[\"a\"] = x\n    \
                       d\n\n\
                       fn main() -> i64:\n    \
                       val d = ret_via_try()\n    \
                       0\n";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse repro source");
        let statuses = analyze_module(&module.items, CompilabilityMode::HybridJit);

        let status = statuses.get("ret_via_try").expect("ret_via_try should be analyzed");
        assert!(
            !status.is_compilable(),
            "ret_via_try (Dict-returning, TryOperator body) must still require the \
             interpreter — this is the audited S71 gap precondition, not a regression"
        );

        let non_compilable: HashSet<String> = statuses
            .iter()
            .filter(|(_, status)| !status.is_compilable())
            .map(|(name, _)| name.clone())
            .collect();
        assert!(non_compilable.contains("ret_via_try"));

        let mut caller = make_test_function("main", vec![make_call(0, "ret_via_try")]);
        // `boxed_return_functions` does not (yet) cover Dict — mirrors the
        // real driver-computed set for this case.
        transform_function(&mut caller, &non_compilable, &HashSet::new(), &HashSet::new());

        assert!(
            matches!(caller.blocks[0].instructions[0], MirInst::InterpCall { .. }),
            "caller's call to a TryOperator-bodied Dict-returning function must be \
             rewritten to InterpCall: {:?}",
            caller.blocks[0].instructions[0]
        );
        if let MirInst::InterpCall {
            func_name,
            boxed_result,
            ..
        } = &caller.blocks[0].instructions[0]
        {
            assert_eq!(func_name, "ret_via_try");
            // Correctness no longer depends on this flag: `compile_interp_call`
            // already leaves non-scalar destinations boxed by default, and
            // `value_to_runtime` (runtime_bridge.rs) now marshals `Value::Dict`
            // to a real native RuntimeDict instead of collapsing to NIL.
            assert!(!boxed_result);
        }
    }
}
