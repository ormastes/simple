use std::sync::Arc;
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{evaluate_expr, exec_macro_emit_block, exec_node, Control, Enums, ImplMethods};
use crate::macro_contracts::{process_macro_contract, MacroContractResult};
use crate::macro_validation::validate_macro_defined_before_use;
use crate::value::{Env, Value};
use simple_parser::ast::{ClassDef, FunctionDef, MacroAnchor, MacroArg, MacroContractItem, MacroDef, MacroStmt};
use std::collections::{HashMap, HashSet};

use super::helpers::build_macro_const_bindings;
use super::hygiene::{apply_macro_hygiene_block, apply_macro_hygiene_node, MacroHygieneContext};
use super::state::{
    is_macro_trace_enabled, macro_trace, pop_macro_depth, push_macro_depth, queue_tail_injection,
    store_macro_introduced_symbols,
};
use super::substitution::substitute_block_templates;

/// Expand a user-defined macro with given arguments
pub(super) fn expand_user_macro(
    macro_def: &MacroDef,
    args: &[MacroArg],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Check and increment macro expansion depth (prevents infinite recursion)
    push_macro_depth(&macro_def.name)?;

    // Use inner function to ensure we always pop depth, even on error
    let result = expand_user_macro_inner(macro_def, args, env, functions, classes, enums, impl_methods);
    pop_macro_depth();
    result
}

/// Inner implementation of expand_user_macro (separated for depth tracking)
fn expand_user_macro_inner(
    macro_def: &MacroDef,
    args: &[MacroArg],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    macro_trace(&format!("expanding {}!(...)", macro_def.name));

    // Validate ordering: macro must be defined before use (#1304)
    let definition_order = crate::interpreter::MACRO_DEFINITION_ORDER.with(|cell| cell.borrow().clone());
    validate_macro_defined_before_use(&macro_def.name, 0, &definition_order)?;

    let mut local_env = env.clone();
    let const_bindings = build_macro_const_bindings(macro_def, args, env, functions, classes, enums, impl_methods)?;
    let mut hygiene_ctx = MacroHygieneContext::new();

    // Try to use cached contract result for parameterless macros (definition-time optimization)
    // If the macro was pre-processed at definition time, we can skip contract processing here.
    let mut contract_result = if !macro_has_const_params(macro_def) {
        if let Some(cached) = super::state::get_cached_macro_contract(&macro_def.name) {
            if is_macro_trace_enabled() {
                macro_trace(&format!(
                    "  using cached contract for '{}' (skipped re-processing)",
                    macro_def.name
                ));
            }
            cached
        } else {
            // Fallback: process contract now (may happen if definition-time processing failed)
            process_macro_contract(macro_def, &const_bindings, env, functions, classes)?
        }
    } else {
        // Macros with const params must be processed at invocation time
        // because const bindings are only available now
        process_macro_contract(macro_def, &const_bindings, env, functions, classes)?
    };

    // Find if there's a variadic parameter (must be last if present)
    if let Some(variadic_idx) = macro_def.params.iter().position(|p| p.is_variadic) {
        if variadic_idx != macro_def.params.len() - 1 {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help("Variadic parameters must be the last parameter in the parameter list");
            return Err(CompileError::semantic_with_context(
                "variadic parameter must be the last parameter".to_string(),
                ctx,
            ));
        }
    }

    for (idx, param) in macro_def.params.iter().enumerate() {
        if param.is_variadic {
            // Variadic parameter: collect all remaining arguments into an array
            let mut variadic_values = Vec::new();
            for arg in args.iter().skip(idx) {
                if let MacroArg::Expr(e) = arg {
                    let val = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                    variadic_values.push(val);
                }
            }
            local_env.insert(param.name.clone(), Value::array(variadic_values));
        } else if let Some(MacroArg::Expr(e)) = args.get(idx) {
            let val = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
            local_env.insert(param.name.clone(), val);
        }
    }

    let return_label = macro_def.contract.iter().find_map(|item| match item {
        MacroContractItem::Returns(ret) => ret.label.clone(),
        _ => None,
    });

    let mut last_value = Value::Nil;

    for stmt in &macro_def.body {
        match stmt {
            MacroStmt::ConstEval(block) => {
                let hygienic_block = apply_macro_hygiene_block(block, &mut hygiene_ctx, false);
                match exec_macro_emit_block(&hygienic_block, &mut local_env, functions, classes, enums, impl_methods)?.0 {
                    Control::Return(v) => return Ok(v),
                    Control::Break(..) | Control::Continue(_) => {}
                    Control::Next => {}
                }
            }
            MacroStmt::Emit { label, block } => {
                // Check if this emit block is for an inject (code injection)
                let inject_anchor = contract_result.inject_labels.get(label).cloned();

                // Snapshot current functions in local_env before executing emit block
                let functions_before: HashSet<String> = local_env
                    .iter()
                    .filter_map(|(k, v)| {
                        if matches!(v, Value::Function { .. }) {
                            Some(k.clone())
                        } else {
                            None
                        }
                    })
                    .collect();

                let expanded_block = substitute_block_templates(block, &const_bindings);

                // Handle inject blocks specially based on anchor type
                let (control, maybe_value) = if let Some(anchor) = inject_anchor {
                    // Inject blocks should NOT have hygiene applied because they execute in the
                    // caller's environment and need to access the caller's variables.
                    // They are NOT executed during macro expansion - only queued for later execution.
                    match anchor {
                        MacroAnchor::Tail => {
                            // Queue for execution at block exit (in caller's environment)
                            queue_tail_injection(expanded_block.clone());
                            (Control::Next, None)
                        }
                        MacroAnchor::Head => {
                            // Head injection: queue for execution at the start of the caller's block
                            // Note: This requires the interpreter to detect macro invocations and
                            // execute head injections before the statement containing the macro.
                            // For now, we queue it like tail (execution order will be wrong).
                            if is_macro_trace_enabled() {
                                macro_trace("  [warning] 'head' inject queued but execution order may be incorrect");
                            }
                            queue_tail_injection(expanded_block.clone());
                            (Control::Next, None)
                        }
                        MacroAnchor::Here => {
                            // Here injection: queue for execution immediately after macro invocation
                            // This is similar to tail but at the current position rather than block end
                            queue_tail_injection(expanded_block.clone());
                            (Control::Next, None)
                        }
                    }
                } else {
                    // Not an inject block - apply hygiene and execute normally
                    let hygienic_block = apply_macro_hygiene_block(&expanded_block, &mut hygiene_ctx, false);
                    let _expected_target_guard = crate::interpreter::push_expected_target_type(None);
                    let executed = exec_macro_emit_block(&hygienic_block, &mut local_env, functions, classes, enums, impl_methods)?;
                    publish_emitted_enum_statics(&hygienic_block.statements, functions, env);
                    executed
                };

                // Find new functions defined in this emit block and match to intro stubs
                // Track which stubs were matched by name (for for-loop cases)
                let mut matched_by_name = false;
                for (name, value) in local_env.iter() {
                    if let Value::Function { def, .. } = value {
                        // Check if this function was newly defined in this emit block
                        if !functions_before.contains(name) {
                            // Strip gensym suffix to get the original function name
                            let original_name = strip_gensym_suffix(&def.name);

                            // Check if this matches an intro stub by name
                            if let std::collections::hash_map::Entry::Occupied(mut e) =
                                contract_result.introduced_functions.entry(original_name.clone())
                            {
                                // Replace stub with real function definition
                                let mut real_func = (**def).clone();
                                real_func.name = original_name;
                                e.insert(Arc::new(real_func));
                                matched_by_name = true;
                            }
                        }
                    }
                }

                // Fallback: if no name-based match, use label-based matching
                // This handles cases where emit function name differs from intro stub name
                if !matched_by_name {
                    if let Some(public_name) = contract_result.intro_function_labels.get(label) {
                        for (name, value) in local_env.iter() {
                            if let Value::Function { def, .. } = value {
                                if !functions_before.contains(name) {
                                    // Register with the public name from intro contract
                                    let mut real_func = (**def).clone();
                                    real_func.name = public_name.clone();
                                    contract_result
                                        .introduced_functions
                                        .insert(public_name.clone(), Arc::new(real_func));
                                }
                            }
                        }
                    }
                }

                if let Control::Return(v) = control {
                    return Ok(v);
                }
                let should_capture = if let Some(expected) = &return_label {
                    expected == label
                } else {
                    label == "result"
                };
                if should_capture {
                    if let Some(val) = maybe_value {
                        last_value = val;
                    }
                }
            }
            MacroStmt::Stmt(node) => {
                let hygienic_node = apply_macro_hygiene_node(node, &mut hygiene_ctx);
                match exec_node(&hygienic_node, &mut local_env, functions, classes, enums, impl_methods)? {
                    Control::Return(v) => return Ok(v),
                    Control::Break(..) | Control::Continue(_) => {}
                    Control::Next => {}
                }
                publish_emitted_enum_statics(std::slice::from_ref(&hygienic_node), functions, env);
            }
        }
    }

    // Extract functions from local_env and update contract_result
    // Functions defined in emit blocks are now in local_env as Value::Function
    extract_introduced_functions(&local_env, &mut contract_result);
    extract_introduced_vars(&local_env, &mut contract_result);

    // Trace introduced functions
    if is_macro_trace_enabled() && !contract_result.introduced_functions.is_empty() {
        let func_names: Vec<_> = contract_result.introduced_functions.keys().collect();
        macro_trace(&format!("  intro functions: {:?}", func_names));
    }

    // Store contract result in thread-local for caller to retrieve
    store_macro_introduced_symbols(contract_result);

    Ok(last_value)
}

/// Extract function definitions from local_env and add to contract result
fn extract_introduced_functions(local_env: &Env, contract_result: &mut MacroContractResult) {
    for (name, value) in local_env.iter() {
        if let Value::Function {
            name: func_name, def, ..
        } = value
        {
            // Strip gensym suffix to get the original function name
            let original_name = strip_gensym_suffix(func_name);

            // Check if this function matches an intro stub (by original name)
            if contract_result.introduced_functions.contains_key(&original_name) {
                // Replace stub with real function definition
                contract_result
                    .introduced_functions
                    .insert(original_name, Arc::clone(def));
            } else {
                // Check if the env key (which might also be gensym'd) matches an intro stub
                let original_key = strip_gensym_suffix(name);
                if contract_result.introduced_functions.contains_key(&original_key) {
                    // Replace stub with real function, using original key as the public name
                    let mut real_func = (**def).clone();
                    real_func.name = original_key.clone();
                    contract_result
                        .introduced_functions
                        .insert(original_key, Arc::new(real_func));
                }
            }
        }
    }
}

fn extract_introduced_vars(local_env: &Env, contract_result: &mut MacroContractResult) {
    for (public_name, _ty, _is_const) in &contract_result.introduced_vars {
        if let Some(value) = local_env.get(public_name) {
            contract_result
                .introduced_var_values
                .insert(public_name.clone(), value.clone());
            continue;
        }

        for (local_name, value) in local_env.iter() {
            if strip_gensym_suffix(local_name) == *public_name {
                contract_result
                    .introduced_var_values
                    .insert(public_name.clone(), value.clone());
                break;
            }
        }
    }
}

/// Strip the _gensym_N suffix from a name
fn strip_gensym_suffix(name: &str) -> String {
    if let Some(pos) = name.find("_gensym_") {
        name[..pos].to_string()
    } else {
        name.to_string()
    }
}

/// Check if a macro has const parameters
/// Macros with const parameters cannot have their contracts processed at definition time
/// because the const values are only known at invocation time.
pub fn macro_has_const_params(macro_def: &MacroDef) -> bool {
    macro_def.params.iter().any(|p| p.is_const)
}

/// Pre-process and cache a macro contract at definition time (optimization)
///
/// This function can be called when a macro is defined. For macros without const
/// parameters, the contract can be processed once and cached, avoiding redundant
/// processing on each invocation.
///
/// # Arguments
/// * `macro_def` - The macro definition
/// * `env` - The current environment
/// * `functions` - Currently defined functions
/// * `classes` - Currently defined classes
///
/// # Returns
/// * `Ok(true)` if the contract was cached successfully
/// * `Ok(false)` if the macro has const parameters (cannot be cached)
/// * `Err` if contract processing failed
pub fn preprocess_macro_contract_at_definition(
    macro_def: &MacroDef,
    env: &mut Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> Result<bool, CompileError> {
    // Cannot pre-process macros with const parameters
    if macro_has_const_params(macro_def) {
        return Ok(false);
    }

    // Skip if already cached
    if super::state::has_cached_macro_contract(&macro_def.name) {
        return Ok(true);
    }

    // For parameterless macros, const_bindings is empty
    let const_bindings = HashMap::new();

    // Process the contract
    let contract_result = process_macro_contract(macro_def, &const_bindings, env, functions, classes)?;

    // Cache the result
    super::state::cache_macro_contract(&macro_def.name, contract_result);

    if super::state::is_macro_trace_enabled() {
        super::state::macro_trace(&format!(
            "  pre-processed contract for '{}' at definition time",
            macro_def.name
        ));
    }

    Ok(true)
}

/// An enum a macro emits at module level stays module-visible (`Enum__m` in
/// `functions`), whereas inside a function or block body it binds as a
/// block-local enum in `caller_env` and `BLOCK_SCOPED_ENUMS` so it cannot
/// clobber a module-level enum's statics.
fn publish_emitted_enum_statics(
    nodes: &[simple_parser::ast::Node],
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    caller_env: &mut Env,
) {
    let in_local_scope = crate::interpreter::in_local_block_scope();
    for node in nodes {
        if let simple_parser::ast::Node::Enum(e) = node {
            crate::interpreter::insert_block_scoped_enum(e.name.clone(), Arc::new(e.clone()));
            caller_env.insert(
                e.name.clone(),
                Value::EnumType {
                    enum_name: e.name.clone(),
                },
            );
            if in_local_scope {
                crate::interpreter::bind_block_enum_statics(e, caller_env);
            } else {
                for method in &e.methods {
                    if crate::interpreter::is_enum_static(method) {
                        functions.insert(format!("{}__{}", e.name, method.name), Arc::new(method.clone()));
                    }
                }
            }
        }
    }
}
