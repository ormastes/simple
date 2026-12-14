use std::collections::HashMap;
use std::sync::Arc;

use simple_parser::ast::{Expr, FStringPart};
use simple_parser::token::NumericSuffix;

use super::evaluate_expr;
use super::units::{lookup_unit_family, lookup_unit_family_with_si, suffix_to_type_names};
use crate::blocks;
use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{OptionVariant, Value};
use super::super::interpreter_state::{LITERAL_FUNCTIONS, LiteralFunctionInfo};
use crate::interpreter::block_exec::exec_block_fn;
use crate::interpreter::core_types::Control;

use super::super::{ClassDef, Enums, Env, FunctionDef, ImplMethods, GLOBAL_ENUMS, MODULE_GLOBALS, MOVED_VARS};

pub(super) fn eval_literal_expr(
    expr: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if let Expr::TypedInteger(_, NumericSuffix::Unit(unit_name)) | Expr::TypedFloat(_, NumericSuffix::Unit(unit_name)) =
        expr
    {
        let declared = crate::interpreter_unit::unit_suffix_declared_in_file(unit_name);
        let owner = crate::units::scope::literal_scope_owner();
        let err = crate::units::scope::with_owner_scope(owner.as_deref(), || {
            crate::units::scope::unit_suffix_scope_error(unit_name, declared)
        });
        if let Some(msg) = err {
            return Err(CompileError::semantic(msg));
        }
    }
    match expr {
        Expr::Integer(value) => Ok(Some(Value::Int(*value))),
        Expr::TypedInteger(value, suffix) => Ok(Some(match suffix {
            NumericSuffix::Unit(unit_name) => {
                // Create a Unit value for unit-suffixed integers
                // Look up family from thread-local registry, with SI prefix support
                let (family, si_multiplier, base_suffix) = lookup_unit_family_with_si(unit_name);
                // Apply SI prefix multiplier if present
                let final_value = if let Some(mult) = si_multiplier {
                    // Convert to float and apply multiplier
                    Value::Float(*value as f64 * mult)
                } else {
                    Value::Int(*value)
                };
                // An SI-decomposed literal has already been converted INTO the
                // family's base unit, so it must carry the base suffix. Keeping
                // the prefixed suffix made a later `to_<base>()` apply the
                // family's conversion factor a second time (`2_km.to_m()` =>
                // 2_000_000).
                let suffix = match (&si_multiplier, &base_suffix) {
                    (Some(_), Some(base)) => base.clone(),
                    _ => unit_name.clone(),
                };
                Value::Unit {
                    value: Box::new(final_value),
                    suffix,
                    family,
                }
            }
            // Unsigned integer suffixes carry width through the Value layer so
            // arithmetic ops (Add/Sub/Mul/Neg) in ops.rs apply modulo-2^width wrap.
            // See doc/08_tracking/bug/interpreter_u32_wrap_subtraction_2026-05-01.md.
            NumericSuffix::U8 => Value::UInt {
                value: (*value as u8) as u64,
                width: 8,
            },
            NumericSuffix::U16 => Value::UInt {
                value: (*value as u16) as u64,
                width: 16,
            },
            NumericSuffix::U32 => Value::UInt {
                value: (*value as u32) as u64,
                width: 32,
            },
            NumericSuffix::U64 => Value::UInt {
                value: *value as u64,
                width: 64,
            },
            _ => Value::Int(*value),
        })),
        Expr::Float(value) => Ok(Some(match super::super::current_expected_target_type() {
            Some(simple_parser::ast::Type::Simple(ref name)) if name == "f32" => Value::Float32(*value as f32),
            _ => Value::Float(*value),
        })),
        Expr::TypedFloat(value, suffix) => Ok(Some(match suffix {
            NumericSuffix::Unit(unit_name) => {
                // Create a Unit value for unit-suffixed floats, with SI prefix support
                let (family, si_multiplier, base_suffix) = lookup_unit_family_with_si(unit_name);
                // Apply SI prefix multiplier if present
                let final_value = if let Some(mult) = si_multiplier {
                    *value * mult
                } else {
                    *value
                };
                // See the integer arm above: an SI-decomposed literal carries
                // the base suffix, never the prefixed one.
                let suffix = match (&si_multiplier, &base_suffix) {
                    (Some(_), Some(base)) => base.clone(),
                    _ => unit_name.clone(),
                };
                Value::Unit {
                    value: Box::new(Value::Float(final_value)),
                    suffix,
                    family,
                }
            }
            // f32 literal: round once at parse time so storage matches IEEE 754
            // single-precision representation. Without this, `0.1f32` would store
            // the f64-rounded value of 0.1, and arithmetic would never wrap to
            // the correct f32 result (the W5-I-style precision bug).
            NumericSuffix::F32 => Value::Float32(*value as f32),
            _ => Value::Float(*value),
        })),
        Expr::Bool(b) => Ok(Some(Value::Bool(*b))),
        Expr::Nil => Ok(Some(Value::Nil)),
        Expr::String(s) => Ok(Some(Value::text(s.clone()))),
        Expr::TypedString(s, suffix) => {
            // Custom string literal suffix handling:
            // 1. Check LITERAL_FUNCTIONS registry for explicit override
            // 2. Convert suffix to type names and look up in classes
            // 3. Call Type.from(value) if found
            // 4. Fall back to Value::Unit if nothing found

            // Step 1: Check for explicit literal fn override
            let literal_fn_result: Option<LiteralFunctionInfo> =
                LITERAL_FUNCTIONS.with(|cell| cell.borrow().get(suffix).cloned());

            if let Some(lit_fn_info) = literal_fn_result {
                // Execute the literal function body with the string value
                let mut local_env: Env = Env::new();
                local_env.insert(lit_fn_info.param_name.clone(), Value::text(s.clone()));
                let _fn_return_guard = super::super::push_current_fn_return_type(None);
                let _expected_target_guard = super::super::push_expected_target_type(None);

                match exec_block_fn(
                    &lit_fn_info.body,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                ) {
                    Ok((Control::Return(v), _)) => return Ok(Some(v)),
                    Ok((_, Some(implicit_val))) => return Ok(Some(implicit_val)),
                    Ok((_, None)) => return Ok(Some(Value::Nil)),
                    Err(e) => return Err(e),
                }
            }

            // Step 2: Convert suffix to type names and look for matching class
            let type_names = suffix_to_type_names(suffix);
            for type_name in &type_names {
                if let Some(class_def) = classes.get(type_name).cloned() {
                    // Step 3: Look for static `from` method (or `from_raw` for raw strings)
                    // TypedString comes from double-quoted strings, so use `from`
                    if let Some(from_method) = class_def.methods.iter().find(|m| m.name == "from") {
                        // Execute the from method with the string value
                        let mut local_env: Env = Env::new();

                        // Bind the string value to the first parameter
                        if !from_method.params.is_empty() {
                            let param_name = &from_method.params[0].name;
                            local_env.insert(param_name.clone(), Value::text(s.clone()));
                        }
                        let _fn_return_guard = super::super::push_current_fn_return_type(None);
                        let _expected_guard = super::super::push_expected_target_type(None);

                        match exec_block_fn(
                            &from_method.body,
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            Ok((Control::Return(v), _)) => return Ok(Some(v)),
                            Ok((_, Some(implicit_val))) => return Ok(Some(implicit_val)),
                            Ok((_, None)) => return Ok(Some(Value::Nil)),
                            Err(e) => return Err(e),
                        }
                    }
                }
            }

            // Step 4: Fall back to Value::Unit (backward compatibility)
            let family = lookup_unit_family(suffix);
            Ok(Some(Value::Unit {
                value: Box::new(Value::text(s.clone())),
                suffix: suffix.clone(),
                family,
            }))
        }
        Expr::FString { parts, .. } => {
            let mut out = String::new();
            for part in parts {
                match part {
                    FStringPart::Literal(lit) => out.push_str(lit),
                    FStringPart::Expr(e) => {
                        let v = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                        let display = try_call_fmt_method(&v, env, functions, classes, enums, impl_methods)
                            .unwrap_or_else(|| v.to_display_string());
                        out.push_str(&display);
                    }
                    FStringPart::ExprWithFormat(e, spec) => {
                        let v = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                        let display = format_value_with_spec_interp(&v, spec);
                        out.push_str(&display);
                    }
                }
            }
            Ok(Some(Value::text(out)))
        }
        Expr::Symbol(s) => Ok(Some(Value::Symbol(s.clone()))),

        // i18n string literals
        Expr::I18nString { name, default_text } => {
            // Look up in locale registry, fallback to default text
            let text = crate::i18n::lookup(name).unwrap_or_else(|| default_text.clone());
            Ok(Some(Value::text(text)))
        }

        // i18n template strings
        Expr::I18nTemplate { name, parts, args } => {
            // Try to look up the template in the locale registry first
            let template = if let Some(localized) = crate::i18n::lookup(name) {
                // Use the localized template
                localized
            } else {
                // Build the default template from parts
                let mut default_template = String::new();
                for part in parts {
                    match part {
                        FStringPart::Literal(lit) => default_template.push_str(lit),
                        FStringPart::Expr(e) => {
                            // Record placeholder for substitution
                            if let Expr::Identifier(id) = e {
                                default_template.push_str(&format!("{{{}}}", id));
                            } else {
                                // For complex expressions, evaluate inline
                                let v = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                                default_template.push_str(&v.to_display_string());
                            }
                        }
                        FStringPart::ExprWithFormat(e, spec) => {
                            if let Expr::Identifier(id) = e {
                                default_template.push_str(&format!("{{{}:{}}}", id, spec));
                            } else {
                                let v = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                                let formatted = format_value_with_spec_interp(&v, spec);
                                default_template.push_str(&formatted);
                            }
                        }
                    }
                }
                default_template
            };

            // Substitute the args into the template
            let mut result = template;
            for (key, value_expr) in args {
                let value = evaluate_expr(value_expr, env, functions, classes, enums, impl_methods)?;
                result = result.replace(&format!("{{{}}}", key), &value.to_display_string());
            }

            Ok(Some(Value::text(result)))
        }

        // i18n reference (named string without inline default)
        Expr::I18nRef(name) => {
            // Look up in locale registry, return placeholder if not found
            let text = crate::i18n::lookup_or_placeholder(name);
            Ok(Some(Value::text(text)))
        }

        // Custom block expressions: m{...}, sh{...}, sql{...}, re{...}, etc.
        Expr::BlockExpr { kind, payload } => {
            // Evaluate the block using the appropriate handler, passing env for variable access
            match blocks::evaluate_block_with_env(kind, payload, env) {
                Ok(value) => Ok(Some(value)),
                Err(e) => Err(e),
            }
        }
        Expr::Identifier(name) => {
            // Handle pass_todo, pass_do_nothing, pass_dn as no-op identifiers
            if name == "pass_todo" || name == "pass_do_nothing" || name == "pass_dn" {
                return Ok(Some(Value::Nil));
            }
            // Check for Option::None literal using type-safe variant
            if name == OptionVariant::None.as_str() {
                return Ok(Some(Value::none()));
            }
            // Check if this variable has been moved (unique pointer move semantics)
            let is_moved = MOVED_VARS.with(|cell| cell.borrow().contains(name));
            if is_moved {
                let ctx = ErrorContext::new()
                    .with_code(codes::USE_AFTER_FREE)
                    .with_help("unique pointers can only be used once; the value has already been moved");
                return Err(CompileError::semantic_with_context(
                    format!("use of moved value: '{}'. Unique pointers can only be used once.", name),
                    ctx,
                ));
            }
            // strict-mem (plan M5 §2): an initializer-less `let` marks its name
            // uninit (node_exec.rs); trap the read before the lookup cascade
            // can shadow-miss into an unrelated enclosing/global binding.
            // Off-path cost: one bool load.
            if crate::value::strict_mem_enabled() && env.is_uninit(name) {
                return Err(CompileError::semantic(format!("strict-mem: read of uninitialized {name}")));
            }
            // A pending `use lazy` of THIS module that binds `name` loads now,
            // before any same-named definition can answer (lazy_imports.rs).
            crate::interpreter::interpreter_module::force_lazy_import_bound_here(name, env, functions, classes)?;
            // A class renamed to its owner-exact symbol (same-named classes of
            // several flattened modules) is named here by the local name its
            // module sees -- its own declaration, or an import / alias of it.
            if crate::interpreter::owner_qualified_classes_enabled() && !env.is_local(name) {
                if let Some(class_name) = crate::interpreter::owner_qualified_class_symbol(name) {
                    return Ok(Some(Value::Constructor { class_name }));
                }
            }
            // A block-local enum declared in this block whose `enum` statement
            // has not yet executed cannot be referenced (nor fall back to an
            // outer/module namesake).
            if crate::interpreter::block_enum_uninitialized(env, name) {
                return Err(crate::interpreter::block_enum_uninitialized_error(name));
            }
            if let Some(enum_name) = crate::interpreter::block_enum_uninitialized_named(env, name) {
                return Err(crate::interpreter::block_enum_uninitialized_error(enum_name));
            }
            // Imported globals can change during a nested call, so refresh only
            // bindings with exact owner provenance at the point of each read.
            if let Some(val) = env.get(name) {
                // An imported fn referenced by its own name, or by the alias
                // its import gave it (`use m.{secret as s}`), is a use of it
                // by this caller. A callback parameter is local, and a module
                // global holding a fn value is bound under the global's name,
                // not the fn's: neither is judged.
                if let Value::Function { def, .. } = val {
                    if matches!(def.visibility, simple_parser::ast::Visibility::Private)
                        && !env.is_local(name)
                        && (def.name == *name
                            || env.global_binding(name).is_some_and(|(_, source)| source == def.name))
                    {
                        // The flattened top-level env binds a bare fn name to
                        // whichever module registered it last; the calling
                        // module's own same-named helper is the one it names.
                        if def.name == *name {
                            if let Some(own) = crate::interpreter::interpreter_call::caller_own_function(name, def) {
                                return Ok(Some(Value::Function {
                                    name: name.clone(),
                                    def: own,
                                    captured_env: Arc::new(Env::new()),
                                }));
                            }
                        }
                        crate::interpreter::interpreter_call::gate_private_call(&def.name, def)?;
                    }
                }
                if !env.is_local(name) && env.is_refreshed_global(name) {
                    if let Some((owner, source_name)) = env.global_binding(name) {
                        if let Some(live) = crate::interpreter::owned_global(&owner, &source_name) {
                            return Ok(Some(live));
                        }
                    }
                }
                // Same-file module-level `var`s have no owner provenance, so the
                // refresh above skips them: they sit in `env` as a NON-local
                // binding while MODULE_GLOBALS holds the live value. A callee
                // that writes one syncs MODULE_GLOBALS (place.rs
                // `sync_module_global`) but cannot reach a caller frame that
                // holds a COPY of `env` — notably the spec runner, which runs
                // every `it` body in `env.clone()` (interpreter_call/bdd.rs).
                // Reading through the stale copy returned the value the var had
                // BEFORE the helper ran, silently and with no diagnostic:
                // doc/08_tracking/bug/spec_it_block_reads_stale_module_var_2026-08-04.md.
                // MODULE_GLOBALS is authoritative for these names (a direct
                // write in the body syncs there too), so prefer it on read.
                if !env.is_local(name) {
                    // A global with owner provenance resolves through its
                    // defining module's store, never the bare-name flat map,
                    // where a same-named global of an unrelated loaded module
                    // may sit (PR #1905: x86_32 `g_vmm` shadowed the imported
                    // `memory.vmm.g_vmm`).
                    // A write by this frame (overlay entry) is published to the
                    // owner store only when the frame returns, so it wins.
                    if let Some(live) = env.live_owned_global(name) {
                        if env.has_overlay_entry(name) {
                            return Ok(Some(val.clone()));
                        }
                        return Ok(Some(live.unwrap_or_else(|| val.clone())));
                    }
                    let live = MODULE_GLOBALS.with(|cell| cell.borrow().get(name).cloned());
                    if let Some(live) = live {
                        return Ok(Some(live));
                    }
                }
                return Ok(Some(val.clone()));
            }
            // A block-local enum seen from one of its statics' frames, which
            // carry only the block-enum table.
            if crate::interpreter::block_enum_visible(env, name) {
                return Ok(Some(Value::EnumType {
                    enum_name: name.clone(),
                }));
            }
            // `Opt__m` of a visible block-local enum `Opt`, as a value: it closes
            // over the declaring scope's block-enum table, as its calls do.
            if let Some((def, frame)) = crate::interpreter::block_enum_static_frame_named(env, name) {
                return Ok(Some(Value::Function {
                    name: name.clone(),
                    def,
                    captured_env: Arc::new(frame),
                }));
            }
            let scoped_link = crate::interpreter::extern_link_target(name);
            if scoped_link.is_none() {
                if let Some(func) = crate::interpreter::interpreter_call::caller_bound_function(name, functions) {
                    crate::interpreter::interpreter_call::gate_private_call(&func.name, &func)?;
                    return Ok(Some(Value::Function {
                        name: name.clone(),
                        def: func,
                        captured_env: Arc::new(Env::new()),
                    }));
                }
            }
            // Capture the runtime symbol where the value is taken. A
            // caller in another module can declare the same alias name.
            let link = scoped_link.or_else(|| crate::interpreter::interpreter_call::aliased_extern_target(name));
            if link.is_none() && crate::interpreter::is_extern_alias(name) {
                return Err(CompileError::semantic(format!("extern alias '{name}' is outside this module's scope")));
            }
            if link.is_some() || crate::interpreter::EXTERN_FUNCTIONS.with(|cell| cell.borrow().contains(name.as_str())) {
                let ext_name = link.unwrap_or_else(|| name.clone());
                return Ok(Some(Value::NativeFunction(crate::value::NativeFunction {
                    name: name.clone(),
                    func: Arc::new(move |args| {
                        crate::interpreter::interpreter_extern::call_runtime_symbol_with_values(
                            &ext_name,
                            args,
                            &mut Env::new(),
                            &mut HashMap::new(),
                            &mut HashMap::new(),
                            &HashMap::new(),
                            &HashMap::new(),
                        )
                    }),
                })));
            }
            let bound_generic = crate::interpreter::GENERIC_TYPE_BINDINGS.with(|cell| cell.borrow().get(name).cloned());
            if let Some(bound_ty) = bound_generic {
                match crate::interpreter::resolve_generic_type_in_scope(&bound_ty) {
                    simple_parser::ast::Type::Simple(s) => {
                        if let Ok(n) = s.parse::<i64>() {
                            return Ok(Some(Value::Int(n)));
                        }
                        if !s.is_empty() && (&s != name || classes.contains_key(&s)) {
                            return Ok(Some(Value::Constructor { class_name: s }));
                        }
                    }
                    simple_parser::ast::Type::Generic { name: target_name, .. } => {
                        return Ok(Some(Value::Constructor { class_name: target_name }));
                    }
                    simple_parser::ast::Type::Array { size: None, .. } => {
                        return Ok(Some(Value::Constructor {
                            class_name: "array".to_string(),
                        }));
                    }
                    _ => {}
                }
            }
            // Check classes - return as Constructor for constructor polymorphism
            if classes.contains_key(name) {
                return Ok(Some(Value::Constructor {
                    class_name: name.clone(),
                }));
            }
            // Check enums - return as EnumType for variant construction (EnumName.Variant)
            if enums.contains_key(name) || GLOBAL_ENUMS.with(|cell| cell.borrow().contains_key(name)) {
                return Ok(Some(Value::EnumType {
                    enum_name: name.clone(),
                }));
            }
            // Check module-level globals (for functions accessing module-level let mut variables)
            let global_val = MODULE_GLOBALS.with(|cell| cell.borrow().get(name).cloned());
            if let Some(val) = global_val {
                return Ok(Some(val));
            }
            // First use of a name bound by a pending `use lazy`: load that
            // module now and resolve again (interpreter_module/lazy_imports.rs).
            if crate::interpreter::interpreter_module::force_lazy_import_for(name, env, functions, classes)? {
                return eval_literal_expr(expr, env, functions, classes, enums, impl_methods);
            }
            // Last-chance unit lookup: a bare lowercase identifier like
            // `kmph` may refer to a registered unit symbol used as a type
            // annotation. If the catalog entry exists and a matching
            // PascalCase class is in scope, return that constructor so the
            // type machinery resolves naturally. See `crate::units::registry`.
            crate::units::ensure_loaded();
            if crate::units::lookup(name).is_some() {
                let pascal: String = {
                    let mut chars = name.chars();
                    match chars.next() {
                        None => String::new(),
                        Some(first) => first.to_uppercase().chain(chars).collect(),
                    }
                };
                if classes.contains_key(&pascal) {
                    return Ok(Some(Value::Constructor { class_name: pascal }));
                }
                // No PascalCase class loaded; surface a Symbol so downstream
                // type-coercion can still recognise it as a unit reference.
                return Ok(Some(Value::Symbol(name.clone())));
            }

            // Collect all known names for typo suggestion
            let known_names: Vec<&str> = env
                .keys()
                .map(|s| s.as_str())
                .chain(functions.keys().map(|s| s.as_str()))
                .chain(classes.keys().map(|s| s.as_str()))
                .collect();
            // E1001 - Undefined Variable
            let suggestion = crate::error::typo::suggest_name(name, known_names.clone());
            let mut ctx = ErrorContext::new()
                .with_code(codes::UNDEFINED_VARIABLE)
                .with_help("check that the variable is defined and in scope");

            if let Some(best_match) = suggestion {
                ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
            }

            if !known_names.is_empty() && known_names.len() <= 5 {
                let names_list = known_names.join(", ");
                ctx = ctx.with_note(format!("available variables: {}", names_list));
            }

            // Provenance probe for an unresolved identifier. The error text
            // carries only the NAME -- no file, line, or enclosing function --
            // which made `variable `type_` not found` unlocalizable during the
            // 2026-08-24 native-build investigation. Level-gated, default off;
            // reuses the DEBUG_CALL_STACK that SIMPLE_BOOTSTRAP_DIAG already
            // populates (see interpreter_state::push_call_depth).
            if std::env::var_os("SIMPLE_DEBUG_UNDEFINED_VAR").is_some()
                || crate::interpreter::field_access_debug_enabled()
            {
                let stack = crate::interpreter::debug_call_stack_snapshot();
                let tail: Vec<&str> = stack.iter().rev().take(12).map(|s| s.as_str()).collect();
                let mut avail: Vec<&str> = known_names.clone();
                avail.sort();
                eprintln!(
                    "[undefined-var] name={} call_stack_top={:?} in_scope={:?}",
                    name, tail, avail
                );
            }
            Err(CompileError::semantic_with_context(
                format!("variable `{}` not found", name),
                ctx,
            ))
        }
        _ => Ok(None),
    }
}

/// Format a Value using a Python-style format specifier (interpreter mode).
///
/// Supports: `.Nf` (float precision), `0Nd` (zero-padded int), `>N`/`<N`/`^N` (alignment),
/// `.N%` (percentage), `x`/`X` (hex), `o` (octal), `b` (binary), `e`/`E` (scientific).
fn format_value_with_spec_interp(v: &Value, spec: &str) -> String {
    let chars: Vec<char> = spec.chars().collect();
    let len = chars.len();
    if len == 0 {
        return v.to_display_string();
    }

    // Parse format spec: [[fill]align][sign][#][0][width][grouping][.precision][type]
    let mut pos = 0;
    let mut fill = ' ';
    let mut align = '\0';
    let mut _sign = '\0';
    let mut alt_form = false;
    let mut zero_pad = false;
    let mut width: Option<usize> = None;
    let mut _grouping = '\0';
    let mut precision: Option<usize> = None;
    let mut type_code = '\0';

    // [fill]align
    if len >= 2 && matches!(chars[1], '<' | '>' | '^' | '=') {
        fill = chars[0];
        align = chars[1];
        pos = 2;
    } else if len >= 1 && matches!(chars[0], '<' | '>' | '^' | '=') {
        align = chars[0];
        pos = 1;
    }

    // Sign
    if pos < len && matches!(chars[pos], '+' | '-' | ' ') {
        _sign = chars[pos];
        pos += 1;
    }

    // Alt form '#'
    if pos < len && chars[pos] == '#' {
        alt_form = true;
        pos += 1;
    }

    // Zero pad
    if pos < len && chars[pos] == '0' {
        zero_pad = true;
        pos += 1;
    }

    // Width
    let width_start = pos;
    while pos < len && chars[pos].is_ascii_digit() {
        pos += 1;
    }
    if pos > width_start {
        let w: String = chars[width_start..pos].iter().collect();
        width = w.parse().ok();
    }

    // Grouping
    if pos < len && matches!(chars[pos], ',' | '_') {
        _grouping = chars[pos];
        pos += 1;
    }

    // Precision
    if pos < len && chars[pos] == '.' {
        pos += 1;
        let prec_start = pos;
        while pos < len && chars[pos].is_ascii_digit() {
            pos += 1;
        }
        if pos > prec_start {
            let p: String = chars[prec_start..pos].iter().collect();
            precision = p.parse().ok();
        } else {
            precision = Some(0);
        }
    }

    // Type code
    if pos < len {
        type_code = chars[pos];
    }

    // Format the raw value
    let raw = match type_code {
        'f' | 'F' => {
            let f = match v {
                Value::Float(f) => *f,
                Value::Int(i) => *i as f64,
                _ => v.to_display_string().parse::<f64>().unwrap_or(0.0),
            };
            let prec = precision.unwrap_or(6);
            format!("{:.prec$}", f, prec = prec)
        }
        'e' | 'E' => {
            let f = match v {
                Value::Float(f) => *f,
                Value::Int(i) => *i as f64,
                _ => v.to_display_string().parse::<f64>().unwrap_or(0.0),
            };
            let prec = precision.unwrap_or(6);
            if type_code == 'E' {
                format!("{:.prec$E}", f, prec = prec)
            } else {
                format!("{:.prec$e}", f, prec = prec)
            }
        }
        'd' => {
            let i = match v {
                Value::Int(i) => *i,
                Value::Float(f) => *f as i64,
                _ => v.to_display_string().parse::<i64>().unwrap_or(0),
            };
            format!("{}", i)
        }
        'x' | 'X' => {
            let i = match v {
                Value::Int(i) => *i,
                _ => v.to_display_string().parse::<i64>().unwrap_or(0),
            };
            let result = if type_code == 'X' {
                format!("{:X}", i)
            } else {
                format!("{:x}", i)
            };
            if alt_form {
                let prefix = if type_code == 'X' { "0X" } else { "0x" };
                format!("{}{}", prefix, result)
            } else {
                result
            }
        }
        'o' => {
            let i = match v {
                Value::Int(i) => *i,
                _ => v.to_display_string().parse::<i64>().unwrap_or(0),
            };
            let result = format!("{:o}", i);
            if alt_form {
                format!("0o{}", result)
            } else {
                result
            }
        }
        'b' => {
            let i = match v {
                Value::Int(i) => *i,
                _ => v.to_display_string().parse::<i64>().unwrap_or(0),
            };
            let result = format!("{:b}", i);
            if alt_form {
                format!("0b{}", result)
            } else {
                result
            }
        }
        '%' => {
            let f = match v {
                Value::Float(f) => *f,
                Value::Int(i) => *i as f64,
                _ => v.to_display_string().parse::<f64>().unwrap_or(0.0),
            };
            let prec = precision.unwrap_or(6);
            format!("{:.prec$}%", f * 100.0, prec = prec)
        }
        // A float with a precision and no type code is fixed point (`.2` ==
        // `.2f`); truncating its display text printed `3.` for 3.14159. Same
        // rule as the runtimes' `rt_value_format_string`.
        '\0' if precision.is_some() && matches!(v, Value::Float(_) | Value::Float32(_)) => {
            let f = match v {
                Value::Float32(f) => *f as f64,
                Value::Float(f) => *f,
                _ => 0.0,
            };
            format!("{:.prec$}", f, prec = precision.unwrap_or(6))
        }
        _ => {
            // Default: string representation, with precision as max length
            let s = v.to_display_string();
            if let Some(prec) = precision {
                if s.len() > prec {
                    s[..prec].to_string()
                } else {
                    s
                }
            } else {
                s
            }
        }
    };

    // Apply width/alignment
    if let Some(w) = width {
        let current_len = raw.chars().count();
        if current_len < w {
            let padding = w - current_len;
            let fill_char = if zero_pad && align == '\0' { '0' } else { fill };
            let effective_align = if align != '\0' {
                align
            } else if zero_pad {
                '>'
            } else {
                '<'
            };
            match effective_align {
                '>' => {
                    let pad: String = std::iter::repeat_n(fill_char, padding).collect();
                    if fill_char == '0' && (raw.starts_with('+') || raw.starts_with('-')) {
                        let (sign, rest) = raw.split_at(1);
                        format!("{}{}{}", sign, pad, rest)
                    } else {
                        format!("{}{}", pad, raw)
                    }
                }
                '<' => {
                    let pad: String = std::iter::repeat_n(fill_char, padding).collect();
                    format!("{}{}", raw, pad)
                }
                '^' => {
                    let left_pad = padding / 2;
                    let right_pad = padding - left_pad;
                    let left: String = std::iter::repeat_n(fill_char, left_pad).collect();
                    let right: String = std::iter::repeat_n(fill_char, right_pad).collect();
                    format!("{}{}{}", left, raw, right)
                }
                '=' => {
                    let pad: String = std::iter::repeat_n(fill_char, padding).collect();
                    if raw.starts_with('+') || raw.starts_with('-') {
                        let (sign, rest) = raw.split_at(1);
                        format!("{}{}{}", sign, pad, rest)
                    } else {
                        format!("{}{}", pad, raw)
                    }
                }
                _ => raw,
            }
        } else {
            raw
        }
    } else {
        raw
    }
}

/// Try calling the `fmt()` method on a value if it's an Object with that method.
/// Returns Some(string) if fmt() exists and returns a string, None otherwise.
fn try_call_fmt_method(
    value: &Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Option<String> {
    use super::super::interpreter_control::call_method_if_exists;
    if let Value::Object { .. } = value {
        if let Ok(Some(result)) = call_method_if_exists(value, "fmt", &[], env, functions, classes, enums, impl_methods)
        {
            if let Value::Str(s) = result {
                return Some(Arc::try_unwrap(s).unwrap_or_else(|s| s.as_ref().clone()));
            }
            return Some(result.to_display_string());
        }
    }
    None
}

/// Try calling the `debug_fmt()` method on a value if it's an Object with that method.
/// Returns Some(string) if debug_fmt() exists, None otherwise.
pub(crate) fn try_call_debug_fmt_method(
    value: &Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Option<String> {
    use super::super::interpreter_control::call_method_if_exists;
    if let Value::Object { .. } = value {
        if let Ok(Some(result)) =
            call_method_if_exists(value, "debug_fmt", &[], env, functions, classes, enums, impl_methods)
        {
            if let Value::Str(s) = result {
                return Some(Arc::try_unwrap(s).unwrap_or_else(|s| s.as_ref().clone()));
            }
            return Some(result.to_display_string());
        }
    }
    None
}
