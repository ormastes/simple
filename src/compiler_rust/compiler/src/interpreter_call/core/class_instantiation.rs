// Class instantiation and initialization support

use super::arg_binding::bind_args_with_injected;
use super::di_injection::resolve_injected_args;
use crate::error::{codes, typo, CompileError, ErrorContext};
use crate::interpreter::{evaluate_expr, exec_block, exec_block_fn};
use crate::value::*;
use simple_parser::ast::{Argument, ClassDef, EnumDef, FunctionDef, SelfMode, Type};
use simple_runtime::value::diagram_sffi;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Fill value for a declared field with no `= default` when the construction
/// site omits it. Value-type structs zero-fill primitive fields (matching the
/// compiled/MIR zero-value semantic pinned by
/// test/01_unit/compiler/struct_init_field_order_fill_spec.spl); everything
/// else — reference classes, and non-primitive field types — stays `nil`.
pub fn undefaulted_field_fill(ty: &Type, is_value_type: bool) -> Value {
    if !is_value_type {
        return Value::Nil;
    }
    match ty {
        Type::Simple(name) => match name.as_str() {
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "int" | "uint" | "usize" | "isize"
            | "Int" => Value::Int(0),
            "f32" | "f64" | "float" | "Float" => Value::Float(0.0),
            "bool" | "Bool" => Value::Bool(false),
            _ => Value::Nil,
        },
        _ => Value::Nil,
    }
}

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

const METHOD_SELF: &str = "self";
const METHOD_NEW: &str = "new";
const METHOD_INIT: &str = "__init__";

// Thread-local to track classes currently executing their `new` method.
// This prevents infinite recursion when `new` method calls `ClassName(args)` internally.
thread_local! {
    pub(crate) static IN_NEW_METHOD: RefCell<HashSet<String>> = RefCell::new(HashSet::new());
}

/// Whether a class definition can accept every named field in a construction.
/// Positional args are ignored here (they bind by position to the def's fields).
fn class_def_accepts_named_args(def: &ClassDef, args: &[Argument]) -> bool {
    args.iter().all(|a| match &a.name {
        Some(n) => def.fields.iter().any(|f| &f.name == n),
        None => true,
    })
}

/// Resolve a class construction to the definition whose fields fit the literal.
/// The flat class registry keeps only one def per bare name (last-write-wins); if
/// that def doesn't fit, consult CLASS_OVERLOADS for a same-named def that does.
/// Returns the primary def unchanged when it already fits (the common case).
fn pick_fitting_class_def(class_name: &str, primary: Arc<ClassDef>, args: &[Argument]) -> Arc<ClassDef> {
    if class_def_accepts_named_args(&primary, args) {
        return primary;
    }
    crate::interpreter::CLASS_OVERLOADS
        .with(|cell| {
            cell.borrow()
                .get(class_name)
                .and_then(|defs| defs.iter().find(|d| class_def_accepts_named_args(d, args)).cloned())
        })
        .unwrap_or(primary)
}

/// Decide whether the shorthand `Class(...)` form may implicitly dispatch to
/// a static `new` method.
///
/// `new_is_static` means a static FACTORY `new` (static and returning a value;
/// see the call site for why a self-less initializer does not count).
/// For a STATIC `new`, a named argument is an unambiguous field-construction
/// signal.  This is deliberately fail-closed for mixed calls too: field
/// construction owns the validation and reports an unknown field instead of
/// letting an unrelated static factory consume it.  A NON-static `new` is a
/// Python-style initializer (`fn new(label: text): self.label = ...`), which
/// runs against the constructed instance and keeps being auto-called for
/// named arguments (owner ruling 2026-09-27; spec
/// struct_literal_not_routed_to_static_new_spec).  Positional construction
/// keeps the historical exact-arity policy.  An injection marker may fill
/// missing parameters, but it cannot make an over-arity call compatible.
fn should_implicitly_call_new(
    has_named_arg: bool,
    new_is_static: bool,
    supplied_arg_count: usize,
    new_param_count: usize,
    has_inject: bool,
) -> bool {
    if has_named_arg && new_is_static {
        return false;
    }

    supplied_arg_count == new_param_count || (has_inject && supplied_arg_count < new_param_count)
}

pub(crate) fn instantiate_class(
    class_name: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Diagram tracing for class instantiation
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_method(class_name, "new");
    }

    // Standalone unit constructor `Name(raw)` / `Name(value: raw)`: same
    // Value::Unit as the `raw_sfx` literal, not the record-class object, so
    // both construction forms agree. Bug:
    // unit_from_primitive_construction_unsupported_runtime_2026-11-15.
    if args.len() == 1 && args[0].name.as_deref().map_or(true, |n| n == "value") {
        if let Some(suffix) = crate::interpreter_unit::standalone_unit_suffix(class_name) {
            let raw = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
            return crate::interpreter_unit::construct_standalone_unit(class_name, &suffix, raw)
                .map_err(|msg| CompileError::semantic_with_context(msg, ErrorContext::new().with_code(codes::TYPE_MISMATCH)));
        }
    }

    let class_def = crate::interpreter::resolve_class_in_scope(classes, class_name)?.ok_or_else(|| {
        let available_classes: Vec<&str> = classes.keys().map(|s| s.as_str()).collect();
        let suggestion = if !available_classes.is_empty() {
            typo::suggest_name(class_name, available_classes.clone())
        } else {
            None
        };

        let mut ctx = ErrorContext::new()
            .with_code(codes::UNKNOWN_CLASS)
            .with_help("check that the class is defined or imported in this scope");

        if let Some(best_match) = suggestion {
            ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
        }

        CompileError::semantic_with_context(format!("class `{}` not found in this scope", class_name), ctx)
    })?;

    // Structural disambiguation across colliding type names. The interpreter's
    // flat class registry is keyed by bare name (last-write-wins), so two modules
    // that both define e.g. `struct CompileOptions` shadow each other. If the
    // registered def doesn't have all the fields this literal sets, pick a
    // same-named overload whose fields do. Only rescues constructions that would
    // otherwise fail, so it cannot change the result of an already-valid literal.
    let class_def = pick_fitting_class_def(class_name, class_def, args);
    instantiate_class_with_def(class_name, class_def, args, env, functions, classes, enums, impl_methods)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn instantiate_class_with_def(
    class_name: &str,
    class_def: Arc<ClassDef>,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_method(class_name, "new");
    }
    // A class renamed to its owner-exact symbol (same-named classes of several
    // flattened modules) names its instances by that symbol, so method dispatch
    // on the instance reaches this owner's bodies from any module.
    let owner_exact_name;
    let class_name: &str = if class_def.name != class_name
        && class_def.name.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX)
    {
        owner_exact_name = class_def.name.clone();
        &owner_exact_name
    } else {
        class_name
    };
    static DBG_COLLISION_INST: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *DBG_COLLISION_INST.get_or_init(|| std::env::var("SIMPLE_DBG_COLLISION").is_ok()) {
        eprintln!(
            "[DBG INST] call_name={} picked_def={} def_fields=[{}] args=[{}]",
            class_name,
            class_def.name,
            class_def
                .fields
                .iter()
                .map(|f| f.name.as_str())
                .collect::<Vec<_>>()
                .join(","),
            args.iter().filter_map(|a| a.name.clone()).collect::<Vec<_>>().join(",")
        );
    }

    let mut fields: HashMap<String, Value> = HashMap::new();
    let declaring_module = class_def
        .fields
        .iter()
        .any(|field| field.default.is_some())
        .then(|| crate::interpreter::class_declaring_module(&class_def))
        .flatten();
    for field in &class_def.fields {
        let (val, default_init) = if let Some(default_expr) = &field.default {
            (
                super::function_exec::evaluate_default(
                    default_expr,
                    declaring_module.as_ref(),
                    None,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?,
                Some(default_expr),
            )
        } else {
            (undefaulted_field_fill(&field.ty, class_def.is_value_type), None)
        };
        // Declared-type boundary: a `u64`/`u32`/... field holds `Value::UInt`
        // and a `bool` field initialized by `.?` holds `Value::Bool` from
        // construction on, matching a typed local (`coerce_to_declared_field_init_of`).
        let val = crate::interpreter::coerce_to_declared_field_init_of(&class_def, &field.name, val, default_init);
        fields.insert(field.name.clone(), val);
    }

    // Check if we should call the `new` method
    // Only call `new()` if it has special attributes like #[inject]
    // Otherwise, do field-based construction
    let already_in_new = IN_NEW_METHOD.with(|set| set.borrow().contains(class_name));

    if let Some(new_method) = class_def.methods.iter().find(|m| m.name == METHOD_NEW) {
        // Auto-call new() for Python-style construction: ClassName() calls ClassName.new()
        // Skip if we're already inside new() to prevent infinite recursion
        //
        // Call new() if:
        // 1. Exact arg count match, OR
        // 2. Has @inject / @sys_inject marker (missing args will be injected via DI)
        let new_param_count = new_method.params.len();
        let has_inject = has_inject_attr(new_method);
        let has_named_arg = args.iter().any(|arg| arg.name.is_some());
        // A static `new` is a FACTORY only when it returns a value. Since
        // df9f0ef20ca the parser marks every self-less `fn new(...)` static, so
        // a Python-style initializer (`fn new(label: text): self.label = ...`,
        // no return type) also carries `is_static`; it is not a factory that
        // could hijack a field literal, and keeps being auto-called.
        let new_is_static_factory = new_method.is_static && new_method.return_type.is_some();
        let should_call_new = should_implicitly_call_new(
            has_named_arg,
            new_is_static_factory,
            args.len(),
            new_param_count,
            has_inject,
        );

        if should_call_new && !already_in_new {
            let self_val = Value::aggregate(class_name.to_string(), fields.clone(), class_def.is_value_type);

            let self_mode = SelfMode::SkipSelf;
            let injected = if has_inject_attr(new_method) {
                resolve_injected_args(
                    &new_method.params,
                    args,
                    class_name,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    self_mode,
                )?
            } else {
                HashMap::new()
            };
            let bound = bind_args_with_injected(
                new_method,
                None,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
                self_mode,
                &injected,
            ).map_err(|e| super::arg_binding::name_callee(e, new_method))?;

            // Coverage tracking - enabled via SIMPLE_COVERAGE env var.
            // A `new` body runs through `exec_block_fn` directly rather than
            // `execute_function_body`, so it is the one function-body path the
            // choke-point hook in function_exec.rs cannot see. Record it here,
            // with the same idiom, so a constructor body clears the reporter's
            // called-function gate like every other body.
            if let Some(cov) = crate::coverage::get_global_coverage() {
                cov.lock().unwrap().record_function_call(&new_method.name);
            }

            // Mark this class as currently in its `new` method
            IN_NEW_METHOD.with(|set| set.borrow_mut().insert(class_name.to_string()));

            let _fn_return_guard = crate::interpreter::push_current_fn_return_type(None);
            let _expected_target_guard = crate::interpreter::push_expected_target_type(None);
            let result = with_constructor_env(new_method, env, |local_env| {
                bind_constructor_local(local_env, METHOD_SELF.to_string(), self_val);
                for (k, v) in &fields {
                    bind_constructor_local(local_env, k.clone(), v.clone());
                }
                for (name, val) in bound {
                    bind_constructor_local(local_env, name, val);
                }
                match exec_block_fn(&new_method.body, local_env, functions, classes, enums, impl_methods) {
                    Ok((crate::interpreter::Control::Return(v), _)) => Ok(v),
                    Ok((_, Some(value @ Value::ClassInstance(_)))) if value.aggregate_class() == Some(class_name) => {
                        Ok(value)
                    }
                    // Implicit return: a `new` whose body ends in a bare expression that
                    // constructs its own type (e.g. `SymbolId(id: id)`) returns that value,
                    // like any function — previously its value was discarded and the
                    // default-field `self` returned instead (fields left nil). Restricted
                    // to an own-class object so mutation-style `new` (ending in an
                    // assignment or bare `self`) still returns the mutated `self`.
                    Ok((
                        _,
                        Some(Value::Object {
                            class,
                            fields: obj_fields,
                        }),
                    )) if class == class_name => Ok(Value::Object {
                        class,
                        fields: obj_fields,
                    }),
                    Ok((_, _)) => Ok(local_env
                        .get("self")
                        .cloned()
                        .unwrap_or_else(|| Value::aggregate(class_name.to_string(), fields, class_def.is_value_type))),
                    Err(CompileError::TryError(val) | CompileError::ArmReturn(val)) => Ok(*val),
                    Err(e) => Err(e),
                }
            });

            // Remove from tracking set
            IN_NEW_METHOD.with(|set| set.borrow_mut().remove(class_name));

            return result;
        }
    }

    // Check if class has __init__ method for Python-style initialization
    if let Some(init_method) = class_def.methods.iter().find(|m| m.name == METHOD_INIT) {
        // Create the object with default field values first
        let self_val = Value::aggregate(class_name.to_string(), fields.clone(), class_def.is_value_type);

        // Bind arguments to __init__ parameters (skipping self)
        let self_mode = SelfMode::SkipSelf;
        let bound = super::arg_binding::bind_args(
            init_method,
            None,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
            self_mode,
        ).map_err(|e| super::arg_binding::name_callee(e, init_method))?;
        // Execute __init__ body and return the modified self
        return with_constructor_env(init_method, env, |local_env| {
            bind_constructor_local(local_env, METHOD_SELF.to_string(), self_val);
            for (name, val) in bound {
                bind_constructor_local(local_env, name, val);
            }
            match exec_block(&init_method.body, local_env, functions, classes, enums, impl_methods) {
                Ok(_) | Err(CompileError::TryError(_) | CompileError::ArmReturn(_)) => {}
                Err(e) => return Err(e),
            }
            Ok(local_env
                .get(METHOD_SELF)
                .cloned()
                .unwrap_or_else(|| Value::aggregate(class_name.to_string(), fields, class_def.is_value_type)))
        });
    }

    // Field-based construction
    // Used when there's no `__init__` or `new` method with special attributes.
    //
    // First pass: apply struct spreads. Paren-form functional update
    // `Foo(..base, field: x)` copies every field of `base` before explicit
    // fields override them (identical semantics to the brace-form
    // `Expr::StructInit` spread handled in interpreter/expr/collections.rs).
    // The parser encodes the `..base` spread argument as
    // `Expr::StructSpread(base)` (see `parse_arguments` in
    // parser/src/expressions/helpers.rs).
    //
    // It used to encode it as an unnamed positional prefix range
    // `Expr::Range { start: None, end: Some(base) }`, because `..` is shared
    // with range syntax and the paren form had no spread rule at all. This
    // loop matched THAT shape as a workaround. The parser now produces a real
    // spread node, so the range shape is matched no more — a genuine
    // `f(..n)` prefix range is a range again, and the compiled/native path
    // (which lowered the old shape to `rt_range(0, <tagged object pointer>)`
    // and HUNG materialising billions of elements) is fixed at the source:
    // `doc/08_tracking/bug/struct_spread_paren_form_parses_as_range_2026-08-30.md`.
    for arg in args {
        if arg.name.is_some() {
            continue;
        }
        let base_expr = match &arg.value {
            simple_parser::ast::Expr::StructSpread(base) => base,
            _ => continue,
        };
        let base_val = evaluate_expr(base_expr, env, functions, classes, enums, impl_methods)?;
        match &base_val {
            Value::ClassInstance(instance) => {
                for (k, v) in instance.fields_snapshot() {
                    fields.insert(k, v);
                }
            }
            Value::Object {
                fields: base_fields, ..
            } => {
                for (k, v) in base_fields.as_ref() {
                    fields.insert(k.clone(), v.clone());
                }
            }
            Value::Dict(base_map) => {
                for (k, v) in base_map.iter() {
                    fields.insert(k.clone(), v.clone());
                }
            }
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("struct spread (..) requires an object or dict value as base");
                return Err(CompileError::semantic_with_context(
                    format!(
                        "type mismatch: struct spread requires object or dict, got {}",
                        base_val.type_name()
                    ),
                    ctx,
                ));
            }
        }
    }

    // Second pass: explicit named/positional fields override any spread values.
    //
    // A positional argument fills the next field NOT already claimed by a named
    // argument anywhere in the call. Without the skip, `Point(x: 10, y)` bound
    // the trailing positional to field 0 (`x`, overwriting it) and left `y` at
    // its default 0 — see test/feature/usage/struct_shorthand_spec.spl.
    let named_fields: std::collections::HashSet<&str> = args.iter().filter_map(|a| a.name.as_deref()).collect();
    let has_spread = args
        .iter()
        .any(|a| a.name.is_none() && matches!(&a.value, simple_parser::ast::Expr::StructSpread(_)));
    let mut check_pos_idx = 0usize;
    let mut supplied_fields: std::collections::HashSet<&str> = named_fields.clone();
    for arg in args {
        if arg.name.is_none() && matches!(&arg.value, simple_parser::ast::Expr::StructSpread(_)) {
            continue;
        }
        if let Some(name) = &arg.name {
            if let Some(field) = class_def.fields.iter().find(|f| &f.name == name) {
                crate::impl_duplicate_check::check_declared_integer_literal(Some(&field.ty), &arg.value)
                    .map_err(CompileError::semantic)?;
            }
        } else {
            while check_pos_idx < class_def.fields.len()
                && named_fields.contains(class_def.fields[check_pos_idx].name.as_str())
            {
                check_pos_idx += 1;
            }
            if let Some(field) = class_def.fields.get(check_pos_idx) {
                crate::impl_duplicate_check::check_declared_integer_literal(Some(&field.ty), &arg.value)
                    .map_err(CompileError::semantic)?;
                supplied_fields.insert(field.name.as_str());
                check_pos_idx += 1;
            }
        }
    }
    if !has_spread {
        for field in &class_def.fields {
            if !supplied_fields.contains(field.name.as_str()) {
                if let Some(default_expr) = &field.default {
                    crate::impl_duplicate_check::check_declared_integer_literal(Some(&field.ty), default_expr)
                        .map_err(CompileError::semantic)?;
                }
            }
        }
    }
    let mut positional_idx = 0;
    for arg in args {
        // Struct-spread arguments were consumed in the first pass above.
        if arg.name.is_none() && matches!(&arg.value, simple_parser::ast::Expr::StructSpread(_)) {
            continue;
        }
        let target_field_ty = if let Some(name) = &arg.name {
            class_def.fields.iter().find(|f| &f.name == name).map(|f| &f.ty)
        } else {
            let mut probe = positional_idx;
            while probe < class_def.fields.len()
                && named_fields.contains(class_def.fields[probe].name.as_str())
            {
                probe += 1;
            }
            class_def.fields.get(probe).map(|f| &f.ty)
        }
        .map(crate::interpreter::resolve_declared_type_alias)
        .filter(|ty| matches!(ty, Type::Simple(n) if n == "bool") || matches!(ty, Type::Array { .. }));
        let val = {
            let _field_target = crate::interpreter::push_expected_target_type(target_field_ty);
            evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?
        };
        if let Some(name) = &arg.name {
            if !fields.contains_key(name) {
                // E1012 - Undefined Field
                let available_fields: Vec<&str> = fields.keys().map(|s| s.as_str()).collect();
                let suggestion = if !available_fields.is_empty() {
                    typo::suggest_name(name, available_fields.clone())
                } else {
                    None
                };

                let mut ctx = ErrorContext::new()
                    .with_code(codes::UNDEFINED_FIELD)
                    .with_help("check the field name and class definition");

                if let Some(best_match) = suggestion {
                    ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
                }

                if !available_fields.is_empty() && available_fields.len() <= 5 {
                    let fields_list = available_fields.join(", ");
                    ctx = ctx.with_note(format!("available fields: {}", fields_list));
                }

                static DBG_COLLISION_INST: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *DBG_COLLISION_INST.get_or_init(|| std::env::var("SIMPLE_DBG_COLLISION").is_ok()) {
                    eprintln!(
                        "[DBG CONSTRUCT-ERR] call_name={} picked_def={} missing_field={} def_fields=[{}]",
                        class_name,
                        class_def.name,
                        name,
                        class_def
                            .fields
                            .iter()
                            .map(|f| f.name.as_str())
                            .collect::<Vec<_>>()
                            .join(",")
                    );
                }
                return Err(CompileError::semantic_with_context(
                    format!(
                        "class `{}` has no field named `{}`",
                        crate::interpreter::flatten_owner_source_name(&class_name),
                        name
                    ),
                    ctx,
                ));
            }
            let val = crate::interpreter::coerce_to_declared_field_init_of(
                &class_def,
                name,
                val,
                Some(&arg.value),
            );
            fields.insert(name.clone(), val);
        } else {
            while positional_idx < class_def.fields.len()
                && named_fields.contains(class_def.fields[positional_idx].name.as_str())
            {
                positional_idx += 1;
            }
            if positional_idx < class_def.fields.len() {
                let field_name = &class_def.fields[positional_idx].name;
                let val = crate::interpreter::coerce_to_declared_field_init_of(
                    &class_def,
                    field_name,
                    val,
                    Some(&arg.value),
                );
                fields.insert(field_name.clone(), val);
                positional_idx += 1;
                continue;
            }
            // E1023 - Invalid Struct Literal
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_STRUCT_LITERAL)
                .with_help(format!(
                    "class `{}` expects {} field(s)",
                    class_name,
                    class_def.fields.len()
                ))
                .with_note(format!("provided {} positional argument(s)", args.len()));
            return Err(CompileError::semantic_with_context(
                format!("too many arguments for class `{}` constructor", class_name),
                ctx,
            ));
        }
    }

    Ok(Value::aggregate(
        class_name.to_string(),
        fields,
        class_def.is_value_type,
    ))
}

/// Runs a constructor body with a frame of the module that declares it, as any
/// other method body runs. A class declared in a block has no declaring module:
/// its body may name locals of the constructing frame, so it runs over a copy.
fn with_constructor_env<R>(constructor: &FunctionDef, env: &mut Env, body: impl FnOnce(&mut Env) -> R) -> R {
    match super::function_exec::function_module_owner(constructor) {
        Some(owner) => super::function_exec::with_definition_env(Some(&owner), &Env::shared_empty(), env, |local_env| {
            super::function_exec::mark_nodes_locals(&constructor.body.statements, local_env);
            body(local_env)
        }),
        None => body(&mut env.clone()),
    }
}

/// Binds a parameter, a field or `self` of a constructor. It is a local of that
/// frame: a module variable of the same name is not written.
fn bind_constructor_local(env: &mut Env, name: String, value: Value) {
    env.mark_local(name.as_str());
    env.insert(name, value);
}

fn has_inject_attr(method: &FunctionDef) -> bool {
    let has_attribute = method
        .attributes
        .iter()
        .any(|attr| attr.name == "inject" || attr.name == "sys_inject");
    let has_decorator = method.decorators.iter().any(|decorator| match &decorator.name {
        simple_parser::ast::Expr::Identifier(name) => name == "inject" || name == "sys_inject",
        _ => false,
    });
    let has_param_inject = method.params.iter().any(|param| param.inject);

    has_attribute || has_decorator || has_param_inject
}

/// Clear class instantiation thread-local state.
///
/// This should be called between test runs to prevent memory leaks.
pub fn clear_class_instantiation_state() {
    IN_NEW_METHOD.with(|cell| cell.borrow_mut().clear());
}

#[cfg(test)]
mod tests {
    use super::should_implicitly_call_new;

    // Arguments: (has_named_arg, new_is_static, supplied, new_params, has_inject)

    #[test]
    fn implicit_new_route_rejects_every_named_shape_for_static_new() {
        assert!(!should_implicitly_call_new(true, true, 1, 1, false));
        assert!(!should_implicitly_call_new(true, true, 2, 2, false));
        assert!(!should_implicitly_call_new(true, true, 1, 2, true));
    }

    #[test]
    fn implicit_new_route_auto_calls_non_static_python_style_new_with_named_args() {
        // `class C: label: text; fn new(label: text): self.label = label + "!"`
        // `C(label: "hi")` must run the initializer (label == "hi!").
        assert!(should_implicitly_call_new(true, false, 1, 1, false));
        assert!(should_implicitly_call_new(true, false, 2, 2, false));
        assert!(!should_implicitly_call_new(true, false, 3, 2, false));
    }

    #[test]
    fn implicit_new_route_preserves_positional_exact_arity() {
        for is_static in [true, false] {
            assert!(should_implicitly_call_new(false, is_static, 2, 2, false));
            assert!(!should_implicitly_call_new(false, is_static, 1, 2, false));
            assert!(!should_implicitly_call_new(false, is_static, 3, 2, false));
        }
    }

    #[test]
    fn implicit_new_route_allows_only_compatible_injection_arity() {
        for is_static in [true, false] {
            assert!(should_implicitly_call_new(false, is_static, 0, 2, true));
            assert!(should_implicitly_call_new(false, is_static, 1, 2, true));
            assert!(should_implicitly_call_new(false, is_static, 2, 2, true));
            assert!(!should_implicitly_call_new(false, is_static, 3, 2, true));
        }
    }
}

/// Default value for an initializer-less module `var`/`val` of a named type
/// (owner decision 2026-11-09, bug
/// noinit_module_var_nonlocal_type_nil_fallback_needs_hir_zero_2026-11-09):
/// an enum defaults to its FIRST variant, a class/struct to its default
/// construction with every undefaulted field zero-filled (scalars 0/false/0.0,
/// `text` "", arrays empty, nested enum/class recursively). `None` when the
/// type is not a known class or enum (the caller keeps its existing contract)
/// or the first enum variant carries a payload (no safe default exists).
pub(crate) fn noinit_named_type_default(
    ty: &Type,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Option<Value> {
    noinit_named_type_default_depth(ty, env, functions, classes, enums, impl_methods, 0)
}

fn noinit_named_type_default_depth(
    ty: &Type,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    depth: usize,
) -> Option<Value> {
    if depth > 8 {
        return None;
    }
    let name = match ty {
        Type::Simple(name) => name.as_str(),
        Type::Generic { name, .. } => name.as_str(),
        _ => return None,
    };
    let enum_def_opt = enums
        .get(name)
        .cloned()
        .or_else(|| crate::interpreter::owner_module_enum(name))
        .or_else(|| crate::interpreter::GLOBAL_ENUMS.with(|cell| cell.borrow().get(name).cloned()));
    if let Some(enum_def) = enum_def_opt {
        let first = enum_def.variants.first()?;
        if first.fields.as_ref().is_some_and(|f| !f.is_empty()) {
            return None;
        }
        return Some(Value::Enum {
            enum_name: enum_def.name.clone(),
            variant: first.name.clone(),
            payload: None,
        });
    }
    let class_def = crate::interpreter::resolve_class_in_scope(classes, name).ok().flatten()?;
    let value = instantiate_class(name, &[], env, functions, classes, enums, impl_methods).ok()?;
    // Zero-fill the fields `instantiate_class` left nil (undefaulted fields of
    // a non-value-type class), by declared field type.
    let mut zero_fields: Vec<(String, Value)> = Vec::new();
    for field in &class_def.fields {
        if field.default.is_some() {
            continue;
        }
        if let Some(z) = noinit_zero_for_type(&field.ty, env, functions, classes, enums, impl_methods, depth + 1) {
            zero_fields.push((field.name.clone(), z));
        }
    }
    match value {
        Value::ClassInstance(instance) => {
            for (fname, z) in zero_fields {
                let is_nil = instance.with_fields(|f| matches!(f.get(&fname), Some(Value::Nil)));
                if is_nil {
                    instance.set_field(fname, z);
                }
            }
            Some(Value::ClassInstance(instance))
        }
        Value::Object { class, fields } => {
            let mut map: HashMap<String, Value> = fields.as_ref().clone();
            for (fname, z) in zero_fields {
                if matches!(map.get(&fname), Some(Value::Nil)) {
                    map.insert(fname, z);
                }
            }
            Some(Value::Object {
                class,
                fields: Arc::new(map),
            })
        }
        other => Some(other),
    }
}

fn noinit_zero_for_type(
    ty: &Type,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    depth: usize,
) -> Option<Value> {
    match ty {
        Type::Simple(name) => match name.as_str() {
            "text" | "str" | "String" => Some(Value::text(String::new())),
            _ => {
                let scalar = undefaulted_field_fill(ty, true);
                if !matches!(scalar, Value::Nil) {
                    return Some(scalar);
                }
                noinit_named_type_default_depth(ty, env, functions, classes, enums, impl_methods, depth)
            }
        },
        Type::Array { size: None, .. } => Some(Value::array(Vec::<Value>::new())),
        Type::Generic { .. } => noinit_named_type_default_depth(ty, env, functions, classes, enums, impl_methods, depth),
        _ => None,
    }
}
