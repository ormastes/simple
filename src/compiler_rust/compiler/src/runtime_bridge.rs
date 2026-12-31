//! Bridge between RuntimeValue and interpreter Values.
//!
//! This module provides conversion functions between RuntimeValue (used by compiled code)
//! and interpreter Value types. It also provides conversions through BridgeValue.

use simple_parser::ast::{EnumDef, EnumField, Type};
use simple_runtime::RuntimeValue;

use crate::codegen::shared::enum_runtime_type_id;
use crate::interpreter::interpreter_extern::enum_sffi::{enum_by_runtime_id, enum_definition};
use crate::value::Value;
use crate::value_bridge::{bridge_tags, BridgeValue};

// ============================================================================
// Conversion: RuntimeValue <-> BridgeValue
// ============================================================================

impl From<RuntimeValue> for BridgeValue {
    fn from(rv: RuntimeValue) -> Self {
        use simple_runtime::value::tags as rt_tags;

        match rv.tag() {
            rt_tags::TAG_INT => BridgeValue::int(rv.as_int()),
            rt_tags::TAG_FLOAT => BridgeValue::float(rv.as_float()),
            rt_tags::TAG_SPECIAL => {
                let payload = rv.payload();
                match payload {
                    rt_tags::SPECIAL_NIL => BridgeValue::nil(),
                    rt_tags::SPECIAL_TRUE => BridgeValue::bool(true),
                    rt_tags::SPECIAL_FALSE => BridgeValue::bool(false),
                    _ => BridgeValue::symbol(&format!("symbol_{}", payload)),
                }
            }
            rt_tags::TAG_HEAP => {
                // For heap objects, we'd need to decode the actual type
                // For now, return a placeholder
                BridgeValue {
                    tag: bridge_tags::OBJECT,
                    payload: rv.to_raw(),
                    extended: std::ptr::null_mut(),
                }
            }
            _ => BridgeValue::nil(),
        }
    }
}

impl From<BridgeValue> for RuntimeValue {
    fn from(bv: BridgeValue) -> Self {
        match bv.tag {
            bridge_tags::NIL => RuntimeValue::NIL,
            bridge_tags::INT => RuntimeValue::from_int(bv.payload as i64),
            bridge_tags::FLOAT => RuntimeValue::from_float(f64::from_bits(bv.payload)),
            bridge_tags::BOOL => RuntimeValue::from_bool(bv.payload != 0),
            // Complex types can't be directly converted to RuntimeValue
            // They need heap allocation which we don't do here
            _ => RuntimeValue::NIL,
        }
    }
}

// ============================================================================
// Direct Value <-> RuntimeValue conversion (for simple types)
// ============================================================================

/// Strip module and flattening prefixes from a type name.
fn strip_type_prefix(name: &str) -> &str {
    let unflattened = name
        .rsplit_once("__")
        .filter(|(prefix, _)| prefix.starts_with("__spl_flat_"))
        .map_or(name, |(_, tail)| tail);
    unflattened.rsplit(['.', ':']).next().unwrap_or(unflattened)
}

/// Follow type aliases (`type Alias = Target`, `alias Alias = Target`) and
/// capability wrappers with a bounded hop count to guard against cycles.
fn resolve_type_alias<'a>(ty: &'a Type) -> std::borrow::Cow<'a, Type> {
    let mut current: std::borrow::Cow<'a, Type> = std::borrow::Cow::Borrowed(ty);
    for _ in 0..16 {
        match current.as_ref() {
            Type::Capability { inner, .. } => {
                current = std::borrow::Cow::Owned((**inner).clone());
            }
            Type::Simple(name) => {
                if let Some(target) = crate::interpreter_sffi::interp_type_alias(name) {
                    current = std::borrow::Cow::Owned(target);
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    current
}

/// True when `ty` (after following type aliases) is a scalar float (`f64`,
/// `f32`, `float`, `Float`) stored as raw IEEE-754 `f64` bits inside a
/// single-field enum payload slot.
fn type_is_raw_enum_float(ty: &Type) -> bool {
    let resolved = resolve_type_alias(ty);
    matches!(
        resolved.as_ref(),
        Type::Simple(name) if matches!(name.as_str(), "f64" | "f32" | "float" | "Float")
    )
}

/// Substitute generic type parameters in `ty` using `bindings`.
fn substitute_type(ty: &Type, bindings: &std::collections::HashMap<&str, &Type>) -> Type {
    if bindings.is_empty() {
        return ty.clone();
    }
    match ty {
        Type::Simple(name) => bindings
            .get(name.as_str())
            .map(|&bound| bound.clone())
            .unwrap_or_else(|| ty.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| substitute_type(a, bindings)).collect(),
        },
        Type::Capability { capability, inner } => Type::Capability {
            capability: *capability,
            inner: Box::new(substitute_type(inner, bindings)),
        },
        Type::Pointer { kind, inner } => Type::Pointer {
            kind: *kind,
            inner: Box::new(substitute_type(inner, bindings)),
        },
        Type::Tuple(items) => Type::Tuple(items.iter().map(|t| substitute_type(t, bindings)).collect()),
        Type::LabeledTuple(fields) => Type::LabeledTuple(
            fields
                .iter()
                .map(|f| simple_parser::ast::TupleTypeField {
                    label: f.label.clone(),
                    ty: substitute_type(&f.ty, bindings),
                })
                .collect(),
        ),
        Type::Array { element, size } => Type::Array {
            element: Box::new(substitute_type(element, bindings)),
            size: size.clone(),
        },
        Type::Optional(inner) => Type::Optional(Box::new(substitute_type(inner, bindings))),
        Type::Union(variants) => Type::Union(variants.iter().map(|t| substitute_type(t, bindings)).collect()),
        other => other.clone(),
    }
}

/// Convert an interpreter Value to a RuntimeValue (one level; see `value_to_runtime`).
fn value_to_runtime_inner(v: &Value) -> RuntimeValue {
    value_to_runtime_inner_typed(v, None)
}

/// Convert an interpreter Value to a RuntimeValue using optional expected AST
/// type context so `Result<f64, _>`, generic enums instantiated with float
/// types, and nested containers match compiled payload layouts while keeping
/// `any`-typed payloads tagged.
fn value_to_runtime_inner_typed(v: &Value, expected_ty: Option<&Type>) -> RuntimeValue {
    let resolved_expected = expected_ty.map(resolve_type_alias);
    match v {
        Value::Nil => RuntimeValue::NIL,
        Value::Int(i) => RuntimeValue::from_int(*i),
        Value::UInt { value, .. } => RuntimeValue::from_u64(*value),
        Value::Float(f) => RuntimeValue::from_float(*f),
        Value::Float32(f) => RuntimeValue::from_float(*f as f64),
        Value::Bool(b) => RuntimeValue::from_bool(*b),
        Value::Str(s) => simple_runtime::value::rt_string_new(s.as_ptr(), s.len() as u64),
        Value::StrBytes(s) => simple_runtime::value::rt_string_new(s.as_ptr(), s.len() as u64),
        Value::Symbol(s) => simple_runtime::value::rt_string_new(s.as_ptr(), s.len() as u64),
        Value::Array(items) | Value::FrozenArray(items) => {
            let elem_ty = match resolved_expected.as_deref() {
                Some(Type::Array { element, .. }) => Some(element.as_ref()),
                Some(Type::Generic { name, args })
                    if matches!(strip_type_prefix(name), "Array" | "List") && args.len() == 1 =>
                {
                    Some(&args[0])
                }
                _ => None,
            };
            values_to_runtime_array_typed(items.iter().map(|item| (item, elem_ty)))
        }
        Value::FixedSizeArray { data, .. } => {
            let elem_ty = match resolved_expected.as_deref() {
                Some(Type::Array { element, .. }) => Some(element.as_ref()),
                _ => None,
            };
            values_to_runtime_array_typed(data.iter().map(|item| (item, elem_ty)))
        }
        // Packed `[u8]` (`rt_bytes_alloc` and the other runtime byte
        // allocators) is the same `[u8]` as a boxed array of `u8` values and
        // must cross the bridge as one. It used to fall through to the `NIL`
        // wildcard below, so a JIT'd `var a = rt_bytes_alloc(4)` read
        // `a.len() == 0` and the next `a[i] = b` stored through NIL and
        // crashed with SIGSEGV
        // (doc/08_tracking/bug/packed_byte_array_write_span_noop_2026-10-05.md).
        // It must cross as a PACKED runtime byte array (one memcpy), not one
        // heap-boxed `UInt` RuntimeValue per byte: native `[u8]` reads take the
        // element as a raw byte, so the boxed pointer bits read back as
        // garbage (`rt_bytes_alloc(8)` gave 161,97,129,...) and a 1 MiB buffer
        // cost ~1M heap allocations (239 MB peak)
        // (doc/08_tracking/bug/interpreter_bytes_u64_false_green_memory_2026-08-11.md).
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => {
            if bytes.is_empty() {
                simple_runtime::value::rt_byte_array_new(0)
            } else {
                // SAFETY: `bytes` is a live slice of `bytes.len()` bytes for the call.
                unsafe { simple_runtime::value::rt_bytes_from_raw(bytes.as_ptr() as i64, bytes.len() as i64) }
            }
        }
        // A tuple must marshal to a runtime tuple (not an array) so it is
        // byte-identical to a natively-constructed tuple and reads correctly via
        // `rt_tuple_get`/destructuring when an extern's tuple result is kept boxed
        // across the interpreter bridge (see compile_interp_call).
        Value::Tuple(data) => {
            let elem_tys = match resolved_expected.as_deref() {
                Some(Type::Tuple(tys)) => Some(tys.as_slice()),
                _ => None,
            };
            values_to_runtime_tuple_typed(
                data.iter()
                    .enumerate()
                    .map(|(i, item)| (item, elem_tys.and_then(|tys| tys.get(i)))),
            )
        }
        Value::LabeledTuple { values, .. } => {
            let field_tys = match resolved_expected.as_deref() {
                Some(Type::LabeledTuple(fields)) => Some(fields.as_slice()),
                _ => None,
            };
            values_to_runtime_array_typed(
                values
                    .iter()
                    .enumerate()
                    .map(|(i, item)| (item, field_tys.and_then(|fs| fs.get(i).map(|f| &f.ty)))),
            )
        }
        // Enum values cross the interpreter/native boundary as the same boxed
        // RuntimeEnum ABI used by native constructors and match checks. Type
        // IDs come from the shared helper: Option and Result have reserved IDs,
        // while user enum names retain the established hash-based identity.
        // The discriminant is the owning enum's declared index (#6953).
        Value::Enum {
            enum_name,
            variant,
            payload,
        } => {
            let enum_id = enum_runtime_type_id(enum_name);
            let discriminant =
                crate::interpreter::interpreter_extern::enum_sffi::interpreter_enum_discriminant(enum_name, variant);
            // Only a user enum has a declaration; Option and Result do not.
            let def = (enum_id >= 2).then(|| enum_definition(enum_name)).flatten();
            let fields = def
                .as_ref()
                .and_then(|def| def.variants.iter().find(|candidate| candidate.name == *variant))
                .and_then(|variant| variant.fields.as_deref())
                .unwrap_or_default();
            simple_runtime::value::register_enum_display_name(
                enum_id,
                discriminant,
                enum_name,
                variant,
                (fields.len() as u32).max(u32::from(payload.is_some())),
            );
            let single_field_ty: Option<Type> = match enum_id {
                0 => match resolved_expected.as_deref() {
                    Some(Type::Generic { name, args }) if strip_type_prefix(name) == "Result" => {
                        if variant == "Ok" {
                            args.first().cloned()
                        } else if variant == "Err" {
                            args.get(1).cloned()
                        } else {
                            None
                        }
                    }
                    _ => None,
                },
                1 => {
                    if variant == "Some" {
                        match resolved_expected.as_deref() {
                            Some(Type::Optional(inner)) => Some((**inner).clone()),
                            Some(Type::Generic { name, args }) if strip_type_prefix(name) == "Option" => {
                                args.first().cloned()
                            }
                            _ => None,
                        }
                    } else {
                        None
                    }
                }
                _ => def.as_ref().and_then(|def| {
                    if fields.len() != 1 {
                        return None;
                    }
                    if def.generic_params.is_empty() {
                        Some(fields[0].ty.clone())
                    } else {
                        let bindings: std::collections::HashMap<&str, &Type> = match resolved_expected.as_deref() {
                            Some(Type::Generic { args, .. }) if args.len() == def.generic_params.len() => def
                                .generic_params
                                .iter()
                                .zip(args.iter())
                                .map(|(p, a)| (p.as_str(), a))
                                .collect(),
                            _ => std::collections::HashMap::new(),
                        };
                        Some(substitute_type(&fields[0].ty, &bindings))
                    }
                }),
            };
            // Option keeps its tagged HeapFloat form (compatible with both
            // Option<f64> via rt_option_float_bits and Option<any>). Result and
            // user/generic enums store single scalar float payloads as raw
            // IEEE-754 f64 bits stamped with RT_ENUM_FLAG_RAW_F64_PAYLOAD via
            // rt_enum_new_raw_f64, while `any`-typed payloads stay tagged.
            let raw_f64 = enum_id != 1 && single_field_ty.as_ref().is_some_and(type_is_raw_enum_float);
            let is_raw_float_payload = raw_f64
                && matches!(
                    payload.as_deref(),
                    Some(Value::Float(_) | Value::Float32(_) | Value::Int(_))
                );
            // Raw f64 payloads take priority so a user variant named `None`
            // carrying a single float payload never drops
            // `RT_ENUM_FLAG_RAW_F64_PAYLOAD` or aliases unit singletons.
            let new_enum = if is_raw_float_payload {
                simple_runtime::value::rt_enum_new_raw_f64
            } else if variant == "None" && enum_id >= 2 {
                simple_runtime::value::rt_enum_new_none
            } else {
                simple_runtime::value::rt_enum_new
            };
            let payload = match payload.as_deref() {
                None => RuntimeValue::NIL,
                // Several fields are an array in compiled code, not a tuple.
                Some(Value::Tuple(parts)) if fields.len() > 1 => {
                    let bindings: std::collections::HashMap<&str, &Type> =
                        match (def.as_ref(), resolved_expected.as_deref()) {
                            (Some(def), Some(Type::Generic { args, .. }))
                                if !def.generic_params.is_empty() && args.len() == def.generic_params.len() =>
                            {
                                def.generic_params
                                    .iter()
                                    .zip(args.iter())
                                    .map(|(p, a)| (p.as_str(), a))
                                    .collect()
                            }
                            _ => std::collections::HashMap::new(),
                        };
                    let field_tys: Vec<Type> = fields.iter().map(|f| substitute_type(&f.ty, &bindings)).collect();
                    values_to_runtime_array_typed(parts.iter().enumerate().map(|(i, v)| (v, field_tys.get(i))))
                }
                Some(value @ (Value::Float(_) | Value::Float32(_) | Value::Int(_))) if raw_f64 => {
                    let number = match value {
                        Value::Float(number) => *number,
                        Value::Float32(number) => f64::from(*number),
                        Value::Int(number) => *number as f64,
                        _ => unreachable!("only numbers reach this arm"),
                    };
                    if def.as_ref().is_some_and(|def| def.generic_params.is_empty()) {
                        simple_runtime::value::rt_enum_register_raw_f64_payload(enum_id, discriminant);
                    }
                    RuntimeValue::from_raw(number.to_bits())
                }
                Some(value) => value_to_runtime_inner_typed(value, single_field_ty.as_ref()),
            };
            new_enum(enum_id, discriminant, payload)
        }
        // A Dict must marshal to a real native `RuntimeDict` heap object (not
        // NIL) so a composite (Dict/Map) return value that is forced through
        // the interpreter bridge (`InterpCall` — e.g. via a TryOperator or
        // PatternMatch fallback reason unrelated to the value's own type)
        // round-trips correctly to native `Dict.len()` / `Dict.contains_key()`
        // / indexing on the caller side.
        //
        // Root cause of the S68/S71 "composite-return InterpCall" gap: this
        // match had NO arm for `Value::Dict`/`Value::FrozenDict`, so it fell
        // through to the wildcard `_ => RuntimeValue::NIL` below, silently
        // discarding the entire dict. `compile_interp_call` in
        // codegen/instr/core.rs already keeps composite results boxed
        // correctly (no codegen change needed) — the corruption happened
        // upstream, here, before the boxed RuntimeValue was ever handed back
        // to compiled code. `rt_dict_len(NIL)` returns -1, matching the
        // originally reported symptom exactly.
        //
        // The interpreter's `Value::Dict` (`Arc<HashMap<String, Value>>`) and
        // the native `RuntimeDict` are separate heap allocations with
        // different memory layouts — there is no shared underlying object to
        // extract a pointer/tag from, so identity cannot be preserved across
        // this boundary. This is necessarily a copy (mirrors the existing
        // `values_to_runtime_array`/`values_to_runtime_tuple` marshaling
        // above), which is correct for a *return value*: the interpreter-side
        // dict is a fresh, uniquely-owned object with no other alias, so a
        // deep copy loses no shared-mutation semantics.
        Value::Dict(map) | Value::FrozenDict(map) => {
            let val_ty = match resolved_expected.as_deref() {
                Some(Type::Generic { name, args })
                    if matches!(strip_type_prefix(name), "Dict" | "Map") && args.len() == 2 =>
                {
                    Some(&args[1])
                }
                _ => None,
            };
            values_to_runtime_dict_typed(map.iter(), val_ty)
        }
        // Struct values and class instances: when the active compiled module
        // (SMF / hybrid lane) registered a compiled field layout for this type,
        // allocate a real `rt_struct_alloc_typed` block with the exact native
        // field offsets (and vtable header when present) so compiled callers
        // read the fields directly without corrupting memory
        // (`seed_smf_struct_crossing_corrupts_memory_2026-12-23`). Otherwise
        // fall back to `object_bridge` (`RuntimeObject`) for generic bridge
        // round-tripping.
        Value::Object { class, fields } => {
            compiled_struct_bridge::try_struct_to_runtime(class, fields, resolved_expected.as_deref())
                .unwrap_or_else(|| object_bridge::struct_to_runtime(class, fields))
        }
        Value::ClassInstance(instance) => {
            compiled_struct_bridge::try_class_to_runtime(instance, resolved_expected.as_deref())
                .unwrap_or_else(|| object_bridge::class_to_runtime(instance))
        }
        // A trait object carrying a compiled struct/class whose layout and
        // vtable pointer are registered marshals as that compiled struct
        // (whose offset 0 already holds the vtable pointer). Any other trait
        // object stays a fail-closed bridge error.
        Value::TraitObject { inner, .. } => {
            if let Some(rv) = compiled_struct_bridge::try_trait_inner_to_runtime(inner) {
                rv
            } else {
                record_bridge_error(
                    "a value of the type trait object cannot cross out of the interpreter".to_string(),
                );
                RuntimeValue::NIL
            }
        }
        other => {
            record_bridge_error(format!(
                "a value of the type {} cannot cross out of the interpreter",
                other.type_name()
            ));
            RuntimeValue::NIL
        }
    }
}

/// Marshal an interpreter value to a runtime value at the top of a bridge
/// crossing. Nested values recurse through `value_to_runtime_inner` so the
/// per-crossing alias/cycle memo lives exactly as long as one crossing.
pub fn value_to_runtime(v: &Value) -> RuntimeValue {
    value_to_runtime_with_type(v, None)
}

/// Marshal an interpreter value to a runtime value with optional expected AST
/// type context (for example the return type of an interpreted function called
/// across the SMF/hybrid boundary).
pub fn value_to_runtime_with_type(v: &Value, expected_ty: Option<&Type>) -> RuntimeValue {
    object_bridge::with_crossing(|| {
        compiled_struct_bridge::with_crossing(|| value_to_runtime_inner_typed(v, expected_ty))
    })
}

/// Convert a RuntimeValue to an interpreter Value at the top of a bridge
/// crossing (see `value_to_runtime`).
pub fn runtime_to_value(rv: RuntimeValue) -> Value {
    object_bridge::with_crossing(|| compiled_struct_bridge::with_crossing(|| runtime_to_value_inner(rv)))
}

thread_local! {
    /// Nesting of the `runtime_to_value_inner` calls running on this thread,
    /// the depth at which they stop, and whether one stopped.
    static TO_VALUE_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TO_VALUE_LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(usize::MAX) };
    static TO_VALUE_CUT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

thread_local! {
    /// The first value on this thread that became nil because it has no form
    /// on the other side, in either direction.
    static BRIDGE_ERROR: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Take the message of a value that could not be converted since the last call.
pub(crate) fn take_bridge_error() -> Option<String> {
    BRIDGE_ERROR.with(|error| error.borrow_mut().take())
}

/// Record a value that has no form on the other side. The nil that takes its
/// place must not reach a program: `interp_call_handler` ends it.
fn record_bridge_error(message: String) {
    tracing::error!("interpreter bridge: {message}");
    BRIDGE_ERROR.with(|error| {
        error.borrow_mut().get_or_insert(message);
    });
}

/// `runtime_to_value` for a value the host does not trust (JIT sandbox
/// results): `None` when it nests deeper than `max_depth`, instead of
/// recursing past the host stack.
pub fn runtime_to_value_bounded(rv: RuntimeValue, max_depth: usize) -> Option<Value> {
    let base = TO_VALUE_DEPTH.with(|depth| depth.get());
    let previous = TO_VALUE_LIMIT.with(|limit| limit.replace(base.saturating_add(max_depth)));
    let was_cut = TO_VALUE_CUT.with(|cut| cut.replace(false));
    let value = runtime_to_value(rv);
    TO_VALUE_LIMIT.with(|limit| limit.set(previous));
    let cut = TO_VALUE_CUT.with(|cut| cut.replace(was_cut));
    (!cut).then_some(value)
}

/// Class instances and struct values across the interpreter <-> native
/// boundary.
///
/// Native representation: a `RuntimeObject` (`rt_object_new`) whose fields
/// hold the marshaled field values in the registered layout order. Class ids
/// at or above `CLASS_ID_BASE` are assigned here; each names a
/// `(class name, ordered field names, carrier)` layout in a process-global
/// registry (marshal-out and marshal-in can run on different threads). Any
/// other class id, or a field count that disagrees with the layout, is
/// recorded as a bridge error, so foreign RuntimeObjects are never misread.
///
/// Semantics: VALUE semantics for both structs (`Value::Object`) and classes
/// (`Value::ClassInstance`) -- classes are value types
/// (doc/07_guide/language/capability_library_authoring.md; see
/// doc/08_tracking/bug/jit_class_instances_alias_instead_of_copy_2026-09-27.md).
/// Every crossing deep-copies: a mutation on either side after the crossing
/// is not visible on the other, and a native `rt_object_field_set` is seen by
/// the copy decoded from that object. No identity token or instance registry
/// exists, so nothing is kept alive and the result never depends on timing.
///
/// Cycles / aliasing: within ONE crossing, an instance already being
/// marshaled maps to the object already allocated for it (allocated before
/// its fields are filled), so a self-reference terminates and two aliases of
/// one instance inside one value become one object; decoding mirrors this
/// keyed by object address, which is stable for the duration of the crossing.
/// The memo is cleared when the outermost crossing ends.
///
/// Registry bound: one entry per distinct (class name, field-name set,
/// carrier) ever marshaled. Field sets are fixed by class/struct definitions,
/// so the size is bounded by the program's type count; as a hard backstop the
/// registry refuses new layouts beyond `MAX_LAYOUTS` (the value then marshals
/// to nil, the pre-existing behaviour) rather than growing without limit.
mod object_bridge {
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::sync::{Arc, LazyLock, Mutex};

    use simple_runtime::value::{rt_object_class_id, rt_object_field_count, rt_object_field_get, rt_object_field_set};
    use simple_runtime::RuntimeValue;

    use super::{runtime_to_value_inner, value_to_runtime_inner};
    use crate::value::{ClassInstance, Value};

    /// First class id owned by the bridge; far above any id the runtime or
    /// codegen hands out.
    pub(super) const CLASS_ID_BASE: u32 = 0x7000_0000;
    /// Hard cap on registered layouts (see module docs).
    pub(super) const MAX_LAYOUTS: usize = 1 << 16;

    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    enum Carrier {
        Struct,
        Class,
    }

    #[derive(Clone)]
    struct Layout {
        class: String,
        fields: Arc<Vec<String>>,
        carrier: Carrier,
    }

    #[derive(Default)]
    struct Registry {
        layouts: Vec<Layout>,
        ids: HashMap<(String, Vec<String>, Carrier), u32>,
    }

    static REGISTRY: LazyLock<Mutex<Registry>> = LazyLock::new(|| Mutex::new(Registry::default()));

    fn intern_layout(class: &str, fields: Vec<String>, carrier: Carrier) -> Option<(u32, Layout)> {
        let mut reg = REGISTRY.lock().unwrap_or_else(|e| e.into_inner());
        let key = (class.to_string(), fields, carrier);
        if let Some(&id) = reg.ids.get(&key) {
            return Some((id, reg.layouts[(id - CLASS_ID_BASE) as usize].clone()));
        }
        if reg.layouts.len() >= MAX_LAYOUTS {
            return None;
        }
        let id = CLASS_ID_BASE + reg.layouts.len() as u32;
        let layout = Layout {
            class: key.0.clone(),
            fields: Arc::new(key.1.clone()),
            carrier,
        };
        reg.layouts.push(layout.clone());
        reg.ids.insert(key, id);
        Some((id, layout))
    }

    fn layout_of(class_id: i64) -> Option<Layout> {
        let id = u32::try_from(class_id).ok()?;
        let index = id.checked_sub(CLASS_ID_BASE)? as usize;
        let reg = REGISTRY.lock().unwrap_or_else(|e| e.into_inner());
        reg.layouts.get(index).cloned()
    }

    // ---- per-crossing memo -----------------------------------------------

    thread_local! {
        static DEPTH: Cell<usize> = const { Cell::new(0) };
        /// Arc<ClassInstance> address -> object allocated for it (marshal-out).
        static OUT_MEMO: RefCell<HashMap<usize, RuntimeValue>> = RefCell::new(HashMap::new());
        /// RuntimeObject raw value -> instance rebuilt from it (marshal-in).
        static IN_MEMO: RefCell<HashMap<u64, Arc<ClassInstance>>> = RefCell::new(HashMap::new());
    }

    /// Run one bridge crossing. Nested public calls share the outer memo; the
    /// memo is cleared when the outermost crossing ends (also on unwind), so
    /// no RuntimeValue or Arc is held across crossings.
    pub(super) fn with_crossing<R>(f: impl FnOnce() -> R) -> R {
        struct Guard;
        impl Drop for Guard {
            fn drop(&mut self) {
                let depth = DEPTH.with(|d| {
                    let next = d.get() - 1;
                    d.set(next);
                    next
                });
                if depth == 0 {
                    OUT_MEMO.with(|m| m.borrow_mut().clear());
                    IN_MEMO.with(|m| m.borrow_mut().clear());
                }
            }
        }
        DEPTH.with(|d| d.set(d.get() + 1));
        let _guard = Guard;
        f()
    }

    fn sorted_names(fields: &HashMap<String, Value>) -> Vec<String> {
        let mut names: Vec<String> = fields.keys().cloned().collect();
        names.sort();
        names
    }

    /// Allocate the object for `fields`; `before_fill` runs after allocation
    /// and before the fields are filled (used to memoize class instances).
    fn object_to_runtime(
        class: &str,
        fields: &HashMap<String, Value>,
        carrier: Carrier,
        before_fill: impl FnOnce(RuntimeValue),
    ) -> RuntimeValue {
        let Some((id, layout)) = intern_layout(class, sorted_names(fields), carrier) else {
            return RuntimeValue::NIL;
        };
        let object = simple_runtime::value::rt_object_new(id, layout.fields.len() as u32);
        if object.is_nil() {
            return RuntimeValue::NIL;
        }
        before_fill(object);
        for (i, name) in layout.fields.iter().enumerate() {
            let value = fields.get(name).map_or(RuntimeValue::NIL, value_to_runtime_inner);
            if !rt_object_field_set(object, i as u32, value) {
                return RuntimeValue::NIL;
            }
        }
        object
    }

    pub(super) fn struct_to_runtime(class: &str, fields: &HashMap<String, Value>) -> RuntimeValue {
        object_to_runtime(class, fields, Carrier::Struct, |_| {})
    }

    pub(super) fn class_to_runtime(instance: &Arc<ClassInstance>) -> RuntimeValue {
        let addr = Arc::as_ptr(instance) as usize;
        if let Some(existing) = OUT_MEMO.with(|m| m.borrow().get(&addr).copied()) {
            return existing;
        }
        // Snapshot under the read lock, then release it before recursing: a
        // self-referencing field must not re-enter the lock.
        let fields = instance.fields_snapshot();
        let object = object_to_runtime(instance.class(), &fields, Carrier::Class, |object| {
            OUT_MEMO.with(|m| m.borrow_mut().insert(addr, object));
        });
        if object.is_nil() {
            OUT_MEMO.with(|m| m.borrow_mut().remove(&addr));
        }
        object
    }

    /// Decode a `HeapObjectType::Object`. Unregistered ids and layout
    /// mismatches decode to nil.
    pub(super) fn runtime_to_object(rv: RuntimeValue) -> Value {
        let class_id = rt_object_class_id(rv);
        let count = rt_object_field_count(rv);
        let Some(layout) = layout_of(class_id).filter(|layout| count == layout.fields.len() as i64) else {
            super::record_bridge_error(format!(
                "an object of the unknown class {class_id} with {count} fields cannot cross into the interpreter"
            ));
            return Value::Nil;
        };
        match layout.carrier {
            Carrier::Struct => {
                let mut fields = HashMap::with_capacity(layout.fields.len());
                for (i, name) in layout.fields.iter().enumerate() {
                    fields.insert(name.clone(), runtime_to_value_inner(rt_object_field_get(rv, i as u32)));
                }
                Value::Object {
                    class: layout.class.clone(),
                    fields: Arc::new(fields),
                }
            }
            Carrier::Class => {
                let raw = rv.to_raw();
                if let Some(existing) = IN_MEMO.with(|m| m.borrow().get(&raw).cloned()) {
                    return Value::ClassInstance(existing);
                }
                let instance = Arc::new(ClassInstance::new(layout.class.clone(), HashMap::new()));
                IN_MEMO.with(|m| m.borrow_mut().insert(raw, instance.clone()));
                for (i, name) in layout.fields.iter().enumerate() {
                    let value = runtime_to_value_inner(rt_object_field_get(rv, i as u32));
                    instance.set_field(name.clone(), value);
                }
                Value::ClassInstance(instance)
            }
        }
    }
}

/// Storage kind of one field in a Cranelift-compiled struct or class layout,
/// used to marshal compiled structs across the SMF interpreter boundary
/// (`seed_smf_struct_crossing_corrupts_memory_2026-12-23`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum CompiledFieldKind {
    I64,
    U64,
    F64,
    F32,
    Bool,
    Char,
    Tagged,
}

impl CompiledFieldKind {
    pub fn access_width(self) -> u64 {
        match self {
            CompiledFieldKind::F32 => 4,
            _ => 8,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CompiledFieldLayout {
    pub name: String,
    pub byte_offset: u32,
    pub kind: CompiledFieldKind,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CompiledStructLayout {
    pub canonical_name: String,
    pub display_name: String,
    pub type_id: i64,
    pub is_class: bool,
    pub byte_size: u32,
    pub has_vtable: bool,
    pub vtable_symbol: Option<String>,
    #[serde(skip)]
    pub vtable_ptr: usize,
    pub fields: Vec<CompiledFieldLayout>,
}

impl CompiledStructLayout {
    /// Validate that `byte_size` and every field offset/width stay strictly in
    /// bounds and never overlap a vtable header at offset 0..8.
    pub fn validate(&self) -> Result<(), String> {
        if self.byte_size < 8 {
            return Err(format!(
                "struct `{}` has byte_size {} (< 8)",
                self.display_name, self.byte_size
            ));
        }
        let min_offset = if self.has_vtable { 8u32 } else { 0u32 };
        let limit = u64::from(self.byte_size);
        for field in &self.fields {
            if field.byte_offset < min_offset {
                return Err(format!(
                    "struct `{}` field `{}` offset {} overlaps vtable header",
                    self.display_name, field.name, field.byte_offset
                ));
            }
            let width = field.kind.access_width();
            let Some(end) = u64::from(field.byte_offset).checked_add(width) else {
                return Err(format!(
                    "struct `{}` field `{}` offset {} overflows",
                    self.display_name, field.name, field.byte_offset
                ));
            };
            if end > limit {
                return Err(format!(
                    "struct `{}` field `{}` [{}, {}) exceeds byte_size {}",
                    self.display_name, field.name, field.byte_offset, end, self.byte_size
                ));
            }
        }
        Ok(())
    }
}

/// RAII guard that unconditionally clears the compiled struct layout registry
/// on drop (normal return, error return, or unwind) so `vtable_ptr` addresses
/// into an unloaded `LoadedModule` can never linger across executions.
pub struct CompiledStructLayoutGuard;

impl CompiledStructLayoutGuard {
    pub fn new() -> Self {
        Self
    }
}

impl Default for CompiledStructLayoutGuard {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for CompiledStructLayoutGuard {
    fn drop(&mut self) {
        clear_compiled_struct_layouts();
    }
}

/// Replace the active compiled struct/class layout table used by the SMF /
/// hybrid interpreter bridge, and mirror value-struct layouts into the runtime
/// display/equality table.
pub fn replace_compiled_struct_layouts(layouts: Vec<CompiledStructLayout>) {
    compiled_struct_bridge::replace_layouts(layouts);
}

/// Clear the active compiled struct/class layout table.
pub fn clear_compiled_struct_layouts() {
    compiled_struct_bridge::replace_layouts(Vec::new());
}

#[cfg(test)]
pub(crate) static COMPILED_STRUCT_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Bidirectional bridge between Cranelift compiled structs/classes
/// (`rt_struct_alloc_typed`, raw field blocks tagged `TAG_HEAP` without a
/// `HeapHeader`) and interpreter `Value::Object` / `Value::ClassInstance`.
mod compiled_struct_bridge {
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::sync::{Arc, LazyLock, RwLock};

    use simple_parser::ast::Type;
    use simple_runtime::value::{
        alloc_typed_struct_raw, read_struct_i64, read_struct_u32, read_struct_u64, register_class_display_layout,
        register_value_struct_layout, rt_struct_type_id_of, write_struct_i64, write_struct_u32, write_struct_u64,
        ValueStructFieldKind, ValueStructFieldLayout, ValueStructLayout,
    };
    use simple_runtime::RuntimeValue;

    use super::{
        record_bridge_error, runtime_to_value_inner, substitute_type, value_to_runtime_inner_typed, CompiledFieldKind,
        CompiledStructLayout,
    };
    use crate::value::{ClassInstance, Value};

    #[derive(Default)]
    struct Registry {
        by_type_id: HashMap<i64, Arc<CompiledStructLayout>>,
        by_name: HashMap<String, Arc<CompiledStructLayout>>,
    }

    static REGISTRY: LazyLock<RwLock<Registry>> = LazyLock::new(|| RwLock::new(Registry::default()));

    thread_local! {
        static DEPTH: Cell<usize> = const { Cell::new(0) };
        static OUT_MEMO: RefCell<HashMap<usize, RuntimeValue>> = RefCell::new(HashMap::new());
        static IN_MEMO: RefCell<HashMap<u64, Arc<ClassInstance>>> = RefCell::new(HashMap::new());
    }

    pub(super) fn with_crossing<R>(f: impl FnOnce() -> R) -> R {
        struct Guard;
        impl Drop for Guard {
            fn drop(&mut self) {
                let depth = DEPTH.with(|d| {
                    let next = d.get() - 1;
                    d.set(next);
                    next
                });
                if depth == 0 {
                    OUT_MEMO.with(|m| m.borrow_mut().clear());
                    IN_MEMO.with(|m| m.borrow_mut().clear());
                }
            }
        }
        DEPTH.with(|d| d.set(d.get() + 1));
        let _guard = Guard;
        f()
    }

    pub(super) fn replace_layouts(layouts: Vec<CompiledStructLayout>) {
        let mut reg = REGISTRY.write().unwrap_or_else(|e| e.into_inner());
        reg.by_type_id.clear();
        reg.by_name.clear();
        for layout in layouts {
            if layout.type_id == 0 || layout.validate().is_err() {
                continue;
            }
            let rt_fields = layout
                .fields
                .iter()
                .map(|f| ValueStructFieldLayout {
                    name: f.name.clone(),
                    byte_offset: f.byte_offset,
                    kind: match f.kind {
                        CompiledFieldKind::I64 => ValueStructFieldKind::I64,
                        CompiledFieldKind::U64 => ValueStructFieldKind::U64,
                        CompiledFieldKind::Char => ValueStructFieldKind::Char,
                        CompiledFieldKind::F64 => ValueStructFieldKind::F64,
                        CompiledFieldKind::F32 => ValueStructFieldKind::F32,
                        CompiledFieldKind::Bool => ValueStructFieldKind::Bool,
                        CompiledFieldKind::Tagged => ValueStructFieldKind::Tagged,
                    },
                })
                .collect();
            let rt_layout = ValueStructLayout {
                display_name: layout.display_name.clone(),
                fields: rt_fields,
            };
            if !layout.is_class {
                register_value_struct_layout(layout.type_id, rt_layout);
            } else {
                register_class_display_layout(layout.type_id, rt_layout);
            }
            let arc = Arc::new(layout);
            reg.by_type_id.insert(arc.type_id, arc.clone());
            reg.by_name.insert(arc.canonical_name.clone(), arc.clone());
            reg.by_name.entry(arc.display_name.clone()).or_insert(arc);
        }
    }

    fn lookup_by_type_id(type_id: i64) -> Option<Arc<CompiledStructLayout>> {
        let reg = REGISTRY.read().unwrap_or_else(|e| e.into_inner());
        reg.by_type_id.get(&type_id).cloned()
    }

    fn lookup_by_name(name: &str) -> Option<Arc<CompiledStructLayout>> {
        let reg = REGISTRY.read().unwrap_or_else(|e| e.into_inner());
        reg.by_name.get(name).cloned().or_else(|| {
            let short = crate::interpreter::flatten_owner_source_name(name);
            reg.by_name.get(short).cloned()
        })
    }

    #[inline]
    fn field_addr_valid(base: usize, byte_offset: u32, kind: CompiledFieldKind, byte_size: u32) -> bool {
        if base < 4096 || byte_size < 8 {
            return false;
        }
        let width = kind.access_width();
        let Some(end) = u64::from(byte_offset).checked_add(width) else {
            return false;
        };
        if end > u64::from(byte_size) {
            return false;
        }
        base.checked_add(byte_offset as usize)
            .and_then(|addr| addr.checked_add(width as usize))
            .is_some()
    }

    fn write_compiled_struct(
        layout: &CompiledStructLayout,
        fields: &HashMap<String, Value>,
        expected_ty: Option<&Type>,
        before_fill: impl FnOnce(RuntimeValue),
    ) -> RuntimeValue {
        if let Err(err) = layout.validate() {
            record_bridge_error(format!("invalid compiled struct layout: {err}"));
            return RuntimeValue::NIL;
        }
        if layout.has_vtable && layout.vtable_ptr == 0 {
            record_bridge_error(format!(
                "struct `{}` requires a vtable pointer that is unavailable at the interpreter boundary",
                layout.display_name
            ));
            return RuntimeValue::NIL;
        }
        let alloc_size = layout.byte_size.max(8) as i64;
        let ptr = unsafe { alloc_typed_struct_raw(alloc_size, layout.type_id) };
        if ptr.is_null() {
            return RuntimeValue::NIL;
        }
        let base = ptr as usize;
        if base < 4096 || base.checked_add(layout.byte_size as usize).is_none() {
            record_bridge_error(format!(
                "invalid allocation base address for struct `{}`",
                layout.display_name
            ));
            return RuntimeValue::NIL;
        }
        let tagged = RuntimeValue::from_raw((base as u64) | 1);
        if layout.has_vtable {
            unsafe {
                write_struct_u64(base, 0, layout.vtable_ptr as u64);
            }
        }
        before_fill(tagged);
        let class_def = crate::interpreter_sffi::interp_class_definition(&layout.canonical_name)
            .or_else(|| crate::interpreter_sffi::interp_class_definition(&layout.display_name));
        let generic_bindings: HashMap<&str, &Type> = match (class_def.as_ref(), expected_ty) {
            (Some(def), Some(Type::Generic { args, .. }))
                if !def.generic_params.is_empty() && args.len() == def.generic_params.len() =>
            {
                def.generic_params
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| (p.as_str(), a))
                    .collect()
            }
            _ => HashMap::new(),
        };
        for field in &layout.fields {
            if !field_addr_valid(base, field.byte_offset, field.kind, layout.byte_size) {
                record_bridge_error(format!(
                    "out-of-bounds field `{}` write in struct `{}`",
                    field.name, layout.display_name
                ));
                return RuntimeValue::NIL;
            }
            let value = fields.get(&field.name);
            unsafe {
                match field.kind {
                    CompiledFieldKind::I64 => {
                        let n = match value {
                            Some(Value::Int(i)) => *i,
                            Some(Value::UInt { value: u, .. }) => *u as i64,
                            Some(Value::Bool(b)) => i64::from(*b),
                            Some(Value::Float(f)) => *f as i64,
                            Some(Value::Float32(f)) => *f as i64,
                            _ => 0,
                        };
                        write_struct_i64(base, field.byte_offset, n);
                    }
                    CompiledFieldKind::U64 => {
                        let u = match value {
                            Some(Value::UInt { value: u, .. }) => *u,
                            Some(Value::Int(i)) => *i as u64,
                            Some(Value::Bool(b)) => u64::from(*b),
                            _ => 0,
                        };
                        write_struct_u64(base, field.byte_offset, u);
                    }
                    CompiledFieldKind::F64 => {
                        let f = match value {
                            Some(Value::Float(f)) => *f,
                            Some(Value::Float32(f)) => f64::from(*f),
                            Some(Value::Int(i)) => *i as f64,
                            Some(Value::UInt { value: u, .. }) => *u as f64,
                            _ => 0.0,
                        };
                        write_struct_u64(base, field.byte_offset, f.to_bits());
                    }
                    CompiledFieldKind::F32 => {
                        let f = match value {
                            Some(Value::Float32(f)) => *f,
                            Some(Value::Float(f)) => *f as f32,
                            Some(Value::Int(i)) => *i as f32,
                            Some(Value::UInt { value: u, .. }) => *u as f32,
                            _ => 0.0f32,
                        };
                        write_struct_u32(base, field.byte_offset, f.to_bits());
                    }
                    CompiledFieldKind::Bool => {
                        let b = match value {
                            Some(Value::Bool(b)) => i64::from(*b),
                            Some(Value::Int(i)) => i64::from(*i != 0),
                            _ => 0,
                        };
                        write_struct_i64(base, field.byte_offset, b);
                    }
                    CompiledFieldKind::Char => {
                        let code = match value {
                            Some(Value::Str(s)) => s.chars().next().map_or(0u64, |c| c as u64),
                            Some(Value::Int(i)) => *i as u64,
                            Some(Value::UInt { value: u, .. }) => *u,
                            _ => 0,
                        };
                        write_struct_u64(base, field.byte_offset, code);
                    }
                    CompiledFieldKind::Tagged => {
                        let field_ty = class_def.as_ref().and_then(|def| {
                            def.fields
                                .iter()
                                .find(|f| f.name == field.name)
                                .map(|f| substitute_type(&f.ty, &generic_bindings))
                        });
                        let rv = value.map_or(RuntimeValue::NIL, |v| {
                            value_to_runtime_inner_typed(v, field_ty.as_ref())
                        });
                        write_struct_u64(base, field.byte_offset, rv.to_raw());
                    }
                }
            }
        }
        tagged
    }

    pub(super) fn try_struct_to_runtime(
        class: &str,
        fields: &HashMap<String, Value>,
        expected_ty: Option<&Type>,
    ) -> Option<RuntimeValue> {
        let layout = lookup_by_name(class)?;
        Some(write_compiled_struct(&layout, fields, expected_ty, |_| {}))
    }

    pub(super) fn try_class_to_runtime(
        instance: &Arc<ClassInstance>,
        expected_ty: Option<&Type>,
    ) -> Option<RuntimeValue> {
        let layout = lookup_by_name(instance.class())?;
        let addr = Arc::as_ptr(instance) as usize;
        if let Some(existing) = OUT_MEMO.with(|m| m.borrow().get(&addr).copied()) {
            return Some(existing);
        }
        let fields = instance.fields_snapshot();
        let rv = write_compiled_struct(&layout, &fields, expected_ty, |tagged| {
            OUT_MEMO.with(|m| m.borrow_mut().insert(addr, tagged));
        });
        if rv.is_nil() {
            OUT_MEMO.with(|m| m.borrow_mut().remove(&addr));
        }
        Some(rv)
    }

    pub(super) fn try_trait_inner_to_runtime(inner: &Value) -> Option<RuntimeValue> {
        let class = match inner {
            Value::Object { class, .. } => class.as_str(),
            Value::ClassInstance(instance) => instance.class(),
            _ => return None,
        };
        let layout = lookup_by_name(class)?;
        if !layout.has_vtable || layout.vtable_ptr == 0 {
            return None;
        }
        match inner {
            Value::Object { fields, .. } => Some(write_compiled_struct(&layout, fields, None, |_| {})),
            Value::ClassInstance(instance) => try_class_to_runtime(instance, None),
            _ => None,
        }
    }

    /// If `rv` is a `TAG_HEAP` pointer allocated by `rt_struct_alloc_typed`,
    /// decode it using the registered compiled struct/class layout so
    /// `runtime_to_value_level` never casts raw struct fields as a `HeapHeader`.
    pub(super) fn try_runtime_to_value(rv: RuntimeValue) -> Option<Value> {
        let type_id = rt_struct_type_id_of(rv);
        if type_id == 0 {
            return None;
        }
        let Some(layout) = lookup_by_type_id(type_id) else {
            record_bridge_error(format!(
                "a compiled struct with unknown runtime type id {type_id} cannot cross into the interpreter"
            ));
            return Some(Value::Nil);
        };
        if let Err(err) = layout.validate() {
            record_bridge_error(format!("invalid compiled struct layout: {err}"));
            return Some(Value::Nil);
        }
        let base = (rv.to_raw() as usize) & !7usize;
        if base < 4096 || base.checked_add(layout.byte_size as usize).is_none() {
            record_bridge_error(format!(
                "invalid pointer address for compiled struct `{}`",
                layout.display_name
            ));
            return Some(Value::Nil);
        }
        for field in &layout.fields {
            if !field_addr_valid(base, field.byte_offset, field.kind, layout.byte_size) {
                record_bridge_error(format!(
                    "out-of-bounds field `{}` read in compiled struct `{}`",
                    field.name, layout.display_name
                ));
                return Some(Value::Nil);
            }
        }
        let raw = rv.to_raw();
        let make_class_instance = layout.is_class && crate::value::class_instance_storage_enabled();
        if make_class_instance {
            if let Some(existing) = IN_MEMO.with(|m| m.borrow().get(&raw).cloned()) {
                return Some(Value::ClassInstance(existing));
            }
            let instance = Arc::new(ClassInstance::new(layout.display_name.clone(), HashMap::new()));
            IN_MEMO.with(|m| m.borrow_mut().insert(raw, instance.clone()));
            for field in &layout.fields {
                let val = read_compiled_field(base, field.byte_offset, field.kind);
                instance.set_field(field.name.clone(), val);
            }
            return Some(Value::ClassInstance(instance));
        }
        let mut fields = HashMap::with_capacity(layout.fields.len());
        for field in &layout.fields {
            fields.insert(
                field.name.clone(),
                read_compiled_field(base, field.byte_offset, field.kind),
            );
        }
        Some(Value::aggregate(layout.display_name.clone(), fields, !layout.is_class))
    }

    fn read_compiled_field(base: usize, byte_offset: u32, kind: CompiledFieldKind) -> Value {
        unsafe {
            match kind {
                CompiledFieldKind::I64 => Value::Int(read_struct_i64(base, byte_offset)),
                CompiledFieldKind::U64 => {
                    let u = read_struct_u64(base, byte_offset);
                    if u <= i64::MAX as u64 {
                        Value::Int(u as i64)
                    } else {
                        Value::UInt { value: u, width: 64 }
                    }
                }
                CompiledFieldKind::F64 => Value::Float(f64::from_bits(read_struct_u64(base, byte_offset))),
                CompiledFieldKind::F32 => Value::Float32(f32::from_bits(read_struct_u32(base, byte_offset))),
                CompiledFieldKind::Bool => Value::Bool(read_struct_i64(base, byte_offset) != 0),
                CompiledFieldKind::Char => {
                    let ch = char::from_u32(read_struct_u64(base, byte_offset) as u32).unwrap_or('\0');
                    Value::text(ch.to_string())
                }
                CompiledFieldKind::Tagged => {
                    let field_rv = RuntimeValue::from_raw(read_struct_u64(base, byte_offset));
                    runtime_to_value_inner(field_rv)
                }
            }
        }
    }
}

fn values_to_runtime_tuple_typed<'a>(items: impl IntoIterator<Item = (&'a Value, Option<&'a Type>)>) -> RuntimeValue {
    let values: Vec<RuntimeValue> = items
        .into_iter()
        .map(|(value, ty)| value_to_runtime_inner_typed(value, ty))
        .collect();
    let tuple = simple_runtime::value::rt_tuple_new(values.len() as u64);
    if tuple == RuntimeValue::NIL {
        return RuntimeValue::NIL;
    }
    for (i, value) in values.into_iter().enumerate() {
        if !simple_runtime::value::rt_tuple_set(tuple, i as u64, value) {
            return RuntimeValue::NIL;
        }
    }
    tuple
}

/// Marshal an interpreter dict (`String` keys, arbitrary `Value` values) into
/// a native heap `RuntimeDict` via `rt_dict_new`/`rt_dict_set`, recursively
/// converting nested values through `value_to_runtime_inner_typed`. Dict keys are always
/// `String` on the interpreter side (`Value::Dict(Arc<HashMap<String, Value>>)`),
/// so each key is marshaled through `rt_string_new` to match the native
/// runtime's `RuntimeValue` key convention used by `rt_dict_get`/`rt_dict_set`.
fn values_to_runtime_dict_typed<'a>(
    entries: impl IntoIterator<Item = (&'a String, &'a Value)>,
    val_ty: Option<&'a Type>,
) -> RuntimeValue {
    let dict = simple_runtime::value::rt_dict_new(0);
    if dict == RuntimeValue::NIL {
        return RuntimeValue::NIL;
    }
    for (key, value) in entries {
        let key_rv = simple_runtime::value::rt_string_new(key.as_ptr(), key.len() as u64);
        let value_rv = value_to_runtime_inner_typed(Value::dict_entry_value_ref(value), val_ty);
        if !simple_runtime::value::rt_dict_set(dict, key_rv, value_rv) {
            return RuntimeValue::NIL;
        }
    }
    dict
}

fn values_to_runtime_array_typed<'a>(items: impl IntoIterator<Item = (&'a Value, Option<&'a Type>)>) -> RuntimeValue {
    let values: Vec<RuntimeValue> = items
        .into_iter()
        .map(|(value, ty)| value_to_runtime_inner_typed(value, ty))
        .collect();
    let array = simple_runtime::value::rt_array_new(values.len() as u64);
    if array == RuntimeValue::NIL {
        return RuntimeValue::NIL;
    }
    for value in values {
        if !simple_runtime::value::rt_array_push(array, value) {
            return RuntimeValue::NIL;
        }
    }
    array
}

/// Convert a RuntimeValue to an interpreter Value (one level; see `runtime_to_value`).
fn runtime_to_value_inner(rv: RuntimeValue) -> Value {
    struct Level;
    impl Drop for Level {
        fn drop(&mut self) {
            TO_VALUE_DEPTH.with(|depth| depth.set(depth.get() - 1));
        }
    }
    let depth = TO_VALUE_DEPTH.with(|depth| depth.get());
    if depth >= TO_VALUE_LIMIT.with(|limit| limit.get()) {
        TO_VALUE_CUT.with(|cut| cut.set(true));
        return Value::Nil;
    }
    TO_VALUE_DEPTH.with(|d| d.set(depth + 1));
    let _level = Level;
    runtime_to_value_level(rv)
}

/// Whether compiled code stores the payload of this variant as the bare bits
/// of an `f64`: one scalar float field (`f64`, `f32`, or a type alias to one)
/// of an enum without type parameters.
fn stores_raw_f64(def: &EnumDef, fields: &[EnumField]) -> bool {
    def.generic_params.is_empty() && matches!(fields, [field] if type_is_raw_enum_float(&field.ty))
}

/// The interpreter value of an enum that compiled code made. An identity or a
/// variant without a declaration is an error, never nil.
fn runtime_to_enum(object: &simple_runtime::value::RuntimeEnum) -> Result<Value, String> {
    use simple_runtime::value::{enum_payload_is_raw_f64, hash_variant_discriminant, RT_ENUM_FLAG_RAW_F64_PAYLOAD};

    let (enum_id, discriminant) = (object.enum_id, object.discriminant);
    let raw_flag = object.header.reserved & RT_ENUM_FLAG_RAW_F64_PAYLOAD != 0;
    let raw_f64 = raw_flag || enum_payload_is_raw_f64(enum_id, discriminant);
    let payload = |raw_f64: bool| {
        if raw_flag || (raw_f64 && object.payload.as_heap_float_ptr().is_none()) {
            Value::Float(f64::from_bits(object.payload.to_raw()))
        } else {
            runtime_to_value_inner(object.payload)
        }
    };
    let builtin = match enum_id {
        0 => Some(("Result", ["Ok", "Err"])),
        1 => Some(("Option", ["Some", "None"])),
        _ => None,
    };
    if let Some((name, variants)) = builtin {
        let variant = variants
            .get(discriminant as usize)
            .ok_or_else(|| format!("{name} has no variant with the discriminant {discriminant}"))?;
        return Ok(Value::Enum {
            enum_name: name.to_string(),
            variant: variant.to_string(),
            payload: (*variant != "None").then(|| Box::new(payload(raw_f64))),
        });
    }
    let (enum_name, def) =
        enum_by_runtime_id(enum_id).ok_or_else(|| format!("no enum with the runtime identity {enum_id}"))?;
    let variant = def
        .variants
        .get(discriminant as usize)
        .or_else(|| {
            // A constructor call whose owner was not resolved carries the name.
            def.variants
                .iter()
                .find(|variant| hash_variant_discriminant(&variant.name) == discriminant)
        })
        .ok_or_else(|| format!("{enum_name} has no variant with the discriminant {discriminant}"))?;
    let fields = variant.fields.as_deref().unwrap_or_default();
    let payload = match fields.len() {
        0 => None,
        1 => Some(payload(raw_f64 || stores_raw_f64(&def, fields))),
        // Several fields are an array in compiled code, a tuple here.
        count => match runtime_to_value(object.payload) {
            Value::Array(parts) if parts.len() == count => Some(Value::Tuple(parts.to_vec())),
            Value::Tuple(parts) if parts.len() == count => Some(Value::Tuple(parts)),
            _ => return Err(format!("{enum_name}.{} does not hold its {count} fields", variant.name)),
        },
    };
    Ok(Value::Enum {
        enum_name,
        variant: variant.name.clone(),
        payload: payload.map(Box::new),
    })
}

fn runtime_to_value_level(rv: RuntimeValue) -> Value {
    use simple_runtime::value::tags as rt_tags;

    // Full-precision floats use HeapObjectType::Float at erased/Any/container
    // boundaries. Checking only TAG_FLOAT below silently converted every such
    // value to Value::Nil through the unsupported-heap fallback. This surfaced
    // in the self-hosted compiler when FloatLit/Json Number pattern payloads
    // crossed rt_interp_call before ast_semantic_value called f64_to_bits.
    if rv.is_float() {
        return Value::Float(rv.as_float());
    }
    // Wide signed integers use the adjacent HeapObjectType::Int carrier. Keep
    // that scalar distinct from HeapUInt and from enum/object wrappers.
    if let Some(value) = rv.as_heap_i64() {
        return Value::Int(value);
    }

    match rv.tag() {
        rt_tags::TAG_INT => Value::Int(rv.as_int()),
        rt_tags::TAG_FLOAT => Value::Float(rv.as_float()),
        rt_tags::TAG_SPECIAL => {
            let payload = rv.payload();
            match payload {
                rt_tags::SPECIAL_NIL => Value::Nil,
                rt_tags::SPECIAL_TRUE => Value::Bool(true),
                rt_tags::SPECIAL_FALSE => Value::Bool(false),
                _ => Value::Symbol(format!("symbol_{}", payload)),
            }
        }
        rt_tags::TAG_HEAP => {
            // Decode heap objects
            use simple_runtime::value::{
                rt_array_get, rt_array_len, rt_string_data, rt_string_len, rt_tuple_get, rt_tuple_len, HeapObjectType,
            };

            let ptr = rv.as_heap_ptr();
            if ptr.is_null() {
                return Value::Nil;
            }

            // Compiled structs and classes (`rt_struct_alloc_typed`) are raw
            // field blocks tagged `TAG_HEAP` with NO `HeapHeader`. Decode them
            // through the registered compiled layout BEFORE touching
            // `HeapHeader` (`seed_smf_struct_crossing_corrupts_memory_2026-12-23`).
            if let Some(value) = compiled_struct_bridge::try_runtime_to_value(rv) {
                return value;
            }

            // Read heap object type
            unsafe {
                let header = ptr.cast::<simple_runtime::value::HeapHeader>();
                let obj_type = (*header).object_type;

                match obj_type {
                    HeapObjectType::UInt => Value::UInt {
                        value: rv.as_heap_u64().expect("HeapUInt type must carry a u64 payload"),
                        width: 64,
                    },
                    HeapObjectType::Array => {
                        // Decode array
                        let len = rt_array_len(rv) as usize;
                        let mut elements = Vec::with_capacity(len);

                        for i in 0..len {
                            let elem_rv = rt_array_get(rv, i as i64);
                            let elem_val = runtime_to_value(elem_rv);
                            elements.push(elem_val);
                        }

                        Value::array(elements)
                    }
                    HeapObjectType::String => {
                        // Decode string
                        let len = rt_string_len(rv) as usize;
                        let data_ptr = rt_string_data(rv);

                        if data_ptr.is_null() || len == 0 {
                            Value::text(String::new())
                        } else {
                            let slice = std::slice::from_raw_parts(data_ptr, len);
                            match std::str::from_utf8(slice) {
                                Ok(s) => Value::text(s.to_string()),
                                Err(_) => Value::StrBytes(std::sync::Arc::new(slice.to_vec())),
                            }
                        }
                    }
                    HeapObjectType::Tuple => {
                        // Decode tuple
                        let len = rt_tuple_len(rv) as usize;
                        let mut elements = Vec::with_capacity(len);

                        for i in 0..len {
                            let elem_rv = rt_tuple_get(rv, i as u64);
                            let elem_val = runtime_to_value(elem_rv);
                            elements.push(elem_val);
                        }

                        Value::Tuple(elements)
                    }
                    HeapObjectType::Dict => {
                        // Decode dict via rt_dict_entries (array of (key, value)
                        // tuples), the symmetric counterpart to
                        // `values_to_runtime_dict` above. Keys are expected to be
                        // strings (the interpreter's `Value::Dict` convention);
                        // a non-string native key falls back to its debug form
                        // rather than silently dropping the entry.
                        use simple_runtime::value::rt_dict_entries;

                        let entries = rt_dict_entries(rv);
                        let len = rt_array_len(entries) as usize;
                        let mut map = crate::value::DictMap::with_capacity(len);

                        for i in 0..len {
                            let pair = rt_array_get(entries, i as i64);
                            let key_rv = rt_tuple_get(pair, 0);
                            let value_rv = rt_tuple_get(pair, 1);
                            let key = match runtime_to_value(key_rv) {
                                Value::Str(s) => (*s).clone(),
                                other => format!("{:?}", other),
                            };
                            map.insert(key, runtime_to_value(value_rv));
                        }

                        Value::Dict(std::sync::Arc::new(map))
                    }
                    HeapObjectType::Object => object_bridge::runtime_to_object(rv),
                    HeapObjectType::Enum => runtime_to_enum(&*ptr.cast::<simple_runtime::value::RuntimeEnum>())
                        .unwrap_or_else(|message| {
                            record_bridge_error(message);
                            Value::Nil
                        }),
                    other => {
                        record_bridge_error(format!(
                            "a value of the kind {other:?} cannot cross into the interpreter"
                        ));
                        Value::Nil
                    }
                }
            }
        }
        _ => Value::Nil,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_runtime_to_bridge_int() {
        let rv = RuntimeValue::from_int(42);
        let bv = BridgeValue::from(rv);
        assert_eq!(bv.as_int(), 42);
    }

    #[test]
    fn test_bridge_to_runtime_int() {
        let bv = BridgeValue::int(42);
        let rv = RuntimeValue::from(bv);
        assert_eq!(rv.as_int(), 42);
    }

    #[test]
    fn test_value_to_runtime_simple() {
        assert_eq!(value_to_runtime(&Value::Nil), RuntimeValue::NIL);
        assert_eq!(value_to_runtime(&Value::Int(42)).as_int(), 42);
        assert_eq!(value_to_runtime(&Value::Bool(true)), RuntimeValue::TRUE);
    }

    /// interpreter_bytes_u64_false_green_memory_2026-08-11: a packed `[u8]`
    /// crossing the hybrid splice must read back as raw bytes (zeros stay
    /// zeros), not as boxed-UInt pointer bits.
    #[test]
    fn test_value_to_runtime_byte_array_is_packed_bytes() {
        use simple_runtime::value::{rt_array_get, rt_array_len};
        for bytes in [vec![0u8; 8], vec![0, 1, 127, 255]] {
            let rv = value_to_runtime(&Value::byte_array(bytes.clone()));
            assert_eq!(rt_array_len(rv), bytes.len() as i64);
            for (i, b) in bytes.iter().enumerate() {
                assert_eq!(rt_array_get(rv, i as i64).as_int(), i64::from(*b), "byte {i}");
            }
        }
        let empty = value_to_runtime(&Value::byte_array(vec![]));
        assert_ne!(empty, RuntimeValue::NIL);
        assert_eq!(rt_array_len(empty), 0);
    }

    #[test]
    fn test_value_to_runtime_array() {
        let value = Value::array(vec![Value::Int(7), Value::Bool(true)]);
        let runtime = value_to_runtime(&value);

        // An ARRAY marshals to a runtime ARRAY, so it is read with the array
        // accessors, not the tuple ones. `value_to_runtime` deliberately splits
        // the two (see the `Value::Tuple` arm comment above) so a tuple is
        // byte-identical to a natively constructed tuple;
        // `test_value_to_runtime_tuple_is_runtime_tuple` below covers that side.
        // The tuple accessors used here reported -1 on an array.
        assert_eq!(simple_runtime::value::rt_array_len(runtime), 2);
        assert_eq!(simple_runtime::value::rt_array_get(runtime, 0).as_int(), 7);
        assert_eq!(simple_runtime::value::rt_array_get(runtime, 1), RuntimeValue::TRUE);
    }

    #[test]
    fn test_value_to_runtime_tuple_is_runtime_tuple() {
        let runtime = value_to_runtime(&Value::Tuple(vec![Value::Int(3), Value::Int(4)]));

        assert_eq!(simple_runtime::value::rt_tuple_len(runtime), 2);
        assert_eq!(simple_runtime::value::rt_tuple_get(runtime, 0).as_int(), 3);
        assert_eq!(simple_runtime::value::rt_tuple_get(runtime, 1).as_int(), 4);
    }

    #[test]
    fn test_runtime_to_value_simple() {
        assert_eq!(runtime_to_value(RuntimeValue::NIL), Value::Nil);
        assert_eq!(runtime_to_value(RuntimeValue::from_int(42)), Value::Int(42));
        assert_eq!(runtime_to_value(RuntimeValue::TRUE), Value::Bool(true));
    }

    #[test]
    fn value_to_runtime_enum_uses_the_native_hashed_enum_abi() {
        use simple_runtime::value::{
            hash_variant_discriminant, rt_enum_discriminant, rt_enum_id, rt_enum_payload, HeapObjectType,
        };

        let value = Value::Enum {
            enum_name: "Option".to_string(),
            variant: "Some".to_string(),
            payload: Some(Box::new(Value::Int(42))),
        };
        let runtime = value_to_runtime(&value);

        assert_eq!(runtime.heap_type(), Some(HeapObjectType::Enum));
        assert_eq!(rt_enum_id(runtime), i64::from(enum_runtime_type_id("Option")));
        assert_eq!(rt_enum_discriminant(runtime), i64::from(hash_variant_discriminant("Some")));
        assert_eq!(rt_enum_payload(runtime).as_int(), 42);
    }

    /// A user variant named `None` crosses the bridge with the stamp a
    /// compiled constructor gives it; the builtin `None` and other variants
    /// carry none (`rt_is_none` answers for the builtin).
    /// seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27
    #[test]
    fn value_to_runtime_stamps_a_user_none_variant() {
        use simple_runtime::value::{rt_is_none_variant, rt_is_some};

        let unit = |enum_name: &str, variant: &str| {
            value_to_runtime(&Value::Enum {
                enum_name: enum_name.to_string(),
                variant: variant.to_string(),
                payload: None,
            })
        };
        let user_none = unit("BridgeStampQ", "None");
        assert!(rt_is_none_variant(user_none) && rt_is_some(user_none));
        assert!(!rt_is_none_variant(unit("BridgeStampQ", "Here")));
        let builtin_none = unit("Option", "None");
        assert!(!rt_is_some(builtin_none) && rt_is_none_variant(builtin_none));
        assert!(!rt_is_none_variant(unit("Result", "None")));
    }

    #[test]
    fn value_to_runtime_enum_marshals_result_ok() {
        use simple_runtime::value::{hash_variant_discriminant, rt_enum_discriminant, rt_enum_id, rt_enum_payload};

        let runtime = value_to_runtime(&Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(Box::new(Value::Int(17))),
        });

        assert_eq!(rt_enum_id(runtime), i64::from(enum_runtime_type_id("Result")));
        assert_eq!(rt_enum_discriminant(runtime), i64::from(hash_variant_discriminant("Ok")));
        assert_eq!(rt_enum_payload(runtime).as_int(), 17);
    }

    #[test]
    fn value_to_runtime_enum_preserves_none_err_and_nested_payloads() {
        use simple_runtime::value::{hash_variant_discriminant, rt_enum_discriminant, rt_enum_id, rt_enum_payload};

        let none = Value::Enum {
            enum_name: "Option".to_string(),
            variant: "None".to_string(),
            payload: None,
        };
        let none_runtime = value_to_runtime(&none);
        assert_eq!(rt_enum_id(none_runtime), i64::from(enum_runtime_type_id("Option")));
        assert_eq!(rt_enum_discriminant(none_runtime), i64::from(hash_variant_discriminant("None")));
        assert_eq!(rt_enum_payload(none_runtime), RuntimeValue::NIL);

        let nested = Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Err".to_string(),
            payload: Some(Box::new(Value::Enum {
                enum_name: "Option".to_string(),
                variant: "Some".to_string(),
                payload: Some(Box::new(Value::text("payload".to_string()))),
            })),
        };
        let runtime = value_to_runtime(&nested);
        assert_eq!(rt_enum_id(runtime), i64::from(enum_runtime_type_id("Result")));
        assert_eq!(rt_enum_discriminant(runtime), i64::from(hash_variant_discriminant("Err")));
        let nested_runtime = rt_enum_payload(runtime);
        assert_eq!(rt_enum_id(nested_runtime), i64::from(enum_runtime_type_id("Option")));
        assert_eq!(rt_enum_discriminant(nested_runtime), i64::from(hash_variant_discriminant("Some")));
        assert_eq!(runtime_to_value(rt_enum_payload(nested_runtime)), Value::text("payload".to_string()));
    }

    #[test]
    fn an_enum_without_a_declaration_is_an_error_not_a_nil() {
        use simple_runtime::value::rt_enum_new;

        take_bridge_error();
        assert_eq!(
            runtime_to_value(rt_enum_new(0x7fff_fffe, 0, RuntimeValue::NIL)),
            Value::Nil
        );
        let message = take_bridge_error().expect("the conversion must report the unknown identity");
        assert!(message.contains("no enum with the runtime identity"), "{message}");

        let some = Value::Enum {
            enum_name: "Option".to_string(),
            variant: "Some".to_string(),
            payload: Some(Box::new(Value::Int(3))),
        };
        assert_eq!(runtime_to_value(value_to_runtime(&some)), some);
        assert_eq!(take_bridge_error(), None);
    }

    #[test]
    fn a_value_without_a_form_on_the_other_side_is_recorded() {
        use simple_runtime::value::rt_closure_new;

        take_bridge_error();
        assert_eq!(runtime_to_value(rt_closure_new(std::ptr::null(), 0)), Value::Nil);
        let message = take_bridge_error().expect("a closure must be reported");
        assert!(message.contains("Closure"), "{message}");

        let kind = Value::EnumType {
            enum_name: "Color".to_string(),
        };
        assert_eq!(value_to_runtime(&kind), RuntimeValue::NIL);
        assert!(take_bridge_error().is_some());

        // Bytes that are not UTF-8 have a form on both sides.
        let bytes = Value::StrBytes(std::sync::Arc::new(vec![0xe2, 0x82]));
        assert_eq!(runtime_to_value(value_to_runtime(&bytes)), bytes);
        assert_eq!(take_bridge_error(), None);
    }

    #[test]
    fn enum_marshalling_retains_the_existing_user_enum_collision_contract() {
        use simple_runtime::value::rt_enum_id;

        let first = value_to_runtime(&Value::Enum {
            enum_name: "collision.Type175882".to_string(),
            variant: "Same".to_string(),
            payload: None,
        });
        let second = value_to_runtime(&Value::Enum {
            enum_name: "collision.Type255081".to_string(),
            variant: "Same".to_string(),
            payload: None,
        });

        assert_eq!(enum_runtime_type_id("collision.Type175882"), enum_runtime_type_id("collision.Type255081"));
        assert_eq!(rt_enum_id(first), rt_enum_id(second));
    }

    #[test]
    fn high_bit_u64_runtime_roundtrip_is_lossless_and_remains_unsigned() {
        for value in [0, 7, 1u64 << 61, 1u64 << 63, u64::MAX] {
            let source = Value::UInt { value, width: 64 };
            let runtime = value_to_runtime(&source);
            assert_eq!(runtime.as_heap_u64(), Some(value));
            assert_eq!(runtime_to_value(runtime), source);
        }
    }

    #[test]
    fn heap_boxed_float_runtime_roundtrip_preserves_exact_bits() {
        for value in [0.0, -0.0, 0.1, f64::MIN_POSITIVE, f64::MAX] {
            let runtime = RuntimeValue::from_float(value);
            assert_eq!(runtime.heap_type(), Some(simple_runtime::value::HeapObjectType::Float));
            match runtime_to_value(runtime) {
                Value::Float(actual) => assert_eq!(actual.to_bits(), value.to_bits()),
                other => panic!("expected exact Float bridge value, got {other:?}"),
            }
        }
    }

    #[test]
    fn heap_boxed_wide_signed_int_runtime_roundtrip_stays_int() {
        for value in [i64::MIN, -(1i64 << 61), 1i64 << 61, i64::MAX] {
            let runtime = RuntimeValue::from_int(value);
            assert_eq!(runtime.heap_type(), Some(simple_runtime::value::HeapObjectType::Int));
            assert_eq!(runtime_to_value(runtime), Value::Int(value));
        }
    }

    #[test]
    fn enum_wrapper_is_not_implicitly_coerced_to_its_float_payload() {
        use simple_runtime::value::{rt_enum_new, rt_enum_payload};

        let payload = RuntimeValue::from_float(0.1);
        let wrapper = rt_enum_new(77, 3, payload);
        assert_eq!(runtime_to_value(wrapper), Value::Nil);
        match runtime_to_value(rt_enum_payload(wrapper)) {
            Value::Float(actual) => assert_eq!(actual.to_bits(), 0.1f64.to_bits()),
            other => panic!("explicit enum payload extraction lost float: {other:?}"),
        }
    }

    #[test]
    fn shared_text_runtime_roundtrip_preserves_unicode() {
        let value = Value::text("é🙂".to_string());
        let runtime = value_to_runtime(&value);
        assert_eq!(runtime_to_value(runtime), value);
    }

    // ========================================================================
    // S78: composite-return InterpCall gap (S68/S71 follow-up) regression tests
    //
    // Root cause: `value_to_runtime` had no arm for `Value::Dict`/`FrozenDict`,
    // so any Dict-returning function routed through the interpreter bridge
    // (`rt_interp_call` -> `interp_call_handler` -> `value_to_runtime`) had its
    // result silently collapsed to `RuntimeValue::NIL`. Downstream native
    // `Dict.len()` on NIL returns -1 (see `rt_dict_len`'s `as_typed_ptr!`
    // fallback), matching the originally reported symptom exactly.
    // ========================================================================

    #[test]
    fn value_to_runtime_packed_bytes_are_a_real_array_not_nil() {
        for value in [Value::byte_array(vec![1, 2, 255]), Value::frozen_byte_array(vec![1, 2, 255])] {
            let runtime = value_to_runtime(&value);
            assert_ne!(runtime, RuntimeValue::NIL, "packed [u8] must not collapse to NIL");
            assert_eq!(simple_runtime::value::rt_array_len(runtime), 3);
            // Same marshalling as a boxed [u8] of u8 values.
            let boxed = value_to_runtime(&Value::array(Value::byte_array_values(&[1, 2, 255])));
            for i in 0..3 {
                assert_eq!(
                    simple_runtime::value::rt_array_get(runtime, i),
                    simple_runtime::value::rt_array_get(boxed, i),
                    "element {i}"
                );
            }
        }
    }

    #[test]
    fn value_to_runtime_dict_is_a_real_native_dict_not_nil() {
        use std::collections::HashMap;

        let mut map = HashMap::new();
        map.insert("a".to_string(), Value::Int(1));
        map.insert("b".to_string(), Value::Int(2));
        let value = Value::dict(map);

        let runtime = value_to_runtime(&value);

        // Before the fix this was RuntimeValue::NIL and rt_dict_len returned -1.
        assert_ne!(runtime, RuntimeValue::NIL, "Dict must not collapse to NIL");
        assert_eq!(simple_runtime::value::rt_dict_len(runtime), 2);
    }

    #[test]
    fn value_to_runtime_dict_values_are_readable_by_key() {
        use std::collections::HashMap;

        let mut map = HashMap::new();
        map.insert("name".to_string(), Value::text("simple"));
        map.insert("count".to_string(), Value::Int(42));
        let value = Value::dict(map);

        let runtime = value_to_runtime(&value);

        let key = "count";
        let key_rv = simple_runtime::value::rt_string_new(key.as_ptr(), key.len() as u64);
        assert!(simple_runtime::value::rt_dict_contains(runtime, key_rv));
        assert_eq!(simple_runtime::value::rt_dict_get(runtime, key_rv).as_int(), 42);
    }

    #[test]
    fn value_to_runtime_dict_with_nested_composite_values_round_trips() {
        use std::collections::HashMap;

        let mut map = HashMap::new();
        map.insert(
            "items".to_string(),
            Value::array(vec![Value::Int(1), Value::Int(2), Value::Int(3)]),
        );
        let value = Value::dict(map);

        let runtime = value_to_runtime(&value);
        assert_eq!(simple_runtime::value::rt_dict_len(runtime), 1);

        let key = "items";
        let key_rv = simple_runtime::value::rt_string_new(key.as_ptr(), key.len() as u64);
        let nested = simple_runtime::value::rt_dict_get(runtime, key_rv);
        assert_eq!(simple_runtime::value::rt_array_len(nested), 3);
    }

    #[test]
    fn dict_runtime_to_value_roundtrip() {
        use std::collections::HashMap;

        let mut map = HashMap::new();
        map.insert("x".to_string(), Value::Int(10));
        map.insert("y".to_string(), Value::text("hello"));
        let value = Value::dict(map);

        let runtime = value_to_runtime(&value);
        let back = runtime_to_value(runtime);

        match (&value, &back) {
            (Value::Dict(a), Value::Dict(b)) => {
                assert_eq!(a.len(), b.len());
                for (k, v) in a.iter() {
                    assert_eq!(b.get(k), Some(v));
                }
            }
            other => panic!("expected Dict round-trip, got {:?}", other),
        }
    }

    #[test]
    fn frozen_dict_also_marshals_to_native_dict() {
        use std::collections::HashMap;
        use std::sync::Arc;

        let mut map = crate::value::DictMap::new();
        map.insert("k".to_string(), Value::Bool(true));
        let value = Value::FrozenDict(Arc::new(map));

        let runtime = value_to_runtime(&value);
        assert_ne!(runtime, RuntimeValue::NIL);
        assert_eq!(simple_runtime::value::rt_dict_len(runtime), 1);
    }

    // ---- class instances / struct values (were marshaled to NIL) ---------

    use crate::value::ClassInstance;
    use std::collections::HashMap;
    use std::sync::Arc;

    fn fields(pairs: Vec<(&str, Value)>) -> HashMap<String, Value> {
        pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect()
    }

    fn class_value(class: &str, pairs: Vec<(&str, Value)>) -> (Arc<ClassInstance>, Value) {
        let inst = Arc::new(ClassInstance::new(class.to_string(), fields(pairs)));
        (inst.clone(), Value::ClassInstance(inst))
    }

    #[test]
    fn struct_value_round_trips_name_and_nested_fields() {
        use simple_runtime::value::HeapObjectType;
        let value = Value::Object {
            class: "Point".to_string(),
            fields: Arc::new(fields(vec![
                ("x", Value::Int(3)),
                ("label", Value::text("p".to_string())),
                ("tags", Value::array(vec![Value::Int(1), Value::Int(2)])),
                (
                    "meta",
                    Value::Dict(Arc::new(fields(vec![("k", Value::Int(9))]).into_iter().collect())),
                ),
            ])),
        };
        let runtime = value_to_runtime(&value);
        assert_ne!(runtime, RuntimeValue::NIL, "struct must not marshal to nil");
        assert_eq!(runtime.heap_type(), Some(HeapObjectType::Object));
        let back = runtime_to_value(runtime);
        let Value::Object { class, fields: f } = &back else {
            panic!("expected Value::Object, got {back:?}")
        };
        assert_eq!(class, "Point");
        assert_eq!(f.get("x"), Some(&Value::Int(3)));
        assert_eq!(f.get("label"), Some(&Value::text("p".to_string())));
        assert_eq!(f.len(), 4);
        match f.get("tags") {
            Some(Value::Array(items)) => assert_eq!(items.len(), 2),
            other => panic!("tags lost: {other:?}"),
        }
        // (Enum fields are not asserted: runtime_to_value has no
        // HeapObjectType::Enum decoder yet, independent of this bridge.)
        match f.get("meta") {
            Some(Value::Dict(d)) => assert_eq!(d.get("k"), Some(&Value::Int(9))),
            other => panic!("meta lost: {other:?}"),
        }
    }

    #[test]
    fn struct_values_have_value_semantics_across_the_bridge() {
        let inner = Arc::new(fields(vec![("n", Value::Int(1))]));
        let value = Value::Object {
            class: "Box".to_string(),
            fields: inner.clone(),
        };
        let back = runtime_to_value(value_to_runtime(&value));
        match back {
            Value::Object { fields: f, .. } => assert!(!Arc::ptr_eq(&f, &inner), "struct must be a copy"),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn class_instance_round_trip_is_a_value_copy_preserving_name_and_fields() {
        let (inst, value) = class_value("Counter", vec![("count", Value::Int(7)), ("name", Value::text("c".to_string()))]);
        let runtime = value_to_runtime(&value);
        assert_ne!(runtime, RuntimeValue::NIL, "class instance must not marshal to nil");
        let back = match runtime_to_value(runtime) {
            Value::ClassInstance(back) => back,
            other => panic!("expected ClassInstance, got {other:?}"),
        };
        assert!(!Arc::ptr_eq(&back, &inst), "classes are value types: crossing copies");
        assert_eq!(back.class(), "Counter");
        assert_eq!(back.field("count"), Some(Value::Int(7)));
        assert_eq!(back.field("name"), Some(Value::text("c".to_string())));
        // A later interpreter-side mutation does not reach the crossed copy...
        inst.set_field("count".to_string(), Value::Int(8));
        assert_eq!(back.field("count"), Some(Value::Int(7)));
        // ...nor the native object (sorted fields ["count", "name"] -> slot 0).
        assert_eq!(runtime_to_value(simple_runtime::value::rt_object_field_get(runtime, 0)), Value::Int(7));
        // A native write is visible in the copy decoded afterwards.
        assert!(simple_runtime::value::rt_object_field_set(runtime, 0, RuntimeValue::from_int(42)));
        match runtime_to_value(runtime) {
            Value::ClassInstance(again) => {
                assert_eq!(again.field("count"), Some(Value::Int(42)));
                assert!(!Arc::ptr_eq(&again, &back));
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(inst.field("count"), Some(Value::Int(8)), "native write must not reach the original");
    }

    #[test]
    fn equal_class_copies_are_natively_structurally_equal() {
        let (_a, va) = class_value("Pt", vec![("x", Value::Int(1)), ("y", Value::Int(2))]);
        let (_b, vb) = class_value("Pt", vec![("x", Value::Int(1)), ("y", Value::Int(2))]);
        let (_c, vc) = class_value("Pt", vec![("x", Value::Int(1)), ("y", Value::Int(3))]);
        let ra = value_to_runtime(&va);
        let rb = value_to_runtime(&vb);
        let rc = value_to_runtime(&vc);
        assert_ne!(ra, rb, "separate allocations");
        assert_eq!(simple_runtime::value::rt_value_eq(ra, rb), 1);
        assert_eq!(simple_runtime::value::rt_value_eq(ra, rc), 0);
        // Two crossings of one instance are equal copies.
        assert_eq!(simple_runtime::value::rt_value_eq(ra, value_to_runtime(&va)), 1);
    }

    #[test]
    fn class_round_trip_works_from_two_threads() {
        let handles: Vec<_> = (0..2i64)
            .map(|t| {
                std::thread::spawn(move || {
                    for i in 0..200i64 {
                        let (_inst, value) = class_value(
                            if t == 0 { "ThreadA" } else { "ThreadB" },
                            vec![("i", Value::Int(i)), ("t", Value::Int(t))],
                        );
                        match runtime_to_value(value_to_runtime(&value)) {
                            Value::ClassInstance(back) => {
                                assert_eq!(back.field("i"), Some(Value::Int(i)));
                                assert_eq!(back.field("t"), Some(Value::Int(t)));
                            }
                            other => panic!("{other:?}"),
                        }
                    }
                })
            })
            .collect();
        for h in handles {
            h.join().expect("thread panicked");
        }
    }

    #[test]
    fn self_referencing_class_instance_terminates_and_keeps_the_cycle() {
        let (inst, value) = class_value("Node", vec![("id", Value::Int(1))]);
        inst.set_field("next".to_string(), value.clone());
        let runtime = value_to_runtime(&value);
        // Break the interpreter cycle so the test does not leak the Arc.
        inst.set_field("next".to_string(), Value::Nil);
        assert_ne!(runtime, RuntimeValue::NIL);
        // Native side: the `next` slot (sorted ["id", "next"] -> 1) is the same object.
        assert_eq!(simple_runtime::value::rt_object_field_get(runtime, 1), runtime);
        // Decoding the native cycle terminates and yields one copied instance.
        match runtime_to_value(runtime) {
            Value::ClassInstance(back) => {
                assert!(!Arc::ptr_eq(&back, &inst));
                match back.field("next") {
                    Some(Value::ClassInstance(n)) => assert!(Arc::ptr_eq(&n, &back)),
                    other => panic!("next lost: {other:?}"),
                }
                back.set_field("next".to_string(), Value::Nil); // break cycle
            }
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn two_aliases_of_one_instance_marshal_to_one_object() {
        let (_inst, value) = class_value("Shared", vec![("v", Value::Int(1))]);
        let runtime = value_to_runtime(&Value::array(vec![value.clone(), value.clone()]));
        let a = simple_runtime::value::rt_array_get(runtime, 0);
        let b = simple_runtime::value::rt_array_get(runtime, 1);
        assert_eq!(a, b, "two aliases inside one crossing become one object");
        assert_ne!(a, RuntimeValue::NIL);
        // A separate crossing is a separate copy.
        assert_ne!(value_to_runtime(&value), a);
    }

    #[test]
    fn class_inside_struct_and_struct_inside_class_round_trip() {
        let (inst, class_v) = class_value("Owner", vec![("k", Value::Int(2))]);
        let s = Value::Object {
            class: "Holder".to_string(),
            fields: Arc::new(fields(vec![("owner", class_v.clone())])),
        };
        match runtime_to_value(value_to_runtime(&s)) {
            Value::Object { class, fields: f } => {
                assert_eq!(class, "Holder");
                match f.get("owner") {
                    Some(Value::ClassInstance(o)) => {
                        assert!(!Arc::ptr_eq(o, &inst));
                        assert_eq!(o.field("k"), Some(Value::Int(2)));
                    }
                    other => panic!("{other:?}"),
                }
            }
            other => panic!("{other:?}"),
        }
        inst.set_field("pt".to_string(), s);
        match runtime_to_value(value_to_runtime(&class_v)) {
            Value::ClassInstance(o) => assert!(matches!(o.field("pt"), Some(Value::Object { .. }))),
            other => panic!("{other:?}"),
        }
        inst.set_field("pt".to_string(), Value::Nil); // break the Arc cycle
    }

    #[test]
    fn foreign_runtime_objects_still_decode_to_nil() {
        // A RuntimeObject whose class id the bridge never registered.
        let foreign = simple_runtime::value::rt_object_new(7, 1);
        super::take_bridge_error();
        assert_eq!(runtime_to_value(foreign), Value::Nil);
        assert!(super::take_bridge_error().is_some_and(|message| message.contains("unknown class 7")));
        let unregistered = simple_runtime::value::rt_object_new(0x7fff_fff0, 1);
        assert_eq!(runtime_to_value(unregistered), Value::Nil);
    }

    #[test]
    fn compiled_struct_layout_round_trips_scalar_float_and_vtable_fields() {
        let _lock = super::COMPILED_STRUCT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _guard = super::CompiledStructLayoutGuard::new();
        let type_id = crate::codegen::shared::struct_runtime_type_id("SmfBridgeUnitRec");
        let fake_vtable: usize = 0x1234_5678;
        super::replace_compiled_struct_layouts(vec![super::CompiledStructLayout {
            canonical_name: "SmfBridgeUnitRec".to_string(),
            display_name: "SmfBridgeUnitRec".to_string(),
            type_id,
            is_class: false,
            byte_size: 40,
            has_vtable: true,
            vtable_symbol: Some("__vtable_SmfBridgeUnitRec".to_string()),
            vtable_ptr: fake_vtable,
            fields: vec![
                super::CompiledFieldLayout {
                    name: "x".to_string(),
                    byte_offset: 8,
                    kind: super::CompiledFieldKind::I64,
                },
                super::CompiledFieldLayout {
                    name: "y".to_string(),
                    byte_offset: 16,
                    kind: super::CompiledFieldKind::F32,
                },
                super::CompiledFieldLayout {
                    name: "flag".to_string(),
                    byte_offset: 24,
                    kind: super::CompiledFieldKind::Bool,
                },
                super::CompiledFieldLayout {
                    name: "label".to_string(),
                    byte_offset: 32,
                    kind: super::CompiledFieldKind::Tagged,
                },
            ],
        }]);

        let val = Value::Object {
            class: "SmfBridgeUnitRec".to_string(),
            fields: Arc::new(fields(vec![
                ("x", Value::Int(17)),
                ("y", Value::Float32(2.5)),
                ("flag", Value::Bool(true)),
                ("label", Value::text("ok".to_string())),
            ])),
        };
        let rv = value_to_runtime(&val);
        assert_eq!(simple_runtime::value::rt_struct_type_id_of(rv), type_id);
        let base = (rv.to_raw() as usize) & !7usize;
        let stored_vt = unsafe { simple_runtime::value::read_struct_u64(base, 0) } as usize;
        assert_eq!(stored_vt, fake_vtable, "vtable header must sit at offset 0");

        let back = runtime_to_value(rv);
        let Value::Object { class, fields: back_fields } = back else {
            panic!("expected Value::Object back, got {back:?}");
        };
        assert_eq!(class, "SmfBridgeUnitRec");
        assert_eq!(back_fields.get("x"), Some(&Value::Int(17)));
        assert_eq!(back_fields.get("y"), Some(&Value::Float32(2.5)));
        assert_eq!(back_fields.get("flag"), Some(&Value::Bool(true)));
        assert_eq!(back_fields.get("label"), Some(&Value::text("ok".to_string())));
    }

    #[test]
    fn trait_object_without_vtable_is_rejected_fail_closed() {
        let _lock = super::COMPILED_STRUCT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _guard = super::CompiledStructLayoutGuard::new();
        let plain_id = crate::codegen::shared::struct_runtime_type_id("PlainNoVtableRec");
        let zero_vt_id = crate::codegen::shared::struct_runtime_type_id("ZeroVtableRec");
        super::replace_compiled_struct_layouts(vec![
            super::CompiledStructLayout {
                canonical_name: "PlainNoVtableRec".to_string(),
                display_name: "PlainNoVtableRec".to_string(),
                type_id: plain_id,
                is_class: false,
                byte_size: 8,
                has_vtable: false,
                vtable_symbol: None,
                vtable_ptr: 0,
                fields: vec![super::CompiledFieldLayout {
                    name: "x".to_string(),
                    byte_offset: 0,
                    kind: super::CompiledFieldKind::I64,
                }],
            },
            super::CompiledStructLayout {
                canonical_name: "ZeroVtableRec".to_string(),
                display_name: "ZeroVtableRec".to_string(),
                type_id: zero_vt_id,
                is_class: false,
                byte_size: 16,
                has_vtable: true,
                vtable_symbol: Some("__vtable_ZeroVtableRec".to_string()),
                vtable_ptr: 0,
                fields: vec![super::CompiledFieldLayout {
                    name: "x".to_string(),
                    byte_offset: 8,
                    kind: super::CompiledFieldKind::I64,
                }],
            },
        ]);

        for name in ["PlainNoVtableRec", "ZeroVtableRec"] {
            super::take_bridge_error();
            let trait_val = Value::TraitObject {
                trait_name: "SomeTrait".to_string(),
                inner: Box::new(Value::Object {
                    class: name.to_string(),
                    fields: Arc::new(fields(vec![("x", Value::Int(5))])),
                }),
            };
            let rv = value_to_runtime(&trait_val);
            assert_eq!(rv, RuntimeValue::NIL, "{name}: trait object without valid vtable must fail closed");
            assert!(
                super::take_bridge_error().is_some_and(|m| m.contains("trait object")),
                "{name}: expected fail-closed bridge error"
            );
        }
    }

    #[test]
    fn invalid_layout_rejected_and_raii_guard_clears_on_drop_and_unwind() {
        let _lock = super::COMPILED_STRUCT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let valid_id = crate::codegen::shared::struct_runtime_type_id("RaiiGuardRec");
        let invalid_id = crate::codegen::shared::struct_runtime_type_id("InvalidOffsetRec");
        let run_with_unwind = std::panic::catch_unwind(|| {
            let _guard = super::CompiledStructLayoutGuard::new();
            super::replace_compiled_struct_layouts(vec![
                super::CompiledStructLayout {
                    canonical_name: "RaiiGuardRec".to_string(),
                    display_name: "RaiiGuardRec".to_string(),
                    type_id: valid_id,
                    is_class: false,
                    byte_size: 8,
                    has_vtable: false,
                    vtable_symbol: None,
                    vtable_ptr: 0,
                    fields: vec![super::CompiledFieldLayout {
                        name: "v".to_string(),
                        byte_offset: 0,
                        kind: super::CompiledFieldKind::I64,
                    }],
                },
                super::CompiledStructLayout {
                    canonical_name: "InvalidOffsetRec".to_string(),
                    display_name: "InvalidOffsetRec".to_string(),
                    type_id: invalid_id,
                    is_class: false,
                    byte_size: 8,
                    has_vtable: false,
                    vtable_symbol: None,
                    vtable_ptr: 0,
                    fields: vec![super::CompiledFieldLayout {
                        name: "bad".to_string(),
                        byte_offset: 8,
                        kind: super::CompiledFieldKind::I64,
                    }],
                },
            ]);
            let valid_rv = value_to_runtime(&Value::Object {
                class: "RaiiGuardRec".to_string(),
                fields: Arc::new(fields(vec![("v", Value::Int(9))])),
            });
            assert_eq!(simple_runtime::value::rt_struct_type_id_of(valid_rv), valid_id);
            let invalid_rv = value_to_runtime(&Value::Object {
                class: "InvalidOffsetRec".to_string(),
                fields: Arc::new(fields(vec![("bad", Value::Int(1))])),
            });
            // Invalid layout must not be registered in compiled_struct_bridge,
            // so it falls back to object_bridge (rt_struct_type_id == 0).
            assert_eq!(simple_runtime::value::rt_struct_type_id_of(invalid_rv), 0);
            panic!("intentional unwind to verify RAII guard");
        });
        assert!(run_with_unwind.is_err());

        // After unwind, CompiledStructLayoutGuard must have cleared the registry.
        let after_rv = value_to_runtime(&Value::Object {
            class: "RaiiGuardRec".to_string(),
            fields: Arc::new(fields(vec![("v", Value::Int(9))])),
        });
        assert_eq!(
            simple_runtime::value::rt_struct_type_id_of(after_rv),
            0,
            "registry must be empty after RAII guard drop on unwind"
        );
    }

    #[test]
    fn result_generic_and_aliased_float_enums_round_trip_with_raw_flag_and_preserve_any() {
        use simple_parser::Parser;
        use simple_runtime::value::{rt_enum_payload, RuntimeEnum, RT_ENUM_FLAG_RAW_F64_PAYLOAD};

        struct InterpStateGuard;
        impl Drop for InterpStateGuard {
            fn drop(&mut self) {
                crate::interpreter_sffi::clear_interpreter_state();
            }
        }
        let _guard = InterpStateGuard;

        let source = "\
type Real = f64
enum Boxed<T>:
    Val(v: T)
    Empty
enum Measure:
    Exact(v: Real)
    Small(v: f32)
enum NamedNone:
    None(v: f64)
";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse enum bridge fixture");
        crate::interpreter_sffi::init_interpreter_state(&module.items);

        let result_f64_ty = Type::Generic {
            name: "Result".to_string(),
            args: vec![Type::Simple("f64".to_string()), Type::Simple("text".to_string())],
        };
        let result_err_f64_ty = Type::Generic {
            name: "Result".to_string(),
            args: vec![Type::Simple("i64".to_string()), Type::Simple("f64".to_string())],
        };
        let result_any_ty = Type::Generic {
            name: "Result".to_string(),
            args: vec![Type::Simple("any".to_string()), Type::Simple("text".to_string())],
        };
        let boxed_f64_ty = Type::Generic {
            name: "Boxed".to_string(),
            args: vec![Type::Simple("f64".to_string())],
        };
        let boxed_f32_ty = Type::Generic {
            name: "Boxed".to_string(),
            args: vec![Type::Simple("f32".to_string())],
        };
        let boxed_any_ty = Type::Generic {
            name: "Boxed".to_string(),
            args: vec![Type::Simple("any".to_string())],
        };

        let enum_flag = |rv: RuntimeValue| -> u16 {
            let ptr = rv.as_heap_ptr() as *const RuntimeEnum;
            unsafe { (*ptr).header.reserved }
        };

        // Result<f64, text> Ok(2.5), Ok(-0.0), Ok(0.0)
        for sample in [2.5_f64, -0.0_f64, 0.0_f64, 0.1_f64] {
            let val = Value::Enum {
                enum_name: "Result".to_string(),
                variant: "Ok".to_string(),
                payload: Some(Box::new(Value::Float(sample))),
            };
            let rv = value_to_runtime_with_type(&val, Some(&result_f64_ty));
            assert_ne!(enum_flag(rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
            assert_eq!(rt_enum_payload(rv).to_raw(), sample.to_bits());
            let back = runtime_to_value(rv);
            match back {
                Value::Enum {
                    enum_name,
                    variant,
                    payload,
                } => {
                    assert_eq!(enum_name, "Result");
                    assert_eq!(variant, "Ok");
                    match payload.as_deref() {
                        Some(Value::Float(got)) => assert_eq!(got.to_bits(), sample.to_bits()),
                        other => panic!("expected Float, got {other:?}"),
                    }
                }
                other => panic!("expected Enum, got {other:?}"),
            }
        }

        // Result<i64, f64> Err(2.5)
        let err_val = Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Err".to_string(),
            payload: Some(Box::new(Value::Float(2.5))),
        };
        let err_rv = value_to_runtime_with_type(&err_val, Some(&result_err_f64_ty));
        assert_ne!(enum_flag(err_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert_eq!(rt_enum_payload(err_rv).to_raw(), 2.5_f64.to_bits());
        assert_eq!(runtime_to_value(err_rv), err_val);

        // Result<any, text> Ok(2.5) must stay a tagged HeapFloat (no raw flag)
        let any_ok = Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(Box::new(Value::Float(2.5))),
        };
        let any_rv = value_to_runtime_with_type(&any_ok, Some(&result_any_ty));
        assert_eq!(enum_flag(any_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert!(rt_enum_payload(any_rv).as_heap_float_ptr().is_some());
        assert_eq!(runtime_to_value(any_rv), any_ok);

        // Boxed<f64>, Boxed<f32>, Boxed<any>
        let b64 = Value::Enum {
            enum_name: "Boxed".to_string(),
            variant: "Val".to_string(),
            payload: Some(Box::new(Value::Float(3.25))),
        };
        let b64_rv = value_to_runtime_with_type(&b64, Some(&boxed_f64_ty));
        assert_ne!(enum_flag(b64_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert_eq!(rt_enum_payload(b64_rv).to_raw(), 3.25_f64.to_bits());
        assert_eq!(runtime_to_value(b64_rv), b64);

        let b32 = Value::Enum {
            enum_name: "Boxed".to_string(),
            variant: "Val".to_string(),
            payload: Some(Box::new(Value::Float32(1.5))),
        };
        let b32_rv = value_to_runtime_with_type(&b32, Some(&boxed_f32_ty));
        assert_ne!(enum_flag(b32_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert_eq!(rt_enum_payload(b32_rv).to_raw(), 1.5_f64.to_bits());
        assert_eq!(
            runtime_to_value(b32_rv),
            Value::Enum {
                enum_name: "Boxed".to_string(),
                variant: "Val".to_string(),
                payload: Some(Box::new(Value::Float(1.5))),
            }
        );

        let bany_rv = value_to_runtime_with_type(&b64, Some(&boxed_any_ty));
        assert_eq!(enum_flag(bany_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert!(rt_enum_payload(bany_rv).as_heap_float_ptr().is_some());
        assert_eq!(runtime_to_value(bany_rv), b64);

        // Type-aliased f64 and concrete f32 fields without explicit expected_ty
        let exact = Value::Enum {
            enum_name: "Measure".to_string(),
            variant: "Exact".to_string(),
            payload: Some(Box::new(Value::Float(4.5))),
        };
        let exact_rv = value_to_runtime(&exact);
        assert_ne!(enum_flag(exact_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert_eq!(rt_enum_payload(exact_rv).to_raw(), 4.5_f64.to_bits());
        assert_eq!(runtime_to_value(exact_rv), exact);

        let small = Value::Enum {
            enum_name: "Measure".to_string(),
            variant: "Small".to_string(),
            payload: Some(Box::new(Value::Float32(0.5))),
        };
        let small_rv = value_to_runtime(&small);
        assert_ne!(enum_flag(small_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert_eq!(rt_enum_payload(small_rv).to_raw(), 0.5_f64.to_bits());

        // User variant named `None` with a float payload must keep RT_ENUM_FLAG_RAW_F64_PAYLOAD
        let named_none = Value::Enum {
            enum_name: "NamedNone".to_string(),
            variant: "None".to_string(),
            payload: Some(Box::new(Value::Float(1.0 + f64::EPSILON))),
        };
        let named_none_rv = value_to_runtime(&named_none);
        assert_ne!(enum_flag(named_none_rv) & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
        assert_eq!(rt_enum_payload(named_none_rv).to_raw(), (1.0 + f64::EPSILON).to_bits());
        assert_eq!(runtime_to_value(named_none_rv), named_none);
    }
}
