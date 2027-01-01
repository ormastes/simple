/// Reserved marker tagging a `Dict` entry that bundles its original
/// (non-scalar) key alongside its value -- see `Value::wrap_dict_entry`.
/// Uses this codebase's existing double-underscore convention for reserved
/// internal names (`__setitem__`, `__getitem__`).
const DICT_ENTRY_MARKER: &str = "__dict_entry__";

/// Whether a stored dict value is a `wrap_dict_entry` marker tuple:
/// `Tuple([Symbol("__dict_entry__"), original_key, actual_value])`.
fn is_dict_entry_marker(items: &[Value]) -> bool {
    items.len() == 3 && matches!(&items[0], Value::Symbol(s) if s == DICT_ENTRY_MARKER)
}

/// Marks a composite key that directly holds a NaN with the address of its
/// storage. NaN is not equal to itself, so such a key only equals the very
/// same object; the dict entry keeps the key, so the address stays its own.
fn nan_identity<T: ?Sized>(parts: impl IntoIterator<Item = impl std::borrow::Borrow<Value>>, storage: *const T) -> String {
    let nan = parts.into_iter().any(|part| match part.borrow() {
        Value::Float(f) => f.is_nan(),
        Value::Float32(f) => f.is_nan(),
        _ => false,
    });
    if nan { format!("@{:p}", storage) } else { String::new() }
}

/// The single iteration-order helper for `Value::Dict` / `Value::FrozenDict`.
///
/// **Contract: `Dict` iterates in INSERTION order on every engine** (owner
/// decision 2026-11-06, `doc/07_guide/language/dict_iteration_order.md`). A new
/// key is appended; replacing a value keeps the key's position; removing a key
/// (`shift_remove`) drops it, and re-adding appends it at the end.
///
/// Every order-visible dict boundary -- `keys()`, `values()`, `entries()` /
/// `items()`, `for (k, v) in dict`, and dict `to_display_string` /
/// `to_debug_string` -- routes through this function so they agree with each
/// other and with the compiled runtime's `RuntimeDict` (insertion stamps,
/// `runtime/src/value/dict.rs`) and the C runtime's `RtCoreDict`.
pub fn dict_entries_ordered(map: &DictMap) -> Vec<(&String, &Value)> {
    map.iter().collect()
}

/// Field names of every struct and class declaration, by type name, in
/// declaration order. Same-named types of several modules keep one entry each.
/// Process-wide so that interpreter threads render like the thread that loaded
/// the module.
static DECLARED_FIELD_ORDERS: std::sync::RwLock<std::collections::BTreeMap<String, Vec<Vec<String>>>> =
    std::sync::RwLock::new(std::collections::BTreeMap::new());

/// Remember the declared field order of the structs and classes in `items`.
pub(crate) fn record_declared_field_orders(items: &[simple_parser::ast::Node]) {
    use simple_parser::ast::Node;
    let mut orders = DECLARED_FIELD_ORDERS
        .write()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    for item in items {
        let (name, fields) = match item {
            Node::Struct(d) => (&d.name, &d.fields),
            Node::Class(d) => (&d.name, &d.fields),
            _ => continue,
        };
        let layout: Vec<String> = fields.iter().map(|field| field.name.clone()).collect();
        let layouts = orders.entry(name.clone()).or_default();
        // Last, so that the newest of two equal candidates is taken when one
        // process runs several programs.
        layouts.retain(|known| *known != layout);
        layouts.push(layout);
    }
}

/// Entries of a struct or class value in declaration order. The field map is a
/// hash map, so its own order changes from run to run. Fields that no recorded
/// declaration has follow by name.
fn fields_in_declared_order<'a>(
    class: &str,
    fields: impl Iterator<Item = (&'a String, &'a Value)>,
) -> Vec<(&'a String, &'a Value)> {
    let mut entries: Vec<(&String, &Value)> = fields.collect();
    if entries.len() < 2 {
        return entries;
    }
    let orders = DECLARED_FIELD_ORDERS
        .read()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let layout = orders
        .get(class)
        .or_else(|| orders.get(crate::interpreter::flatten_owner_source_name(class)))
        .and_then(|layouts| {
            let known = |layout: &&Vec<String>| entries.iter().filter(|(name, _)| layout.contains(name)).count();
            // Most fields in common; of those the declaration with no field left over.
            layouts.iter().max_by_key(|layout| (known(layout), std::cmp::Reverse(layout.len())))
        });
    entries.sort_by_key(|(name, _)| {
        let declared = layout.and_then(|layout| layout.iter().position(|field| field == *name));
        (declared.unwrap_or(usize::MAX), *name)
    });
    entries
}

/// What stands for a value below [`MAX_DISPLAY_LEVELS`].
const DISPLAY_TOO_DEEP: &str = "...";

/// Levels of structs, classes and the enums inside them that a rendered value
/// shows, the same number as in native code (decision 2026-12-26).
/// Bug: interpolation_struct_tuple_dict_print_labels_not_values_2026-12-26.
const MAX_DISPLAY_LEVELS: usize = 32;

thread_local! {
    /// The open levels: the address of a class instance, 0 for a plain value.
    static DISPLAY_LEVELS: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// One open level of `to_display_string`, closed when it is dropped.
struct DisplayLevel;

impl DisplayLevel {
    /// `None` when the limit is reached.
    fn enter(addr: usize) -> Option<Self> {
        DISPLAY_LEVELS.with(|cell| {
            let mut levels = cell.borrow_mut();
            if levels.len() >= MAX_DISPLAY_LEVELS {
                return None;
            }
            levels.push(addr);
            Some(Self)
        })
    }

    fn is_open(addr: usize) -> bool {
        DISPLAY_LEVELS.with(|cell| cell.borrow().contains(&addr))
    }

    fn in_record() -> bool {
        DISPLAY_LEVELS.with(|cell| !cell.borrow().is_empty())
    }
}

impl Drop for DisplayLevel {
    fn drop(&mut self) {
        DISPLAY_LEVELS.with(|cell| {
            cell.borrow_mut().pop();
        });
    }
}

/// Whether a rendered float came out looking like a plain integer (`1`, `-3`,
/// `0`) and therefore needs a `.0` appended to stay recognisable as a float.
///
/// Deliberately a whitelist of digits and a leading `-`, not a "contains no
/// `.`" test: `inf`, `-inf` and `NaN` carry letters, so they fall out here and
/// pass through untouched.
fn float_text_is_integer_looking(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit() || b == b'-')
}

/// Render an `f64` the way a float has to read in text.
///
/// **Rule: the shortest decimal string that parses back to the exact same
/// `f64`, with `.0` forced onto anything that came out integer-looking.**
///
/// Rust's `{}` for `f64` is already a shortest-round-trip renderer and never
/// falls back to scientific notation, so it supplies the round-trip half of the
/// rule for free; all this adds is the `.0`, so `1.0` renders as `"1.0"` rather
/// than `"1"` and a serialized float cannot read back as an integer.
///
/// Why not the obvious alternatives: `%g`-style formatting silently drops the
/// trailing `.0` (that is the defect this fixes,
/// `doc/08_tracking/bug/f64_integral_to_text_drops_fraction_2026-07-25.md`),
/// while switching to a fixed `%f`/`{:.N}` precision would turn `1.5` into
/// `"1.500000"` and -- far worse -- turn `1e-300` into `"0.000...0"`, a string
/// that parses back to `0.0`. Round-trip fidelity outranks prettiness, so
/// neither is acceptable.
///
/// This is the same rule the native runtime's `rt_raw_f64_to_string`
/// (`src/runtime/runtime_native.c`) applies, so interpreted and compiled output
/// agree on `1.0` -> `"1.0"`, `0.1` -> `"0.1"`, `inf`/`NaN` verbatim.
pub fn format_f64_display(f: f64) -> String {
    let s = f.to_string();
    if float_text_is_integer_looking(&s) {
        s + ".0"
    } else {
        s
    }
}

/// `f32` sibling of [`format_f64_display`], applying the identical rule to
/// `f32`'s own shortest-round-trip renderer -- widening to `f64` first would
/// expose the single-precision value's binary-expansion digits (`0.1f32` ->
/// `"0.10000000149011612"`), which is not what the value is.
pub fn format_f32_display(f: f32) -> String {
    let s = f.to_string();
    if float_text_is_integer_looking(&s) {
        s + ".0"
    } else {
        s
    }
}

impl Value {
    pub fn as_int(&self) -> Result<i64, CompileError> {
        match self {
            Value::Int(i) => Ok(*i),
            Value::UInt { value, .. } => Ok(*value as i64),
            Value::Float(f) => Ok(*f as i64),
            Value::Float32(f) => Ok(*f as i64),
            Value::Bool(b) => Ok(if *b { 1 } else { 0 }),
            Value::Unit { value, .. } => value.as_int(),
            Value::Unique(u) => u.inner().as_int(),
            Value::Shared(s) => s.inner().as_int(),
            Value::Weak(w) => w.upgrade_inner().unwrap_or(Value::Nil).as_int(),
            Value::Handle(h) => h.resolve_inner().unwrap_or(Value::Nil).as_int(),
            Value::Borrow(b) => b.inner().as_int(),
            Value::BorrowMut(b) => b.inner().as_int(),
            // Newtype wrapper: object with single `value` field auto-unwraps to inner.
            Value::Object { fields, .. } if fields.len() == 1 && fields.contains_key("value") => {
                fields.get("value").unwrap().as_int()
            }
            // Only `unit`/numeric-`newtype` record classes unwrap; an ordinary class
            // with a lone `value` field (and methods) must not silently become an int.
            Value::ClassInstance(inst)
                if inst.with_fields(|f| f.len() == 1 && f.contains_key("value"))
                    && crate::interpreter_unit::is_record_unit_class(inst.class()) =>
            {
                inst.field("value").unwrap().as_int()
            }
            Value::Str(_) => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("expected integer type, got string");
                Err(CompileError::semantic_with_context(
                    "type mismatch: cannot convert string to int",
                    ctx,
                ))
            }
            Value::Symbol(_) => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("expected integer type, got symbol");
                Err(CompileError::semantic_with_context(
                    "type mismatch: cannot convert symbol to int",
                    ctx,
                ))
            }
            Value::Nil => Ok(0),
            other => {
                report_conversion_failure("int", other);
                // Name the enum/variant so the error is attributable without a
                // backtrace (bug native_build_enum_to_int_mismatch_after_hir_2026-09-01).
                let actual_type: String = match other {
                    Value::Enum { enum_name, variant, .. } => format!("enum {}::{}", enum_name, variant),
                    _ => self.type_name().to_string(),
                };
                if std::env::var("SIMPLE_DEBUG_AS_INT_BT").is_ok() {
                    if let Value::Function { name, .. } = other {
                        eprintln!(
                            "[DEBUG as_int] Value::Function name={:?} bt=\n{}",
                            name,
                            std::backtrace::Backtrace::force_capture()
                        );
                    } else {
                        eprintln!(
                            "[DEBUG as_int] {} bt=\n{}",
                            actual_type,
                            std::backtrace::Backtrace::force_capture()
                        );
                    }
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help(format!("expected integer type, got {}", actual_type));
                Err(CompileError::semantic_with_context(
                    format!("type mismatch: cannot convert {} to int", actual_type),
                    ctx,
                ))
            }
        }
    }

    pub fn as_float(&self) -> Result<f64, CompileError> {
        match self {
            Value::Float(f) => Ok(*f),
            Value::Float32(f) => Ok(*f as f64),
            Value::Int(i) => Ok(*i as f64),
            Value::UInt { value, .. } => Ok(*value as f64),
            Value::Bool(b) => Ok(if *b { 1.0 } else { 0.0 }),
            Value::Unit { value, .. } => value.as_float(),
            Value::Unique(u) => u.inner().as_float(),
            Value::Shared(s) => s.inner().as_float(),
            Value::Weak(w) => w.upgrade_inner().unwrap_or(Value::Nil).as_float(),
            Value::Handle(h) => h.resolve_inner().unwrap_or(Value::Nil).as_float(),
            Value::Borrow(b) => b.inner().as_float(),
            Value::BorrowMut(b) => b.inner().as_float(),
            // Newtype wrapper: object with single `value` field auto-unwraps to inner.
            Value::Object { fields, .. } if fields.len() == 1 && fields.contains_key("value") => {
                fields.get("value").unwrap().as_float()
            }
            Value::Nil => Ok(0.0),
            other => {
                let actual_type = self.type_name();
                report_conversion_failure("float", other);
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help(format!("expected float type, got {}", actual_type));
                Err(CompileError::semantic_with_context(
                    format!("type mismatch: cannot convert {} to float", actual_type),
                    ctx,
                ))
            }
        }
    }

    pub fn to_key_string(&self) -> String {
        match self {
            Value::Int(i) => i.to_string(),
            Value::UInt { value, .. } => value.to_string(),
            Value::Float(f) => f.to_string(),
            Value::Float32(f) => f.to_string(),
            Value::Bool(b) => b.to_string(),
            Value::Str(s) => s.as_ref().clone(),
            Value::Symbol(s) => s.clone(),
            Value::Unit { value, suffix, .. } => format!("{}_{}", value.to_key_string(), suffix),
            Value::Unique(u) => u.inner().to_key_string(),
            Value::Shared(s) => s.inner().to_key_string(),
            Value::Weak(w) => w.upgrade_inner().unwrap_or(Value::Nil).to_key_string(),
            Value::Handle(h) => h.resolve_inner().unwrap_or(Value::Nil).to_key_string(),
            Value::Borrow(b) => b.inner().to_key_string(),
            Value::BorrowMut(b) => b.inner().to_key_string(),
            Value::NativeFunction(native) => format!("<native:{}>", native.name),
            Value::Nil => "nil".to_string(),
            // Composite keys: canonicalize instead of relying on the derived
            // `Debug` catch-all below. `fields` on `Value::Object` is an
            // `Arc<HashMap<String, Value>>`, and Rust's std `HashMap` seeds a
            // fresh, randomized hasher per instance -- two structurally equal
            // structs built as separate literals can iterate their fields in
            // a different order, so `format!("{:?}", ...)` is NOT a stable
            // function of value. That let two value-equal struct keys hash to
            // DIFFERENT dict-map keys, breaking key equality (root cause of
            // the over-count/duplicate-entry drift in
            // dict_struct_key_iteration_single_entry_2026-06-13). Sort field
            // names so the string is deterministic regardless of HashMap
            // iteration order.
            Value::Object { class, fields } => {
                let mut names: Vec<&String> = fields.keys().collect();
                names.sort();
                let parts: Vec<String> = names
                    .into_iter()
                    .map(|name| format!("{}={}", name, fields.get(name).unwrap().part_key_string()))
                    .collect();
                format!("{}{{{}}}{}", class, parts.join(","), nan_identity(fields.values(), Arc::as_ptr(fields)))
            }
            // Reference-class instances are keyed identically to value structs:
            // the same canonical sorted-field form the `Value::Object` arm
            // produces. Without this arm a `class`-keyed Dict keyed on
            // `format!("{other:?}")` below, whose HashMap field order is
            // randomized per instance -- two structurally equal class keys
            // landed in different buckets, so a copied/equal class key missed
            // lookups and memoization under-reported, even though `==` on the
            // same pair is structural (residual of
            // dict_struct_key_identity_keyed_copied_key_misses_2026-09-13 on
            // the interpreter lane). The snapshot under the read lock is a
            // plain HashMap, exactly like the Object arm's `fields`.
            Value::ClassInstance(instance) => {
                let fields = instance.fields_snapshot();
                let mut names: Vec<&String> = fields.keys().collect();
                names.sort();
                let parts: Vec<String> = names
                    .into_iter()
                    .map(|name| format!("{}={}", name, fields.get(name).unwrap().part_key_string()))
                    .collect();
                let nan = nan_identity(fields.values(), Arc::as_ptr(instance));
                format!("{}{{{}}}{nan}", instance.class(), parts.join(","))
            }
            Value::Enum {
                enum_name,
                variant,
                payload,
            } => match payload {
                Some(p) => format!("{}::{}({})", enum_name, variant, p.part_key_string()),
                None => format!("{}::{}", enum_name, variant),
            },
            Value::Tuple(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.part_key_string()).collect();
                format!("({})", parts.join(","))
            }
            Value::LabeledTuple { labels, values } => {
                let parts: Vec<String> = labels
                    .iter()
                    .zip(values.iter())
                    .map(|(l, v)| format!("{}={}", l, v.part_key_string()))
                    .collect();
                format!("({})", parts.join(","))
            }
            Value::Array(items) | Value::FrozenArray(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.part_key_string()).collect();
                format!("[{}]{}", parts.join(","), nan_identity(items.iter(), Arc::as_ptr(items)))
            }
            Value::ByteArray(items) | Value::FrozenByteArray(items) => {
                let parts: Vec<String> = items.iter().map(u8::to_string).collect();
                format!("[{}]", parts.join(","))
            }
            // A dict used as a key: canonical, order-INDEPENDENT form (sorted
            // entries), since `==` on dicts ignores insertion order.
            Value::Dict(map) | Value::FrozenDict(map) => {
                let mut parts: Vec<String> =
                    map.iter().map(|(k, v)| format!("{}:{}", k, v.part_key_string())).collect();
                parts.sort();
                format!("{{{}}}", parts.join(","))
            }
            other => format!("{other:?}"),
        }
    }

    /// The text of a value inside a composite key. Composite keys are equal
    /// when `==` says so, and there `-0.0 == 0.0`. A float that is itself the
    /// key is compared by its bits, as compiled code does.
    /// Bug: interpreter_struct_dict_key_float_not_compared_as_eq_2026-12-24.
    fn part_key_string(&self) -> String {
        match self {
            Value::Float(f) if *f == 0.0 => "0".to_string(),
            Value::Float32(f) if *f == 0.0 => "0".to_string(),
            other => other.to_key_string(),
        }
    }

    /// Whether `to_key_string()` on this value is a type-preserving round
    /// trip, i.e. the interpreter's `Dict` (a `HashMap<String, Value>`
    /// keyed by `to_key_string()`) never needs extra bookkeeping to hand
    /// the original key back on iteration. True for text-like keys, which
    /// read back unchanged from the string key;
    /// false for numbers, bools and composites (struct/enum/tuple/array) whose
    /// `to_key_string()` is a canonical-but-lossy serialization.
    ///
    /// See `dict_struct_key_iteration_single_entry_2026-06-13`: iterating a
    /// struct-keyed `Dict` used to yield the map's raw string key (or crash
    /// on field access) instead of the original struct because the map
    /// value slot only ever stored the associated *value*, never the key.
    /// `wrap_dict_entry`/`unwrap_dict_entry`/`dict_entry_key_for_iteration`
    /// close that gap for non-scalar keys only, so scalar-keyed dict
    /// behavior (int/text/bool/float/nil) is completely unchanged.
    pub fn dict_key_round_trips(&self) -> bool {
        match self {
            // Numbers and bools are NOT self-describing: `to_key_string` flattens
            // `7` to "7", and handing that back from `.keys()` gave a text that
            // printed as 7 but compared unequal to the i64 7.
            Value::Str(_) | Value::Symbol(_) | Value::Nil => true,
            Value::Unit { value, .. } => value.dict_key_round_trips(),
            Value::Unique(u) => u.inner().dict_key_round_trips(),
            Value::Shared(s) => s.inner().dict_key_round_trips(),
            Value::Weak(w) => w.upgrade_inner().unwrap_or(Value::Nil).dict_key_round_trips(),
            Value::Handle(h) => h.resolve_inner().unwrap_or(Value::Nil).dict_key_round_trips(),
            Value::Borrow(b) => b.inner().dict_key_round_trips(),
            Value::BorrowMut(b) => b.inner().dict_key_round_trips(),
            _ => false,
        }
    }

    /// Value stored in a `Dict`'s backing map for `key => value`. For
    /// self-describing (scalar) keys this is just `value` (unchanged
    /// behavior). For composite keys, the original `key` is bundled
    /// alongside `value` behind a reserved marker so it can be recovered
    /// later without a key argument on hand (dict iteration / `.keys()` /
    /// `.entries()`). The marker is a `Value::Symbol` with a
    /// double-underscore reserved name, mirroring this codebase's existing
    /// `__setitem__`/`__getitem__` convention for internal dunder names.
    pub fn wrap_dict_entry(key: &Value, value: Value) -> Value {
        if key.dict_key_round_trips() {
            value
        } else {
            Value::Tuple(vec![Value::Symbol(DICT_ENTRY_MARKER.to_string()), key.clone(), value])
        }
    }

    /// Inverse of `wrap_dict_entry` for call sites that already know the
    /// key they looked up with (`get`, `contains`, `set`, ...).
    ///
    /// Decided by the stored entry, not by `key`: the map is keyed by
    /// `to_key_string`, so `d["7"]` finds the entry `d[7] = v` stored wrapped.
    pub fn unwrap_dict_entry(_key: &Value, stored: Value) -> Value {
        match stored {
            Value::Tuple(ref items) if is_dict_entry_marker(items) => items[2].clone(),
            other => other,
        }
    }

    /// Recover the original key from a stored dict entry when iterating
    /// blind (no key argument on hand: `for k, v in dict`, `.keys()`,
    /// `.entries()`). Falls back to the map's own string key -- today's
    /// (pre-existing, unchanged) behavior for scalar-keyed dicts.
    pub fn dict_entry_key_for_iteration(stored: &Value, string_key: &str) -> Value {
        match stored {
            Value::Tuple(items) if is_dict_entry_marker(items) => items[1].clone(),
            _ => Value::text(string_key.to_string()),
        }
    }

    /// Store `value` under the same key as `stored`, keeping its key wrapper.
    pub fn rewrap_dict_entry(stored: &Value, value: Value) -> Value {
        match stored {
            Value::Tuple(items) if is_dict_entry_marker(items) => Value::wrap_dict_entry(&items[1], value),
            _ => value,
        }
    }

    /// The value slot inside a stored dict entry, for writing through it in place.
    pub fn dict_entry_value_mut(stored: &mut Value) -> &mut Value {
        if matches!(stored, Value::Tuple(items) if is_dict_entry_marker(items)) {
            let Value::Tuple(items) = stored else { unreachable!() };
            return &mut items[2];
        }
        stored
    }

    /// The value slot inside a stored dict entry, without copying it.
    pub fn dict_entry_value_ref(stored: &Value) -> &Value {
        match stored {
            Value::Tuple(items) if is_dict_entry_marker(items) => &items[2],
            other => other,
        }
    }

    /// Recover the original value from a stored dict entry when iterating
    /// blind.
    pub fn dict_entry_value_for_iteration(stored: &Value) -> Value {
        match stored {
            Value::Tuple(items) if is_dict_entry_marker(items) => items[2].clone(),
            other => other.clone(),
        }
    }

    pub fn truthy(&self) -> bool {
        match self {
            Value::Bool(b) => *b,
            Value::Int(i) => *i != 0,
            Value::UInt { value, .. } => *value != 0,
            Value::Float(f) => *f != 0.0,
            Value::Float32(f) => *f != 0.0,
            Value::Str(s) => !s.is_empty(),
            Value::StrBytes(b) => !b.is_empty(),
            Value::Symbol(_) => true,
            Value::Array(a) => !a.is_empty(),
            Value::ByteArray(a) => !a.is_empty(),
            Value::FrozenArray(a) => !a.is_empty(),
            Value::FrozenByteArray(a) => !a.is_empty(),
            Value::FixedSizeArray { data, .. } => !data.is_empty(),
            Value::Tuple(t) => !t.is_empty(),
            Value::LabeledTuple { values, .. } => !values.is_empty(),
            Value::Dict(d) => !d.is_empty(),
            Value::FrozenDict(d) => !d.is_empty(),
            Value::Nil => false,
            Value::Unit { value, .. } => value.truthy(),
            Value::Unique(u) => u.inner().truthy(),
            Value::Shared(s) => s.inner().truthy(),
            Value::Weak(w) => w.upgrade_inner().is_some_and(|v| v.truthy()),
            Value::Handle(h) => h.resolve_inner().is_some_and(|v| v.truthy()),
            Value::Borrow(b) => b.inner().truthy(),
            Value::BorrowMut(b) => b.inner().truthy(),
            Value::Union { inner, .. } => inner.truthy(),
            // A nullable `T?` has two runtime representations (see
            // `Value::is_nil_like`): a `nil` literal stays `Value::Nil`, while a
            // function declared `-> T?` returning nil yields `Option::None`, a
            // `Value::Enum`. `== nil` and `.?` both bridge that split; `if x:`
            // must too, or an absent optional that crossed a function return
            // tests TRUTHY. Only `Option::None` is falsy here — every other
            // enum value, `Option::Some(_)` included, stays truthy, so this is
            // a presence test exactly like `.?`.
            Value::Enum { .. } => !self.is_nil_like(),
            Value::Object { .. }
            | Value::ClassInstance(_)
            | Value::Lambda { .. }
            | Value::BlockClosure { .. }
            | Value::Function { .. }
            | Value::Constructor { .. }
            | Value::EnumType { .. }
            | Value::EnumVariantConstructor { .. }
            | Value::TraitType { .. }
            | Value::TraitObject { .. }
            | Value::Actor(_)
            | Value::Future(_)
            | Value::Generator(_)
            | Value::Channel(_)
            | Value::ThreadPool(_)
            | Value::Mock(_)
            | Value::Matcher(_)
            | Value::NativeFunction(_)
            | Value::Block { .. } => true,
        }
    }

    /// Build a text value from raw bytes: valid UTF-8 collapses to `Str`;
    /// invalid bytes are preserved as `StrBytes` so byte-indexed slicing is
    /// BYTE-TRANSPARENT — mid-codepoint fragments survive reassembly and
    /// re-validate on concatenation/join, matching the compiled lane
    /// (raw-byte text). U+FFFD substitution at slice time shredded every
    /// fragment-reassembly parser (redeploy readiness NO-GO blocker).
    pub fn text_from_bytes(bytes: Vec<u8>) -> Value {
        match String::from_utf8(bytes) {
            Ok(s) => Value::text(s),
            Err(e) => Value::StrBytes(std::sync::Arc::new(e.into_bytes())),
        }
    }

    /// Raw bytes of a text-like value (`Str` or `StrBytes`); None otherwise.
    pub fn text_bytes_view(&self) -> Option<&[u8]> {
        match self {
            Value::Str(s) => Some(s.as_bytes()),
            Value::StrBytes(b) => Some(b.as_slice()),
            _ => None,
        }
    }

    pub fn to_display_string(&self) -> String {
        match self {
            Value::Str(s) => s.as_ref().clone(),
            // Display boundary: lossy render is allowed for raw fragments.
            Value::StrBytes(b) => String::from_utf8_lossy(b).into_owned(),
            Value::Symbol(s) => format!(":{s}"),
            Value::Int(i) => i.to_string(),
            Value::UInt { value, .. } => value.to_string(),
            Value::Float(f) => format_f64_display(*f),
            Value::Float32(f) => format_f32_display(*f),
            Value::Bool(b) => b.to_string(),
            Value::Array(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.to_display_string()).collect();
                format!("[{}]", parts.join(", "))
            }
            Value::ByteArray(items) | Value::FrozenByteArray(items) => {
                let parts: Vec<String> = items.iter().map(u8::to_string).collect();
                format!("[{}]", parts.join(", "))
            }
            Value::FrozenArray(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.to_display_string()).collect();
                format!("[{}]", parts.join(", "))
            }
            Value::FixedSizeArray { size, data } => {
                let parts: Vec<String> = data.iter().map(|v| v.to_display_string()).collect();
                format!("[{}; {}]", parts.join(", "), size)
            }
            Value::Tuple(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.to_display_string()).collect();
                format!("({})", parts.join(", "))
            }
            Value::LabeledTuple { labels, values } => {
                let parts: Vec<String> = labels
                    .iter()
                    .zip(values.iter())
                    .map(|(label, value)| format!("{label}: {}", value.to_display_string()))
                    .collect();
                format!("({})", parts.join(", "))
            }
            // Sorted-by-key canonical order: printing a dict must be a stable
            // function of its contents, not of the per-process hash seed.
            Value::Dict(map) => {
                let parts: Vec<String> = dict_entries_ordered(map)
                    .into_iter()
                    .map(|(k, v)| {
                        // The key as it was written, not its canonical map text.
                        let key = Value::dict_entry_key_for_iteration(v, k).to_display_string();
                        format!("{key}: {}", Value::dict_entry_value_ref(v).to_display_string())
                    })
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            Value::FrozenDict(map) => {
                let parts: Vec<String> = dict_entries_ordered(map)
                    .into_iter()
                    .map(|(k, v)| {
                        // The key as it was written, not its canonical map text.
                        let key = Value::dict_entry_key_for_iteration(v, k).to_display_string();
                        format!("{key}: {}", Value::dict_entry_value_ref(v).to_display_string())
                    })
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            Value::Nil => "nil".into(),
            Value::Unit { value, suffix, .. } => {
                format!("{}_{}", value.to_display_string(), suffix)
            }
            Value::Unique(u) => format!("&{}", u.inner().to_display_string()),
            Value::Shared(s) => format!("*{}", s.inner().to_display_string()),
            Value::Weak(w) => {
                if let Some(v) = w.upgrade_inner() {
                    format!("-{}", v.to_display_string())
                } else {
                    "-<dangling>".into()
                }
            }
            Value::Handle(h) => {
                if let Some(v) = h.resolve_inner() {
                    format!("+{}", v.to_display_string())
                } else {
                    "+<released>".into()
                }
            }
            Value::Borrow(b) => format!("&{}", b.inner().to_display_string()),
            Value::BorrowMut(b) => format!("&mut {}", b.inner().to_display_string()),
            Value::NativeFunction(native) => format!("<native:{}>", native.name),
            Value::Object { class, fields } => {
                let Some(_level) = DisplayLevel::enter(0) else {
                    return DISPLAY_TOO_DEEP.to_string();
                };
                let parts: Vec<String> = fields_in_declared_order(class, fields.iter())
                    .into_iter()
                    .map(|(k, v)| format!("{}: {}", k, Value::dict_entry_value_ref(v).to_display_string()))
                    .collect();
                format!("{}({})", crate::interpreter::flatten_owner_source_name(class), parts.join(", "))
            }
            Value::ClassInstance(instance) => {
                let addr = Arc::as_ptr(instance) as usize;
                let class_name = crate::interpreter::flatten_owner_source_name(instance.class());
                if DisplayLevel::is_open(addr) {
                    return format!("{class_name}(...)");
                }
                let Some(_level) = DisplayLevel::enter(addr) else {
                    return DISPLAY_TOO_DEEP.to_string();
                };
                let fields = instance.fields_snapshot();
                let parts: Vec<String> = fields_in_declared_order(instance.class(), fields.iter())
                    .into_iter()
                    .map(|(k, v)| format!("{}: {}", k, Value::dict_entry_value_ref(v).to_display_string()))
                    .collect();
                format!("{class_name}({})", parts.join(", "))
            }
            Value::Enum {
                enum_name,
                variant,
                payload,
            } => {
                // As in native code, a user enum is a level of the record
                // around it; `Option` and `Result` are not.
                let _level = if DisplayLevel::in_record() && SpecialEnumType::from_name(enum_name).is_none() {
                    match DisplayLevel::enter(0) {
                        Some(level) => Some(level),
                        None => return DISPLAY_TOO_DEEP.to_string(),
                    }
                } else {
                    None
                };
                if let Some(val) = payload {
                    // Multiple constructor arguments share a tuple for storage.
                    // Only reuse its delimiters when the declaration confirms
                    // the tuple represents separate fields.
                    if let Value::Tuple(fields) = val.as_ref() {
                        if fields.len() > 1
                            && crate::interpreter::declared_variant_arity(enum_name, variant, None) == Some(fields.len())
                        {
                            return format!("{enum_name}::{variant}{}", val.to_display_string());
                        }
                    }
                    format!("{}::{}({})", enum_name, variant, val.to_display_string())
                } else {
                    format!("{}::{}", enum_name, variant)
                }
            }
            Value::Block { kind, payload, result } => {
                if let Some(res) = result {
                    res.to_display_string()
                } else {
                    crate::blocks::display_block(kind, payload)
                }
            }
            Value::Lambda { .. } => "<lambda>".into(),
            Value::BlockClosure { .. } => "<block_closure>".into(),
            Value::Function { name, .. } => format!("<fn:{}>", name),
            Value::Constructor { class_name } => format!("<constructor:{}>", class_name),
            Value::EnumType { enum_name } => format!("<enum:{}>", enum_name),
            Value::EnumVariantConstructor { .. } => "<enum_variant_constructor>".into(),
            Value::TraitType { .. } => "<trait_type>".into(),
            Value::TraitObject { .. } => "<trait_object>".into(),
            Value::Union { inner, .. } => inner.to_display_string(),
            Value::Actor(_) => "<actor>".into(),
            Value::Future(_) => "<future>".into(),
            Value::Generator(_) => "<generator>".into(),
            Value::Channel(_) => "<channel>".into(),
            Value::ThreadPool(_) => "<thread_pool>".into(),
            Value::Mock(_) => "<mock>".into(),
            Value::Matcher(_) => "<matcher>".into(),
        }
    }

    /// Convert to debug string with type information (for dbg() and debug_fmt())
    pub fn to_debug_string(&self) -> String {
        match self {
            Value::Str(s) => format!("{:?}", s),
            Value::Int(i) => format!("{}i64", i),
            Value::Float(f) => format!("{}f64", f),
            Value::Float32(f) => format!("{}f32", f),
            Value::Bool(b) => format!("{}", b),
            Value::Symbol(s) => format!(":{}", s),
            Value::Nil => "nil".into(),
            Value::Object { class, fields } => {
                let parts: Vec<String> = fields_in_declared_order(class, fields.iter())
                    .into_iter()
                    .map(|(k, v)| format!("{}: {}", k, Value::dict_entry_value_ref(v).to_debug_string()))
                    .collect();
                format!("{}({})", crate::interpreter::flatten_owner_source_name(class), parts.join(", "))
            }
            Value::Enum {
                enum_name,
                variant,
                payload,
            } => {
                if let Some(val) = payload {
                    format!("{}::{}({})", enum_name, variant, val.to_debug_string())
                } else {
                    format!("{}::{}", enum_name, variant)
                }
            }
            Value::Block { kind, payload, .. } => {
                format!("Block({}, {:?})", kind, payload)
            }
            Value::Array(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.to_debug_string()).collect();
                format!("[{}]", parts.join(", "))
            }
            Value::Dict(map) => {
                let parts: Vec<String> = dict_entries_ordered(map)
                    .into_iter()
                    .map(|(k, v)| format!("{}: {}", k, Value::dict_entry_value_ref(v).to_debug_string()))
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            _ => format!("{} = {}", self.type_name(), self.to_display_string()),
        }
    }

    /// Convert a unique pointer into its inner value (clone) for read-only operations.
    pub fn deref_pointer(self) -> Value {
        match self {
            Value::Unique(u) => u.into_inner(),
            Value::Shared(s) => s.into_inner(),
            Value::Weak(w) => w.upgrade_inner().unwrap_or(Value::Nil),
            Value::Handle(h) => h.resolve_inner().unwrap_or(Value::Nil),
            Value::Borrow(b) => b.inner().clone(),
            Value::BorrowMut(b) => b.inner().clone(),
            // Unit values pass through (they're not pointers)
            other => other,
        }
    }

    /// Get the runtime type name for this value (used for union type discrimination)
    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Int(_) => "i64",
            Value::UInt { width, .. } => match *width {
                8 => "u8",
                16 => "u16",
                32 => "u32",
                64 => "u64",
                _ => "uint",
            },
            Value::Float(_) => "f64",
            Value::Float32(_) => "f32",
            Value::Bool(_) => "bool",
            Value::Str(_) => "str",
            Value::StrBytes(_) => "str",
            Value::Symbol(_) => "symbol",
            Value::Array(_) => "array",
            Value::ByteArray(_) => "array",
            Value::FrozenArray(_) => "array",
            Value::FrozenByteArray(_) => "array",
            Value::FixedSizeArray { .. } => "array",
            Value::Tuple(_) | Value::LabeledTuple { .. } => "tuple",
            Value::Dict(_) => "dict",
            Value::FrozenDict(_) => "dict",
            Value::Lambda { .. } => "function",
            Value::BlockClosure { .. } => "function",
            Value::Function { .. } => "function",
            Value::NativeFunction(_) => "function",
            Value::Object { .. } | Value::ClassInstance(_) => "object",
            Value::Enum { .. } => "enum",
            Value::Union { inner, .. } => inner.type_name(),
            Value::Constructor { .. } => "constructor",
            Value::TraitObject { .. } => "trait_object",
            Value::Unit { .. } => "unit",
            Value::Actor(_) => "actor",
            Value::Future(_) => "future",
            Value::Generator(_) => "generator",
            Value::Channel(_) => "channel",
            Value::ThreadPool(_) => "thread_pool",
            Value::Unique(_) => "unique",
            Value::Shared(_) => "shared",
            Value::Weak(_) => "weak",
            Value::Handle(_) => "handle",
            Value::Borrow(_) => "borrow",
            Value::BorrowMut(_) => "borrow_mut",
            Value::Mock(_) => "mock",
            Value::Matcher(_) => "matcher",
            Value::EnumType { .. } => "enum_type",
            Value::EnumVariantConstructor { .. } => "enum_variant_constructor",
            Value::TraitType { .. } => "trait_type",
            Value::Block { .. } => "block",
            Value::Nil => "nil",
        }
    }

    /// Get the abstract value kind from hir-core.
    ///
    /// This provides a unified type abstraction shared with the runtime.
    pub fn value_kind(&self) -> simple_runtime::hir_core::ValueKind {
        use simple_runtime::hir_core::ValueKind;
        match self {
            Value::Int(_) => ValueKind::Int,
            Value::UInt { .. } => ValueKind::Int,
            Value::Float(_) => ValueKind::Float,
            Value::Float32(_) => ValueKind::Float,
            Value::Bool(_) => ValueKind::Bool,
            Value::Str(_) => ValueKind::String,
            Value::StrBytes(_) => ValueKind::String,
            Value::Symbol(_) => ValueKind::Symbol,
            Value::Array(_) => ValueKind::Array,
            Value::ByteArray(_) => ValueKind::Array,
            Value::FrozenArray(_) => ValueKind::Array,
            Value::FrozenByteArray(_) => ValueKind::Array,
            Value::FixedSizeArray { .. } => ValueKind::Array,
            Value::Tuple(_) | Value::LabeledTuple { .. } => ValueKind::Tuple,
            Value::Dict(_) => ValueKind::Dict,
            Value::FrozenDict(_) => ValueKind::Dict,
            Value::Lambda { .. } => ValueKind::Closure,
            Value::BlockClosure { .. } => ValueKind::BlockClosure,
            Value::Function { .. } => ValueKind::Closure,
            Value::NativeFunction(_) => ValueKind::NativeFunction,
            Value::Object { .. } | Value::ClassInstance(_) => ValueKind::Object,
            Value::Enum { .. } => ValueKind::Enum,
            Value::Union { inner, .. } => inner.value_kind(),
            Value::Constructor { .. } => ValueKind::Constructor,
            Value::TraitObject { .. } => ValueKind::TraitObject,
            Value::Unit { .. } => ValueKind::Unit,
            Value::Actor(_) => ValueKind::Actor,
            Value::Future(_) => ValueKind::Future,
            Value::Generator(_) => ValueKind::Generator,
            Value::Channel(_) => ValueKind::Channel,
            Value::ThreadPool(_) => ValueKind::ThreadPool,
            Value::Unique(_) => ValueKind::Unique,
            Value::Shared(_) => ValueKind::Shared,
            Value::Weak(_) => ValueKind::Weak,
            Value::Handle(_) => ValueKind::Handle,
            Value::Borrow(_) => ValueKind::Borrow,
            Value::BorrowMut(_) => ValueKind::BorrowMut,
            Value::Mock(_) => ValueKind::Mock,
            Value::Matcher(_) => ValueKind::Matcher,
            Value::EnumType { .. } => ValueKind::EnumType,
            Value::EnumVariantConstructor { .. } => ValueKind::EnumVariantConstructor,
            Value::TraitType { .. } => ValueKind::TraitType,
            Value::Block { .. } => ValueKind::Block,
            Value::Nil => ValueKind::Nil,
            Value::FrozenArray(_) => ValueKind::Array,
            Value::FrozenDict(_) => ValueKind::Dict,
        }
    }

    /// Check if this value matches a given type name (for union type discrimination)
    pub fn matches_type(&self, type_name: &str) -> bool {
        match type_name {
            // Integer types
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "int" | "Int" => {
                matches!(self, Value::Int(_))
            }
            // Float types
            "f64" => matches!(self, Value::Float(_)),
            "f32" => matches!(self, Value::Float32(_)),
            "float" | "Float" => matches!(self, Value::Float(_) | Value::Float32(_)),
            // Boolean
            "bool" | "Bool" => matches!(self, Value::Bool(_)),
            // String types
            "str" | "String" | "Str" => matches!(self, Value::Str(_)),
            // Nil/None
            "nil" | "Nil" | "None" => matches!(self, Value::Nil),
            // Array
            "array" | "Array" => matches!(
                self,
                Value::Array(_) | Value::FrozenArray(_) | Value::ByteArray(_) | Value::FrozenByteArray(_)
            ),
            // Tuple
            "tuple" | "Tuple" => matches!(self, Value::Tuple(_) | Value::LabeledTuple { .. }),
            // Dict
            "dict" | "Dict" => matches!(self, Value::Dict(_)),
            // Unit types - match by suffix
            "unit" | "Unit" => matches!(self, Value::Unit { .. }),
            // Check for object class name, enum name, or unit suffix
            _ => {
                // Reference classes are `Value::ClassInstance`, not `Value::Object`;
                // matching only `Object` made every class-typed overload candidate
                // fail scoring, so a bare call fell through to the last-registered
                // same-named function of another module
                // (seed_interp_cross_module_free_fn_collision_2026_11_06).
                if let Some(class) = self.aggregate_class() {
                    crate::interpreter::class_identity_matches(class, type_name)
                } else if let Value::Enum { enum_name, .. } = self {
                    enum_name == type_name
                } else if matches!(self, Value::NativeFunction(_)) {
                    type_name == "function" || type_name == "Function"
                } else if let Value::Unit { suffix, .. } = self {
                    suffix == type_name
                } else {
                    false
                }
            }
        }
    }

    // ========================================================================
    // Option/Result enum constructors (reduce duplication across interpreter)
    // ========================================================================

    /// Create Option::Some(value)
    pub fn some(val: Value) -> Value {
        Value::Enum {
            enum_name: SpecialEnumType::Option.as_str().into(),
            variant: OptionVariant::Some.as_str().into(),
            payload: Some(Box::new(val)),
        }
    }

    /// Create Option::None
    pub fn none() -> Value {
        Value::Enum {
            enum_name: SpecialEnumType::Option.as_str().into(),
            variant: OptionVariant::None.as_str().into(),
            payload: None,
        }
    }

    /// Create Result::Ok(value)
    pub fn ok(val: Value) -> Value {
        Value::Enum {
            enum_name: SpecialEnumType::Result.as_str().into(),
            variant: ResultVariant::Ok.as_str().into(),
            payload: Some(Box::new(val)),
        }
    }

    /// Create Result::Err(value)
    pub fn err(val: Value) -> Value {
        Value::Enum {
            enum_name: SpecialEnumType::Result.as_str().into(),
            variant: ResultVariant::Err.as_str().into(),
            payload: Some(Box::new(val)),
        }
    }
}

#[cfg(test)]
mod dict_composite_key_tests {
    use super::*;
    use std::collections::HashMap;
    use std::sync::Arc;

    /// Build a fresh `Value::Object` for the same logical struct value on
    /// every call. Each call constructs a brand-new `HashMap`, which (per
    /// Rust std) seeds its own randomized hasher, so repeated calls can (and
    /// empirically do) iterate `fields` in different orders across the test
    /// run -- exactly the nondeterminism that made the pre-fix `to_key_string`
    /// (which fell through to derived `Debug`) produce different strings for
    /// structurally-equal values. Field insertion order here is also varied
    /// call-to-call to make the repro as hostile as possible.
    fn make_point(a: i64, b: i64, c: i64, insertion_order: usize) -> Value {
        let mut fields = HashMap::new();
        let inserts: [(&str, Value); 3] = [("a", Value::Int(a)), ("b", Value::Int(b)), ("c", Value::Int(c))];
        // Rotate insertion order by `insertion_order` so the same 3 (name,
        // value) pairs go into the HashMap in a different sequence each time.
        for i in 0..3 {
            let (name, value) = &inserts[(i + insertion_order) % 3];
            fields.insert(name.to_string(), value.clone());
        }
        Value::Object {
            class: "Point3".to_string(),
            fields: Arc::new(fields),
        }
    }

    // --- Bug 1 reproducer: deterministic composite dict keys ---
    //
    // Pre-fix, `to_key_string()` for `Value::Object` fell through to the
    // catch-all `format!("{other:?}")` (derived `Debug`), which iterates
    // `fields` (an `Arc<HashMap<String, Value>>`) in whatever order that
    // specific HashMap instance happens to hash to. Reverting the fix makes
    // this test flaky-fail (not deterministically fail every run) because
    // HashMap's random seed varies per process/instance -- this is the same
    // nondeterminism documented in
    // doc/08_tracking/bug/dict_struct_key_iteration_single_entry_2026-06-13.md.
    // Constructing the SAME struct value 20+ times, with rotated field
    // insertion order each time, and asserting every resulting key string is
    // byte-identical is the reliable way to catch it.
    #[test]
    fn object_to_key_string_is_deterministic_across_many_constructions() {
        let first = make_point(7, 8, 9, 0).to_key_string();
        for order in 0..25 {
            let key_string = make_point(7, 8, 9, order).to_key_string();
            assert_eq!(
                key_string, first,
                "Value::Object::to_key_string() must be deterministic regardless of \
                 HashMap field-insertion order (construction #{order})"
            );
        }
        // Sorted-field-name canonicalization also means the string is
        // legible/stable, not just consistent -- pin the exact shape.
        assert_eq!(first, "Point3{a=7,b=8,c=9}");
    }

    #[test]
    fn enum_to_key_string_is_deterministic_and_distinguishes_variants() {
        let circle_a = Value::Enum {
            enum_name: "Shape".to_string(),
            variant: "Circle".to_string(),
            payload: Some(Box::new(make_point(1, 2, 3, 0))),
        };
        let circle_b = Value::Enum {
            enum_name: "Shape".to_string(),
            variant: "Circle".to_string(),
            payload: Some(Box::new(make_point(1, 2, 3, 1))),
        };
        assert_eq!(
            circle_a.to_key_string(),
            circle_b.to_key_string(),
            "two Shape::Circle(Point) values with equal fields must produce the same dict key \
             regardless of the nested struct's field insertion order"
        );

        let square = Value::Enum {
            enum_name: "Shape".to_string(),
            variant: "Square".to_string(),
            payload: Some(Box::new(make_point(1, 2, 3, 0))),
        };
        assert_ne!(
            circle_a.to_key_string(),
            square.to_key_string(),
            "different enum variants with the same payload must still produce different dict keys"
        );
    }

    #[test]
    fn tuple_to_key_string_is_deterministic_across_nested_composite_elements() {
        let first = Value::Tuple(vec![make_point(1, 2, 3, 0), Value::Int(4)]).to_key_string();
        for order in 0..25 {
            let key_string = Value::Tuple(vec![make_point(1, 2, 3, order), Value::Int(4)]).to_key_string();
            assert_eq!(
                key_string, first,
                "Value::Tuple::to_key_string() must be deterministic even when it contains a \
                 nested composite (Object) element (rotation #{order})"
            );
        }
    }

    // --- Bug 1 reproducer: __dict_entry__ marker round-trip ---
    //
    // The interpreter's `Dict` backing map only ever stores a `String` key
    // (`to_key_string()`); the original key `Value` is otherwise discarded.
    // `wrap_dict_entry`/`unwrap_dict_entry`/`dict_entry_key_for_iteration`/
    // `dict_entry_value_for_iteration` are the mechanism that lets a
    // composite (struct/enum/tuple/array) key survive insert -> get and
    // insert -> iterate (`.keys()`, `.entries()`, `for k,v in dict`). Before
    // this fix these helpers did not exist at all, so any test asserting
    // their round-trip behavior fails to compile/link on a revert -- the
    // strongest possible regression signal for an API addition.
    #[test]
    fn wrap_dict_entry_round_trips_composite_key_through_get_and_iteration() {
        let key = make_point(1, 2, 3, 0);
        let value = Value::text("payload");

        let stored = Value::wrap_dict_entry(&key, value.clone());

        // Key-in-hand recovery (get/set/contains call sites).
        assert_eq!(
            Value::unwrap_dict_entry(&key, stored.clone()),
            value,
            "unwrap_dict_entry must recover the original value for a composite key"
        );

        // Blind recovery (iteration: for k,v in dict / .keys() / .entries()),
        // where only the map's raw string key is on hand.
        let string_key = key.to_key_string();
        let recovered_key = Value::dict_entry_key_for_iteration(&stored, &string_key);
        assert!(
            matches!(recovered_key, Value::Object { .. }),
            "iterating a struct-keyed dict must yield the ORIGINAL struct value, not a \
             Value::text(string_key) stand-in -- got {recovered_key:?}"
        );
        assert_eq!(
            recovered_key.to_key_string(),
            key.to_key_string(),
            "recovered iteration key must be structurally equal to the original key"
        );

        let recovered_value = Value::dict_entry_value_for_iteration(&stored);
        assert_eq!(
            recovered_value, value,
            "dict_entry_value_for_iteration must recover the original stored value"
        );
    }

    #[test]
    fn typed_scalar_keys_round_trip_through_iteration() {
        for key in [
            Value::Int(42),
            Value::UInt { value: 42, width: 8 },
            Value::Bool(true),
            Value::Float(1.5),
        ] {
            let stored = Value::wrap_dict_entry(&key, Value::text("v"));
            assert_eq!(Value::dict_entry_key_for_iteration(&stored, &key.to_key_string()), key);
            assert_eq!(Value::dict_entry_value_for_iteration(&stored), Value::text("v"));
            assert_eq!(Value::unwrap_dict_entry(&key, stored.clone()), Value::text("v"));
            // The map is keyed by text, so a text probe reaches the same entry.
            assert_eq!(
                Value::unwrap_dict_entry(&Value::text(key.to_key_string()), stored),
                Value::text("v")
            );
        }
    }

    #[test]
    fn wrap_dict_entry_is_a_noop_for_self_describing_keys() {
        // Text-like keys read back unchanged from the map's own string key, so
        // they are stored bit-for-bit -- no marker tuple.
        for key in [
            Value::text("k"),
            Value::Symbol("k".to_string()),
            Value::Nil,
        ] {
            let value = Value::text("v");
            let stored = Value::wrap_dict_entry(&key, value.clone());
            assert_eq!(
                stored, value,
                "scalar key {key:?} must not be wrapped in a __dict_entry__ marker tuple"
            );
        }
    }
}

#[cfg(test)]
mod dict_insertion_order_tests {
    use super::*;
    use std::sync::Arc;

    fn keys_of(map: &DictMap) -> Vec<String> {
        dict_entries_ordered(map).into_iter().map(|(k, _)| k.clone()).collect()
    }

    #[test]
    fn entries_iterate_in_insertion_order_not_sorted_order() {
        let mut map = DictMap::new();
        for (k, v) in [("b", 1), ("a", 2), ("10", 3), ("9", 4)] {
            map.insert(k.to_string(), Value::Int(v));
        }
        assert_eq!(keys_of(&map), vec!["b", "a", "10", "9"]);
        assert_eq!(Value::Dict(Arc::new(map)).to_display_string(), "{b: 1, a: 2, 10: 3, 9: 4}");
    }

    #[test]
    fn replace_keeps_position_and_shift_remove_then_readd_appends() {
        let mut map = DictMap::new();
        for (k, v) in [("b", 1), ("a", 2), ("c", 3)] {
            map.insert(k.to_string(), Value::Int(v));
        }
        map.insert("a".to_string(), Value::Int(20));
        assert_eq!(keys_of(&map), vec!["b", "a", "c"]);
        map.shift_remove("b");
        map.insert("b".to_string(), Value::Int(5));
        assert_eq!(keys_of(&map), vec!["a", "c", "b"]);
    }
}

#[cfg(test)]
mod dict_key_string_tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn dict_key_string_ignores_insertion_order() {
        let mut ab = DictMap::new();
        ab.insert("a".to_string(), Value::Int(1));
        ab.insert("b".to_string(), Value::Int(2));
        let mut ba = DictMap::new();
        ba.insert("b".to_string(), Value::Int(2));
        ba.insert("a".to_string(), Value::Int(1));
        assert_eq!(Value::Dict(Arc::new(ab)).to_key_string(), Value::Dict(Arc::new(ba)).to_key_string());
    }
}

/// Attribution for a failed scalar conversion (`cannot convert <ty> to int|float`).
/// The bare error names neither the value nor the interpreted frame, so a
/// native-build failure after a clean HIR could not be located
/// (doc/08_tracking/bug/native_build_enum_to_int_mismatch_after_hir_2026-09-01.md).
/// Error path only; gated so default output is unchanged. The interpreted call
/// stack is populated under the same gate (`DEBUG_CALL_STACK`).
fn report_conversion_failure(target: &str, value: &Value) {
    if !crate::interpreter::field_access_debug_enabled() {
        return;
    }
    let stack = crate::interpreter::debug_call_stack_snapshot();
    let start = stack.len().saturating_sub(12);
    eprintln!(
        "[conversion-error] target={} value_type={} value={} stack={}",
        target,
        value.type_name(),
        value.to_debug_string().chars().take(500).collect::<String>(),
        stack[start..].join(" -> ")
    );
}

#[cfg(test)]
mod as_int_enum_attribution_tests {
    use super::*;

    /// Bug native_build_enum_to_int_mismatch_after_hir_2026-09-01: the error
    /// must name the enum and variant, not just "enum".
    #[test]
    fn as_int_on_enum_names_enum_and_variant() {
        let v = Value::Enum { enum_name: "Color".to_string(), variant: "Red".to_string(), payload: None };
        let msg = format!("{:?}", v.as_int().unwrap_err());
        assert!(msg.contains("cannot convert enum Color::Red to int"), "{}", msg);
    }

    #[test]
    fn as_int_on_non_enum_keeps_type_name() {
        let msg = format!("{:?}", Value::Bool(true).as_int().map(|_| ()).err().map(|e| format!("{:?}", e)).unwrap_or_default());
        assert!(!msg.contains("enum "), "{}", msg);
    }
}
