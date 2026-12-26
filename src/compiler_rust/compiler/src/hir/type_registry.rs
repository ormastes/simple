// Type ID allocator and registry for HIR types module
// (imports are inherited from parent types.rs)

/// Type ID allocator for formal verification.
///
/// Separates ID allocation from type storage, making allocation semantics explicit:
/// - `alloc()` always returns a fresh ID (monotonically increasing)
/// - No ID reuse is possible
///
/// Lean equivalent:
/// ```lean
/// structure TypeIdAllocator := (next : Nat)
///
/// def alloc (a : TypeIdAllocator) : TypeId × TypeIdAllocator :=
///   (TypeId.mk a.next, { next := a.next + 1 })
/// ```
#[derive(Debug, Clone)]
pub struct TypeIdAllocator {
    next: u32,
}

impl TypeIdAllocator {
    /// Create a new allocator starting after built-in types.
    pub fn new() -> Self {
        Self { next: 16 } // Built-in types 0-15 (including Any and Char)
    }

    /// Create an allocator with a custom starting ID.
    pub fn with_start(start: u32) -> Self {
        Self { next: start }
    }

    /// Allocate a fresh TypeId.
    /// Invariant: returned ID is always unique and greater than any previous allocation.
    pub fn alloc(&mut self) -> TypeId {
        let id = TypeId(self.next);
        self.next += 1;
        id
    }

    /// Get the next ID that would be allocated (for debugging/verification).
    pub fn peek_next(&self) -> u32 {
        self.next
    }
}

impl Default for TypeIdAllocator {
    fn default() -> Self {
        Self::new()
    }
}

/// #6953 fallback for a lowering site that could NOT resolve the owning enum
/// of `variant` (erased receiver, lost metadata, merged same-named enums).
///
/// The answer comes from the process-global name-keyed registry, so it is
/// registration-order dependent and may disagree with the owner's declared
/// index that every resolved site uses. That includes `Ok`/`Err`/`Some`/`None`:
/// user enums declare those names at other indexes (`TraceLevel.None` = 0),
/// so the builtin 0/1 is an owner answer (`builtin_owner_discriminant`), never
/// a name-only one. Every variant reaching here is reported once per name
/// (`warning[enum-discriminant-owner-unresolved]`). With
/// `SIMPLE_ENUM_OWNER_STRICT=1` the report is fatal.
pub fn name_only_variant_discriminant(site: &'static str, variant: &str) -> i64 {
    static REPORTED: std::sync::OnceLock<dashmap::DashSet<String>> = std::sync::OnceLock::new();
    let reported = REPORTED.get_or_init(dashmap::DashSet::new);
    if !reported.contains(variant) && reported.insert(variant.to_string()) {
        eprintln!(
            "warning[enum-discriminant-owner-unresolved]: variant `{variant}` lowered by name only at {site}; \
             its discriminant is not tied to its owning enum (see #6953)"
        );
        if std::env::var_os("SIMPLE_ENUM_OWNER_STRICT").is_some_and(|v| v == "1") {
            panic!("SIMPLE_ENUM_OWNER_STRICT=1: unresolved enum owner for variant `{variant}` at {site}");
        }
    }
    simple_runtime::value::hash_variant_discriminant(variant) as i64
}

/// The fixed ABI discriminant of a builtin `Option`/`Result` variant, when the
/// owner IS that builtin (`enum_name` is `Option`/`Result`, or its last path
/// segment is). A user enum's `None`/`Ok` is not answered here.
pub fn builtin_owner_discriminant(enum_name: &str, variant: &str) -> Option<i64> {
    let tail = enum_name.rsplit(['.', ':']).next().unwrap_or(enum_name);
    match (tail, variant) {
        ("Result", "Ok") | ("Option", "Some") => Some(0),
        ("Result", "Err") | ("Option", "None") => Some(1),
        _ => None,
    }
}

/// Type registry that maps TypeId to HirType
#[derive(Debug, Default, Clone)]
pub struct TypeRegistry {
    types: std::collections::BTreeMap<TypeId, HirType>,
    allocator: TypeIdAllocator,
    name_to_id: HashMap<String, TypeId>,
    /// TypeIds created from source-level `T?` annotations. Optional values
    /// share the pointer representation with genuine references, so this
    /// provenance cannot be recovered from `HirType::Pointer` alone.
    optional_type_ids: std::collections::HashSet<TypeId>,
    /// Owner-scope overlay for same-named flattened structs/classes: bare
    /// name -> owner-exact registered name, as seen from the function being
    /// lowered. Empty outside HIR lowering of a flattened unit with a
    /// collision. See `hir/lower/module_lowering/flatten_struct_owner.rs`.
    scope_aliases: HashMap<String, String>,
    /// Enum TypeIds whose variant list is NOT one owner's declaration: a bare
    /// name declared by several modules, seeded from the merged global enum
    /// table (`Lowerer::register_global_enums`). Their variant ORDER is the
    /// union's, so it must never yield a discriminant (#6953).
    merged_enum_ids: std::collections::HashSet<TypeId>,
    /// Const generic integer arguments bound on instantiated generic struct TypeIds
    /// (e.g., `FixedVec<i64, 4>` -> `{"N": 4}`).
    const_generic_bindings: HashMap<TypeId, HashMap<String, i64>>,
    /// Declared integer values for enum variants (`A = 5, B, C = 9` -> `5, 6, 9`).
    enum_variant_int_values: HashMap<TypeId, HashMap<String, i64>>,
    /// Explicit enum variant discriminants (`enum E: A = 5, B, C = 9`), keyed by
    /// enum name -> (variant name -> declared integer value).
    enum_explicit_discriminants: HashMap<String, HashMap<String, i64>>,
}

impl TypeRegistry {
    pub fn new() -> Self {
        let mut registry = Self {
            types: std::collections::BTreeMap::new(),
            allocator: TypeIdAllocator::new(),
            name_to_id: HashMap::new(),
            optional_type_ids: std::collections::HashSet::new(),
            scope_aliases: HashMap::new(),
            merged_enum_ids: std::collections::HashSet::new(),
            const_generic_bindings: HashMap::new(),
            enum_variant_int_values: HashMap::new(),
            enum_explicit_discriminants: HashMap::new(),
        };

        // Register built-in types
        registry.types.insert(TypeId::VOID, HirType::Void);
        registry.types.insert(TypeId::BOOL, HirType::Bool);
        registry.types.insert(TypeId::I8, HirType::signed_int(8));
        registry.types.insert(TypeId::I16, HirType::signed_int(16));
        registry.types.insert(TypeId::I32, HirType::signed_int(32));
        registry.types.insert(TypeId::I64, HirType::signed_int(64));
        registry.types.insert(TypeId::U8, HirType::unsigned_int(8));
        registry.types.insert(TypeId::U16, HirType::unsigned_int(16));
        registry.types.insert(TypeId::U32, HirType::unsigned_int(32));
        registry.types.insert(TypeId::U64, HirType::unsigned_int(64));
        registry.types.insert(TypeId::F32, HirType::Float { bits: 32 });
        registry.types.insert(TypeId::F64, HirType::Float { bits: 64 });
        registry.types.insert(TypeId::STRING, HirType::String);
        registry.types.insert(TypeId::NIL, HirType::Nil);
        registry.types.insert(TypeId::ANY, HirType::Any);
        registry.types.insert(TypeId::CHAR, HirType::Char);

        // Register type names (lowercase with bit-width)
        registry.name_to_id.insert("void".to_string(), TypeId::VOID);
        registry.name_to_id.insert("bool".to_string(), TypeId::BOOL);
        registry.name_to_id.insert("i8".to_string(), TypeId::I8);
        registry.name_to_id.insert("i16".to_string(), TypeId::I16);
        registry.name_to_id.insert("i32".to_string(), TypeId::I32);
        registry.name_to_id.insert("i64".to_string(), TypeId::I64);
        registry.name_to_id.insert("u8".to_string(), TypeId::U8);
        registry.name_to_id.insert("u16".to_string(), TypeId::U16);
        registry.name_to_id.insert("u32".to_string(), TypeId::U32);
        registry.name_to_id.insert("u64".to_string(), TypeId::U64);
        registry.name_to_id.insert("f16".to_string(), TypeId::F32); // f16 maps to f32 for now
        registry.name_to_id.insert("f32".to_string(), TypeId::F32);
        registry.name_to_id.insert("f64".to_string(), TypeId::F64);
        registry.name_to_id.insert("float".to_string(), TypeId::F64);
        registry.name_to_id.insert("Float".to_string(), TypeId::F64);
        registry.name_to_id.insert("str".to_string(), TypeId::STRING);
        registry.name_to_id.insert("Str".to_string(), TypeId::STRING);
        // Simple uses "text" as the canonical string type name
        registry.name_to_id.insert("text".to_string(), TypeId::STRING);
        // Also support legacy capitalized primitive names for compatibility.
        registry.name_to_id.insert("int".to_string(), TypeId::I64);
        registry.name_to_id.insert("Int".to_string(), TypeId::I64);
        registry.name_to_id.insert("Bool".to_string(), TypeId::BOOL);
        registry.name_to_id.insert("String".to_string(), TypeId::STRING);
        registry.name_to_id.insert("nil".to_string(), TypeId::NIL);
        registry.name_to_id.insert("Nil".to_string(), TypeId::NIL);
        registry.name_to_id.insert("Void".to_string(), TypeId::VOID);
        // Dynamic Any type for DI containers, generic parameters, etc.
        registry.name_to_id.insert("any".to_string(), TypeId::ANY);
        registry.name_to_id.insert("Any".to_string(), TypeId::ANY);
        // char type: Unicode code point (32-bit)
        registry.name_to_id.insert("char".to_string(), TypeId::CHAR);

        registry
    }

    /// Returns `true` if `name` is a built-in language type name derived from
    /// `TypeRegistry::new()` plus the built-in semantic type names resolved
    /// directly by HIR lowering (`unit`, `usize`, `isize`, `u128`, `i128`,
    /// `Option`, `Result`, `Dict`, `Self`).
    pub fn is_builtin_type_name(name: &str) -> bool {
        use std::collections::HashSet;
        use std::sync::OnceLock;
        static BUILTINS: OnceLock<HashSet<String>> = OnceLock::new();
        let builtins = BUILTINS.get_or_init(|| {
            let mut names: HashSet<String> = Self::new().name_to_id.into_keys().collect();
            for extra in ["unit", "usize", "isize", "u128", "i128", "Option", "Result", "Dict", "Self"] {
                names.insert(extra.to_string());
            }
            names
        });
        builtins.contains(name)
    }

    /// Feed enum declarations to the runtime's positional discriminant
    /// registry so variant-name-only sites use the declaration index.
    fn note_enum_positions(ty: &HirType) {
        if let HirType::Enum {
            name,
            variants,
            generic_params,
            is_generic_template,
            type_bindings,
        } = ty
        {
            simple_runtime::value::register_enum_variants(variants.iter().map(|(name, _)| name.as_str()));
            // Display names for string interpolation of runtime enum values.
            let enum_id = crate::codegen::shared::enum_runtime_type_id(name);
            let concrete = generic_params.is_empty() && !*is_generic_template && type_bindings.is_empty();
            for (index, (variant, fields)) in variants.iter().enumerate() {
                let arity = fields.as_ref().map_or(0, |f| f.len() as u32);
                simple_runtime::value::register_enum_display_name(enum_id, index as u32, name, variant, arity);
                if concrete && fields.as_ref().is_some_and(|f| f.len() == 1 && f[0] == TypeId::F64) {
                    simple_runtime::value::rt_enum_register_raw_f64_payload(enum_id, index as u32);
                }
            }
        }
    }

    pub fn register(&mut self, ty: HirType) -> TypeId {
        Self::note_enum_positions(&ty);
        let id = self.allocator.alloc();
        self.types.insert(id, ty);
        id
    }

    /// Register the shared-pointer representation used for a source-level
    /// optional and retain its provenance for guarded payload narrowing.
    pub fn register_optional(&mut self, inner: TypeId) -> TypeId {
        let id = self.register(HirType::Pointer {
            kind: PointerKind::Shared,
            capability: simple_parser::ast::ReferenceCapability::Shared,
            inner,
        });
        self.optional_type_ids.insert(id);
        id
    }

    /// Return the payload type only for a still-valid source Optional ID.
    /// Aliases keep the same ID; genuine pointers and replaced named types do
    /// not acquire Optional semantics from their representation.
    pub fn optional_inner(&self, id: TypeId) -> Option<TypeId> {
        if !self.optional_type_ids.contains(&id) {
            return None;
        }
        match self.types.get(&id) {
            Some(HirType::Pointer {
                kind: PointerKind::Shared,
                capability: simple_parser::ast::ReferenceCapability::Shared,
                inner,
            }) => Some(*inner),
            _ => None,
        }
    }

    /// Are `a` and `b` the same declared struct or enum?
    ///
    /// Lowering can register one declaration under several ids: in a large
    /// import closure the type reached through a field annotation and the type
    /// returned by a constructor carry different ids. Two ids count as the
    /// same declaration when the name and the ordered member names agree.
    /// Member types and generic bindings are not compared, so two same-named
    /// types with the same member names are taken for one declaration.
    pub fn same_declared_type(&self, a: TypeId, b: TypeId) -> bool {
        match (self.types.get(&a), self.types.get(&b)) {
            (Some(HirType::Struct { name: x, fields: xs, .. }), Some(HirType::Struct { name: y, fields: ys, .. })) => {
                a == b || (x == y && xs.iter().map(|(n, _)| n).eq(ys.iter().map(|(n, _)| n)))
            }
            (Some(HirType::Enum { name: x, variants: xs, .. }), Some(HirType::Enum { name: y, variants: ys, .. })) => {
                a == b || (x == y && xs.iter().map(|(n, _)| n).eq(ys.iter().map(|(n, _)| n)))
            }
            _ => false,
        }
    }

    /// Get the allocator for inspection (useful for verification).
    pub fn allocator(&self) -> &TypeIdAllocator {
        &self.allocator
    }

    pub fn register_named(&mut self, name: String, ty: HirType) -> TypeId {
        let id = self.register(ty);
        // Text-primitive spellings are canonical language type names.  A nominal
        // declaration with the same spelling still gets its own TypeId (and
        // remains available to the declaration/impl registries), but must not
        // replace the primitive mapping or mutate the primitive HirType.
        //
        // In particular, `struct text` used as an extension declaration must
        // not turn later `text` annotations into that struct and thereby drop
        // text methods into dynamic/ANY dispatch.
        if !Self::is_canonical_builtin_name(&name) {
            self.name_to_id.insert(name, id);
        }
        id
    }

    /// Update an existing named type in place, keeping its TypeId.
    /// If the type doesn't exist yet, creates a new one.
    /// This is useful for forward declarations (e.g., enum placeholders).
    pub fn update_named(&mut self, name: String, ty: HirType) -> TypeId {
        if let Some(&existing_id) = self.name_to_id.get(&name) {
            if Self::is_canonical_builtin_name(&name) {
                return self.register(ty);
            }
            // The name is an alias onto a builtin (e.g. imported `unit Length: i64`
            // then a local `struct Length`). Updating in place would rewrite the
            // builtin itself (TypeId::I64 -> Struct Length{..: i64}), and every
            // later i64 became a self-referential struct: MIR to_string recursed
            // until stack overflow building src/app/cli (2026-11-18). Rebind the
            // name to a fresh id instead.
            if existing_id.0 <= TypeId::CHAR.0 || existing_id == TypeId::UNKNOWN {
                let id = self.register(ty);
                self.name_to_id.insert(name, id);
                return id;
            }
            // The name is an import alias onto a DIFFERENT nominal type
            // (`use m.{Shared as Core}`, then a dependency's own `class Core`).
            // Updating in place would turn Shared into Core for every user of
            // Shared, so the declaration gets its own id instead.
            let declared = Self::nominal_name(&ty);
            let is_foreign_alias = declared == Some(name.as_str())
                && self
                    .types
                    .get(&existing_id)
                    .and_then(Self::nominal_name)
                    .is_some_and(|existing| existing != name);
            if is_foreign_alias {
                return self.register_named(name, ty);
            }
            // Update in place - keep the same TypeId
            self.optional_type_ids.remove(&existing_id);
            self.merged_enum_ids.remove(&existing_id);
            Self::note_enum_positions(&ty);
            self.types.insert(existing_id, ty);
            existing_id
        } else {
            // No existing type, register as new
            self.register_named(name, ty)
        }
    }

    /// Mark `id` as an enum whose variant list is a merge of several
    /// same-named declarations (see `merged_enum_ids`).
    pub fn mark_merged_enum(&mut self, id: TypeId) {
        self.merged_enum_ids.insert(id);
    }

    /// Record explicit integer discriminants for `enum_name` (`variant = value`).
    /// Bug: doc/08_tracking/bug/db/seed_enum_as_int_wrong_in_both_lanes_2026-12-25.sdn
    pub fn record_enum_discriminants(&mut self, enum_name: String, values: Vec<(String, i64)>) {
        let map = self.enum_explicit_discriminants.entry(enum_name).or_default();
        for (variant, val) in values {
            map.insert(variant, val);
        }
    }

    fn explicit_discriminant(&self, enum_name: &str, variant: &str) -> Option<i64> {
        self.enum_explicit_discriminants.get(enum_name)?.get(variant).copied()
    }

    /// True if `ty` is a non-Option enum with any negative explicit discriminant.
    pub fn enum_has_negative_discriminant(&self, ty: TypeId) -> bool {
        let Some(HirType::Enum { name, .. }) = self.types.get(&ty) else {
            return false;
        };
        if name == "Option" {
            return false;
        }
        self.enum_explicit_discriminants
            .get(name)
            .is_some_and(|map| map.values().any(|&v| v < 0))
    }

    /// #6953: discriminant of `variant` in its OWNING enum -- the enum `ty`
    /// is (through shared/optional pointers), else the enum registered as
    /// `enum_name` (or its last path segment). `None` when neither resolves to
    /// one declaration that declares `variant`; the caller then has no owner
    /// and must not guess positionally.
    pub fn owned_variant_discriminant(&self, ty: TypeId, enum_name: Option<&str>, variant: &str) -> Option<i64> {
        if let Some(index) = self.declared_index_through(ty, variant, 0) {
            return Some(index);
        }
        let name = enum_name.filter(|name| !name.is_empty() && *name != "_")?;
        let tail = name
            .rsplit_once("::")
            .map(|(_, tail)| tail)
            .unwrap_or(name)
            .rsplit('.')
            .next()
            .unwrap_or(name);
        [name, tail]
            .into_iter()
            .filter_map(|candidate| self.lookup(candidate))
            .find_map(|id| self.declared_index_through(id, variant, 0))
            .or_else(|| builtin_owner_discriminant(name, variant))
    }

    /// Like `owned_variant_discriminant`, then -- for an erased subject and a
    /// bare `case Variant:` -- the index every enum visible to THIS module
    /// that declares `variant` agrees on. Visibility is a function of the
    /// module's own imports, not of process registration order; enums that
    /// disagree make the answer `None` (ambiguous, never a positional guess).
    pub fn owned_or_unique_variant_discriminant(&self, ty: TypeId, enum_name: Option<&str>, variant: &str) -> Option<i64> {
        if let Some(index) = self.owned_variant_discriminant(ty, enum_name, variant) {
            return Some(index);
        }
        // An erased subject (ANY/NIL, no owner) carrying a builtin variant
        // name is the builtin Option/Result: a user enum that also declares
        // `Err`/`None` must not hand its index to `r.is_err()` / `case Err` on
        // an untyped Result (UdpResult.Err=2 made builtin is_err always false).
        let builtin = match variant {
            "Ok" | "Err" => builtin_owner_discriminant("Result", variant),
            "Some" | "None" => builtin_owner_discriminant("Option", variant),
            _ => None,
        };
        if let Some(index) = builtin {
            self.report_builtin_assumed_over_user_enum(variant, index);
            return builtin;
        }
        let mut agreed: Option<i64> = None;
        for (id, ty) in &self.types {
            let HirType::Enum { name, variants, .. } = ty else {
                continue;
            };
            let index = if let Some(explicit) = self.explicit_discriminant(name, variant) {
                explicit
            } else {
                let Some(pos) = simple_runtime::value::declared_variant_discriminant(
                    variants.iter().map(|(vname, _)| vname.as_str()),
                    variant,
                ) else {
                    continue;
                };
                i64::from(pos)
            };
            if self.merged_enum_ids.contains(id) {
                return None;
            }
            match agreed {
                Some(prior) if prior != index => return None,
                _ => agreed = Some(index),
            }
        }
        agreed
    }

    /// Non-fatal (strict-safe) note when an unresolved builtin variant name is
    /// lowered as the builtin while a visible user enum declares it elsewhere,
    /// e.g. a bare `case None:` beside `TraceLevel.None` = 0. Once per variant.
    fn report_builtin_assumed_over_user_enum(&self, variant: &str, builtin: i64) {
        static REPORTED: std::sync::OnceLock<dashmap::DashSet<String>> = std::sync::OnceLock::new();
        let reported = REPORTED.get_or_init(dashmap::DashSet::new);
        if reported.contains(variant) {
            return;
        }
        let disagreeing = self.types.iter().find_map(|(id, ty)| match ty {
            HirType::Enum { name, variants, .. } if !self.merged_enum_ids.contains(id) => {
                simple_runtime::value::declared_variant_discriminant(variants.iter().map(|(n, _)| n.as_str()), variant)
                    .filter(|&index| i64::from(index) != builtin)
                    .map(|index| (name.clone(), index))
            }
            _ => None,
        });
        if let Some((enum_name, index)) = disagreeing {
            if reported.insert(variant.to_string()) {
                eprintln!(
                    "warning[enum-discriminant-builtin-assumed]: variant `{variant}` with no resolvable owner lowered \
                     as builtin ({builtin}); visible enum `{enum_name}` declares it at {index} (see #6953)"
                );
            }
        }
    }

    fn declared_index_through(&self, ty: TypeId, variant: &str, depth: u8) -> Option<i64> {
        match self.types.get(&ty)? {
            HirType::Enum { name, variants, .. } if !self.merged_enum_ids.contains(&ty) => {
                if let Some(explicit) = self.explicit_discriminant(name, variant) {
                    return Some(explicit);
                }
                simple_runtime::value::declared_variant_discriminant(variants.iter().map(|(name, _)| name.as_str()), variant)
                    .map(i64::from)
            }
            HirType::Pointer { inner, .. } if depth < 4 => self.declared_index_through(*inner, variant, depth + 1),
            _ => None,
        }
    }

    fn nominal_name(ty: &HirType) -> Option<&str> {
        match ty {
            HirType::Struct { name, .. } | HirType::Enum { name, .. } | HirType::Bitfield { name, .. } => Some(name),
            _ => None,
        }
    }

    fn is_canonical_builtin_name(name: &str) -> bool {
        // This is intentionally limited to the four spellings of the text
        // primitive.  Whether declarations may shadow numeric, sentinel, and
        // dynamic built-ins is a separate language decision.
        matches!(name, "str" | "Str" | "text" | "String")
    }

    pub fn get(&self, id: TypeId) -> Option<&HirType> {
        self.types.get(&id)
    }

    /// Iterate over all registered types
    pub fn iter(&self) -> impl Iterator<Item = (TypeId, &HirType)> {
        self.types.iter().map(|(id, ty)| (*id, ty))
    }

    /// Number of registered types (a cheap change detector for caches).
    pub fn type_count(&self) -> usize {
        self.types.len()
    }

    /// Get the element type of an array type
    pub fn get_array_element(&self, id: TypeId) -> Option<TypeId> {
        match self.types.get(&id) {
            Some(HirType::Array { element, .. }) => Some(*element),
            _ => None,
        }
    }

    /// Get the element type of an iterable type (for-loop type inference)
    ///
    /// Handles multiple iterable types:
    /// - Arrays [T] → element type T
    /// - Strings → element type is String (character iteration; `for ch in
    ///   text:` binds `ch` to a single-character text value, matching the
    ///   tree-walking interpreter's `iter_to_vec` behavior and the language's
    ///   "characters are 1-length text" convention — explicit byte access
    ///   remains available via `.bytes()`). Byte-width TypeId::U8 was tried
    ///   previously but disagreed with the interpreter's char-per-iteration
    ///   semantics AND wasn't matched by the MIR for-loop lowering's own
    ///   element-type re-derivation (which only recognizes `HirType::Array`),
    ///   so a full 8-byte tagged Str RuntimeValue got stored into a 1-byte
    ///   `u8`-declared loop-variable slot — corrupting the loop variable
    ///   (see doc/08_tracking/bug/for_loop_over_text_char_code_at_zero_len_crash_2026-07-19.md).
    /// - Other types (Range, custom iterators) → None (caller should fallback)
    pub fn get_iterable_element(&mut self, id: TypeId) -> Option<TypeId> {
        // Dicts: iterate as (K, V) 2-tuples. This MUST be HirType::Tuple
        // rather than a 2-element array or the bare value type, to match
        // the runtime representation the For codegen consumes:
        // `rt_for_iterable(dict)` -> `rt_dict_entries` (runtime/src/value/
        // dict.rs) yields an ARRAY whose elements are `rt_tuple_new(2)`
        // heap TUPLES — one tagged tuple handle per entry, exactly what
        // the interpreter binds (`Value::Tuple([key, value])`,
        // interpreter_call/block_execution.rs `get_iterator_values`). The
        // pure-Simple MIR producer types the same entry as
        // `Tuple(K, V)` (50.mir/mir_lowering_stmts.spl, dict entries
        // lane), and the seed codegen stores every non-primitive TypeId —
        // Tuple included — as ONE pointer-sized word (codegen/
        // types_util.rs `type_id_to_cranelift`/`type_id_size`), so a
        // Tuple-typed loop slot holds the tagged tuple handle verbatim
        // with no aggregate-layout ABI risk. Field/index access on the
        // entry then resolves through the existing tuple paths (HIR
        // access.rs tuple index typing; MIR `rt_tuple_get`). Without this
        // arm the entry lowered as ANY and native HIR hard-failed on any
        // field access off it (bug:
        // doc/08_tracking/bug/seed_native_hir_dict_for_loop_entry_any_2026_10_22.md).
        if let Some(HirType::Dict { key, value }) = self.types.get(&id) {
            let (key, value) = (*key, *value);
            let entry = self.register(HirType::Tuple(vec![key, value]));
            return Some(entry);
        }
        match self.types.get(&id) {
            // Arrays: element type is T
            Some(HirType::Array { element, .. }) => Some(*element),
            // Strings: iterate as characters (single-char text), matching
            // interpreter semantics. See doc comment above.
            Some(HirType::String) => Some(TypeId::STRING),
            // Tuples: not typically iterable, but could be
            Some(HirType::Tuple(elements)) if !elements.is_empty() => {
                // For tuples, check if all elements have the same type
                let first = elements[0];
                if elements.iter().all(|e| *e == first) {
                    Some(first)
                } else {
                    // Heterogeneous tuple - no common element type
                    None
                }
            }
            Some(HirType::LabeledTuple(fields)) if !fields.is_empty() => {
                let first = fields[0].1;
                if fields.iter().all(|(_, ty)| *ty == first) {
                    Some(first)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn lookup(&self, name: &str) -> Option<TypeId> {
        self.name_to_id.get(self.scoped_name(name)).copied()
    }

    /// The registered name `name` denotes in the current owner scope.
    pub fn scoped_name<'a>(&'a self, name: &'a str) -> &'a str {
        if self.scope_aliases.is_empty() {
            return name;
        }
        self.scope_aliases.get(name).map(String::as_str).unwrap_or(name)
    }

    /// Install an owner-scope overlay, returning the previous one.
    pub(crate) fn replace_scope_aliases(&mut self, scope: HashMap<String, String>) -> HashMap<String, String> {
        std::mem::replace(&mut self.scope_aliases, scope)
    }

    /// Record const-generic integer bindings (`N -> 4`) on an instantiated struct TypeId.
    pub(crate) fn record_const_generic_bindings(&mut self, ty: TypeId, bindings: HashMap<String, i64>) {
        if !bindings.is_empty() {
            self.const_generic_bindings.insert(ty, bindings);
        }
    }

    /// Return const-generic integer bindings associated with `ty`, if any.
    pub(crate) fn const_generic_bindings(&self, ty: TypeId) -> Option<&HashMap<String, i64>> {
        self.const_generic_bindings.get(&ty)
    }

    pub fn set_enum_variant_int_values(&mut self, type_id: TypeId, values: HashMap<String, i64>) {
        if !values.is_empty() {
            self.enum_variant_int_values.insert(type_id, values);
        }
    }

    pub fn enum_variant_int_value(&self, type_id: TypeId, variant: &str) -> Option<i64> {
        self.enum_variant_int_values.get(&type_id).and_then(|m| m.get(variant).copied())
    }

    /// Register a type alias - maps a name to an existing type ID
    /// Used for simple type aliases and refined types (CTR-020)
    pub fn register_alias(&mut self, name: String, type_id: TypeId) {
        self.name_to_id.insert(name, type_id);
    }

    /// Check if a type is snapshot-safe for use in old() expressions (CTR-060-062)
    ///
    /// Snapshot-safe types can be safely captured at function entry and compared
    /// in postconditions. These include:
    /// - CTR-060: Primitives (bool, integers, floats)
    /// - CTR-060: Nil type
    /// - CTR-060: Enums (captured by discriminant)
    /// - CTR-061: Immutable value types (structs with no mutable references)
    ///
    /// Types that are NOT snapshot-safe:
    /// - Mutable references
    /// - Types containing mutable state
    /// - Function types
    /// - Unknown types
    pub fn is_snapshot_safe(&self, type_id: TypeId) -> bool {
        match self.get(type_id) {
            Some(HirType::Void) => true,
            Some(HirType::Bool) => true,
            Some(HirType::Int { .. }) => true,
            Some(HirType::Float { .. }) => true,
            Some(HirType::String) => true, // Strings are immutable
            Some(HirType::Nil) => true,
            Some(HirType::Char) => true,        // Chars are primitives
            Some(HirType::Enum { .. }) => true, // Enums captured by discriminant

            // Tuples are safe if all elements are safe
            Some(HirType::Tuple(elements)) => elements.iter().all(|e| self.is_snapshot_safe(*e)),
            Some(HirType::LabeledTuple(fields)) => fields.iter().all(|(_, ty)| self.is_snapshot_safe(*ty)),

            // Arrays are safe if elements are safe (assuming immutable array)
            Some(HirType::Array { element, .. }) => self.is_snapshot_safe(*element),

            // SIMD vectors are safe if elements are safe (always primitive types)
            Some(HirType::Simd { element, .. }) => self.is_snapshot_safe(*element),

            // Bitfields are safe if the backing storage is safe.
            Some(HirType::Bitfield { backing, .. }) => self.is_snapshot_safe(*backing),

            // Unit types are snapshot-safe (they're constrained primitives)
            Some(HirType::UnitType { .. }) => true,

            // Union types are snapshot-safe if all variants are snapshot-safe
            Some(HirType::Union { variants }) => variants.iter().all(|v| self.is_snapshot_safe(*v)),

            // Mixins are snapshot-safe if all fields are snapshot-safe
            Some(HirType::Mixin { fields, .. }) => fields.iter().all(|(_, ty)| self.is_snapshot_safe(*ty)),

            // CTR-061: Structs are snapshot-safe if all fields are snapshot-safe
            // CTR-062: Structs with #[snapshot] attribute have custom snapshot semantics
            Some(HirType::Struct {
                fields, has_snapshot, ..
            }) => {
                // If marked with #[snapshot], always consider it snapshot-safe
                if *has_snapshot {
                    return true;
                }
                // Otherwise, check all fields recursively
                fields.iter().all(|(_, ty)| self.is_snapshot_safe(*ty))
            }

            // Pointers are only safe if they're immutable borrows
            Some(HirType::Pointer {
                kind,
                capability: _,
                inner,
            }) => matches!(kind, PointerKind::Borrow) && self.is_snapshot_safe(*inner),

            // Promise types are snapshot-safe if their inner type is
            // (snapshotting a promise captures its eventual value)
            Some(HirType::Promise { inner }) => self.is_snapshot_safe(*inner),

            // Extern classes are opaque - conservatively not snapshot-safe
            Some(HirType::ExternClass { .. }) => false,

            // Functions and unknown types are not snapshot-safe
            Some(HirType::Function { .. }) => false,
            Some(HirType::Unknown) => false,
            // Any type is not snapshot-safe (could contain mutable data)
            Some(HirType::Any) => false,
            // Dicts are mutable containers (same runtime repr as Any).
            Some(HirType::Dict { .. }) => false,
            None => false,
        }
    }

    /// Get the name of a struct/class/enum type for invariant lookup (CTR-012)
    ///
    /// Returns the type name if the type is a named type (struct, class, enum),
    /// otherwise returns None.
    ///
    /// Classes in Simple are represented as `HirType::Struct` and receivers
    /// are commonly wrapped in `HirType::Pointer { inner, .. }` at the MIR
    /// boundary (e.g. `var shell = DesktopShell.new()`). Without following
    /// the pointer through to its struct inner, MIR method-call lowering
    /// falls back to a bare method name like `"init"`. The native-build
    /// codegen then picks the shortest-named `.init` symbol across the whole
    /// module — silently dispatching `shell.init()` to `Ps2Keyboard.init()`,
    /// which caused Agent V's `DesktopShell.init()` disappearance on the
    /// x86_64 baremetal desktop lane. Follow one layer of pointer wrapping
    /// so named receivers always surface their class name.
    pub fn get_type_name(&self, type_id: TypeId) -> Option<&str> {
        match self.get(type_id) {
            Some(HirType::Struct { name, .. }) => Some(name.as_str()),
            Some(HirType::Bitfield { name, .. }) => Some(name.as_str()),
            Some(HirType::Enum { name, .. }) => Some(name.as_str()),
            Some(HirType::ExternClass { name }) => Some(name.as_str()),
            Some(HirType::Pointer { inner, .. }) => {
                // Guard against self-referential pointers.
                if *inner == type_id {
                    None
                } else {
                    self.get_type_name(*inner)
                }
            }
            _ => None,
        }
    }

    /// Get all registered type names for error suggestions (E1011)
    pub fn all_type_names(&self) -> Vec<String> {
        self.name_to_id.keys().cloned().collect()
    }
}
