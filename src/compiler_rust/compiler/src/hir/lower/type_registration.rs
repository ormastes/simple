// Type registration for HIR lowering
//
// This module handles registration of various type definitions during
// the first pass of module lowering:
// - Structs
// - Classes (with inheritance and mixins)
// - Enums
// - Mixins
// - Type aliases (with refinement predicates)
// - Traits (with vtable slots)

use simple_parser::{self as ast};

use super::super::types::*;
use super::context::FunctionContext;
use super::error::{LowerError, LowerResult};
use super::lowerer::Lowerer;

impl Lowerer {
    fn is_canonical_stdlib_builtin_definition(path_or_owner: &str, name: &str) -> bool {
        let normalized = path_or_owner.replace('\\', "/");
        match name {
            "Option" => {
                normalized.ends_with("core/option.spl")
                    || normalized.ends_with("core.option")
            }
            "Result" => {
                normalized.ends_with("core/result.spl")
                    || normalized.ends_with("core.result")
            }
            "text" => {
                normalized.ends_with("core/string_core.spl")
                    || normalized.ends_with("core.string_core")
            }
            _ => false,
        }
    }

    pub(crate) fn check_not_builtin_type_name(
        &self,
        kind: &'static str,
        name: &str,
        attrs: &[ast::Attribute],
    ) -> LowerResult<()> {
        if !TypeRegistry::is_builtin_type_name(name) {
            return Ok(());
        }
        let owner = Self::flatten_owner_of(attrs.iter().map(|a| a.name.as_str()));
        if let Some(ref owner_name) = owner {
            if Self::is_canonical_stdlib_builtin_definition(owner_name, name) {
                return Ok(());
            }
        } else if let Some(ref current_file) = self.current_file {
            let file_str = current_file.to_string_lossy();
            if Self::is_canonical_stdlib_builtin_definition(&file_str, name) {
                return Ok(());
            }
        }
        Err(LowerError::BuiltinTypeRedeclaration {
            kind,
            name: name.to_string(),
        })
    }

    pub(crate) fn validate_user_type_declarations(&self, ast_module: &ast::Module) -> LowerResult<()> {
        for item in &ast_module.items {
            match item {
                ast::Node::Struct(s) => self.check_not_builtin_type_name("struct", &s.name, &s.attributes)?,
                ast::Node::Class(c) => {
                    let kind = if c.is_value_type { "struct" } else { "class" };
                    self.check_not_builtin_type_name(kind, &c.name, &c.attributes)?;
                }
                ast::Node::Enum(e) => self.check_not_builtin_type_name("enum", &e.name, &e.attributes)?,
                ast::Node::Actor(a) => self.check_not_builtin_type_name("actor", &a.name, &[])?,
                ast::Node::Trait(t) => self.check_not_builtin_type_name("trait", &t.name, &[])?,
                ast::Node::TypeAlias(ta) => self.check_not_builtin_type_name("type", &ta.name, &[])?,
                ast::Node::ClassAlias(ca) => self.check_not_builtin_type_name("type", &ca.name, &[])?,
                ast::Node::Bitfield(bf) => self.check_not_builtin_type_name("bitfield", &bf.name, &[])?,
                ast::Node::Mixin(m) => self.check_not_builtin_type_name("mixin", &m.name, &[])?,
                _ => {}
            }
        }
        Ok(())
    }

    fn record_field_declarations(&mut self, type_id: TypeId, owner: String, fields: &[ast::Field]) {
        let declared = fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
        match self.struct_field_declared_types.get(&type_id) {
            Some(None) => return,
            Some(Some((previous_owner, _))) if previous_owner != &owner => {
                self.struct_field_declared_types.insert(type_id, None);
                return;
            }
            _ => {}
        }
        self.struct_field_declared_types.insert(type_id, Some((owner, declared)));
    }

    fn field_declaration_owner<'a>(&self, attrs: impl IntoIterator<Item = &'a str>) -> String {
        Self::flatten_owner_of(attrs)
            .or_else(|| self.current_file.as_ref().map(|p| crate::interpreter::normalize_path_key(p).to_string_lossy().into_owned()))
            .unwrap_or_else(|| "<local-module>".to_string())
    }
    fn register_named_struct_preserving_distinct_layout(&mut self, name: String, hir_type: HirType) -> TypeId {
        let HirType::Struct { fields: new_fields, .. } = &hir_type else {
            return self.module.types.update_named(name, hir_type);
        };

        if let Some(existing_id) = self.module.types.lookup(&name) {
            if let Some(HirType::Struct {
                fields: existing_fields,
                ..
            }) = self.module.types.get(existing_id)
            {
                if !existing_fields.is_empty() && !new_fields.is_empty() && existing_fields != new_fields {
                    return self.module.types.register_named(name, hir_type);
                }
            }
        }

        self.module.types.update_named(name, hir_type)
    }

    fn record_type_kind(&mut self, name: &str, is_value: bool) {
        let earlier = self.module.type_value_kinds.insert(name.to_string(), is_value);
        if earlier.is_some_and(|kind| kind != is_value) {
            self.mixed_kind_type_names.insert(name.to_string());
        }
    }

    /// Flatten owner of the declaration of `name` being registered. The import
    /// loader registers a flattened type a second time from its own source file,
    /// where nothing is tagged: that file is then the owner.
    fn type_declaring_owner(&self, name: &str, attributes: &[ast::Attribute]) -> Option<String> {
        Self::flatten_owner_of(attributes.iter().map(|a| a.name.as_str())).or_else(|| {
            let file = crate::interpreter::normalize_path_key(self.current_file.as_deref()?);
            let file = file.to_string_lossy();
            self.flatten_all_type_owners
                .get(name)?
                .iter()
                .flatten()
                .find(|owner| **owner == *file)
                .cloned()
        })
    }

    /// Register a class type and its invariant
    ///
    /// Inherited invariants: If the class extends a parent class, the child class
    /// inherits all invariants from the parent. This ensures Liskov Substitution
    /// Principle - a child class must maintain all parent invariants.
    pub(crate) fn register_class(&mut self, c: &ast::ClassDef) -> LowerResult<TypeId> {
        let kind = if c.is_value_type { "struct" } else { "class" };
        self.check_not_builtin_type_name(kind, &c.name, &c.attributes)?;
        // See `register_struct` below: record the declaring file so
        // `lower_struct_init_fields` can tell a typo from a bare-name collision.
        // Classes need this as much as structs -- the reported bug's repro
        // (`class Font { id, size }`, `Font(bogus: 111, size: 8)`) is a CLASS.
        self.struct_decl_files.insert(c.name.clone(), self.current_file.clone());
        // Record declared field DEFAULTS so `lower_struct_init_fields` can fill
        // an omitted slot with the real default instead of the nil tag `3`.
        // See `Lowerer::struct_field_defaults`.
        let defaults: std::collections::HashMap<String, ast::Expr> = c
            .fields
            .iter()
            .filter_map(|f| f.default.clone().map(|d| (f.name.clone(), d)))
            .collect();
        if !defaults.is_empty() {
            self.struct_field_defaults.insert(c.name.clone(), defaults);
            let owner = self.type_declaring_owner(&c.name, &c.attributes);
            self.struct_field_default_owners.insert(c.name.clone(), owner);
        }

        // F1/S3 — carry the declaration KIND the parser knew into HIR. `class`
        // decls arrive with `is_value_type == false`; a `struct … with Mixin`
        // is also routed through this function as a ClassDef but keeps
        // `is_value_type == true` (parser/src/types_def/mod.rs:109), so read
        // the flag rather than assuming this path means "class".
        self.record_type_kind(&c.name, c.is_value_type);

        // Collect class's own fields
        let mut fields: Vec<_> = c
            .fields
            .iter()
            .map(|f| {
                let ty = self.resolve_type(&f.ty).unwrap_or(TypeId::VOID);
                (f.name.clone(), ty)
            })
            .collect();

        // Apply mixins: add mixin fields to the class
        for mixin_ref in &c.mixins {
            if let Some(mixin_type_id) = self.module.types.lookup(&mixin_ref.name) {
                if let Some(HirType::Mixin {
                    fields: mixin_fields, ..
                }) = self.module.types.get(mixin_type_id)
                {
                    // Add mixin fields to class fields
                    for (field_name, field_type) in mixin_fields.clone() {
                        // Check for field name conflicts
                        if fields.iter().any(|(existing, _)| existing == &field_name) {
                            // Field already exists - this is a conflict
                            // For now, skip the duplicate field (last-one-wins semantics)
                            // A future enhancement could emit a warning or error
                            continue;
                        }
                        fields.push((field_name, field_type));
                    }
                }
            }
        }

        let type_id = self.register_named_struct_preserving_distinct_layout(
            c.name.clone(),
            HirType::Struct {
                name: c.name.clone(),
                fields,
                has_snapshot: c.is_snapshot(),
                generic_params: c.generic_params.clone(),
                is_generic_template: c.is_generic_template,
                type_bindings: std::collections::HashMap::new(), // Will be filled during specialization
            },
        );
        let owner = self.field_declaration_owner(c.attributes.iter().map(|a| a.name.as_str())
            .chain(c.methods.iter().flat_map(|m| m.attributes.iter().map(|a| a.name.as_str()))));
        self.record_field_declarations(type_id, owner, &c.fields);
        if let Some(canonical_key) = self.global_struct_key_for_name(&c.name) {
            if canonical_key != c.name {
                self.module.types.register_alias(canonical_key, type_id);
            }
        }

        // Build combined invariant: parent invariants + child invariants
        let mut hir_invariant = HirTypeInvariant::default();
        let mut ctx = FunctionContext::new(TypeId::VOID);

        // Inherit parent invariants if class extends another class
        if let Some(ref parent_name) = c.parent {
            if let Some(parent_invariant) = self.module.type_invariants.get(parent_name) {
                // Clone parent invariant conditions into child
                for clause in &parent_invariant.conditions {
                    hir_invariant.conditions.push(clause.clone());
                }
            }
        }

        // Add child's own invariants
        if let Some(ref invariant) = c.invariant {
            for clause in &invariant.conditions {
                let owner = self.type_declaring_owner(&c.name, &c.attributes);
                let condition = self.lower_expr_in_owner_scope(owner, &clause.condition, &mut ctx)?;
                hir_invariant.conditions.push(HirContractClause {
                    condition,
                    message: clause.message.clone(),
                });
            }
        }

        // Register combined invariant if non-empty
        if !hir_invariant.conditions.is_empty() {
            self.module.type_invariants.insert(c.name.clone(), hir_invariant);
        }

        Ok(type_id)
    }

    pub(crate) fn register_struct(&mut self, s: &ast::StructDef) -> LowerResult<TypeId> {
        self.check_not_builtin_type_name("struct", &s.name, &s.attributes)?;
        // If this struct has `@packed` attribute and any field has a bit-width annotation,
        // desugar it into a `HirType::Bitfield` so that FR-DRIVER-0008's shift/mask
        // codegen applies.  A struct with `@packed` but no bit-width fields stays a
        // regular struct (dense layout, no bitfield packing).
        let is_packed = s.attributes.iter().any(|a| a.name == "packed");
        let has_bitwidth_fields = s.fields.iter().any(|f| f.bit_width.is_some());

        // F1/S3 — recorded BEFORE the packed-bitfield early return below, so a
        // `@packed` struct is not silently left kindless.
        self.record_type_kind(&s.name, true);

        if is_packed && has_bitwidth_fields {
            return self.register_packed_struct_as_bitfield(s);
        }

        // Record which source file DECLARED this bare name. `lower_struct_init_fields`
        // uses it to tell a genuine typo from a same-bare-name struct imported from
        // another module -- it only hard-rejects an unknown named argument when the
        // construction site is in this same file. See the SOUNDNESS GATE comment in
        // hir/lower/expr/collections.rs.
        self.struct_decl_files.insert(s.name.clone(), self.current_file.clone());
        // Record declared field DEFAULTS so `lower_struct_init_fields` can fill
        // an omitted slot with the real default instead of the nil tag `3`.
        // See `Lowerer::struct_field_defaults`.
        let defaults: std::collections::HashMap<String, ast::Expr> = s
            .fields
            .iter()
            .filter_map(|f| f.default.clone().map(|d| (f.name.clone(), d)))
            .collect();
        if !defaults.is_empty() {
            self.struct_field_defaults.insert(s.name.clone(), defaults);
            let owner = self.type_declaring_owner(&s.name, &s.attributes);
            self.struct_field_default_owners.insert(s.name.clone(), owner);
        }

        let mut fields = Vec::new();
        for field in &s.fields {
            match self.resolve_type(&field.ty) {
                Ok(ty) => {
                    fields.push((field.name.clone(), ty));
                }
                Err(e) => {
                    return Err(e);
                }
            }
        }

        let hir_type = HirType::Struct {
            name: s.name.clone(),
            fields,
            has_snapshot: s.is_snapshot(),
            generic_params: s.generic_params.clone(),
            is_generic_template: s.is_generic_template,
            type_bindings: std::collections::HashMap::new(), // Will be filled during specialization
        };

        let type_id = self.register_named_struct_preserving_distinct_layout(s.name.clone(), hir_type);
        let owner = self.field_declaration_owner(s.attributes.iter().map(|a| a.name.as_str())
            .chain(s.methods.iter().flat_map(|m| m.attributes.iter().map(|a| a.name.as_str()))));
        self.record_field_declarations(type_id, owner, &s.fields);
        if let Some(canonical_key) = self.global_struct_key_for_name(&s.name) {
            if canonical_key != s.name {
                self.module.types.register_alias(canonical_key, type_id);
            }
        }

        // Register struct invariant if present
        if let Some(ref invariant) = s.invariant {
            let mut ctx = FunctionContext::new(TypeId::VOID);
            let mut hir_invariant = HirTypeInvariant::default();

            for clause in &invariant.conditions {
                let owner = self.type_declaring_owner(&s.name, &s.attributes);
                let condition = self.lower_expr_in_owner_scope(owner, &clause.condition, &mut ctx)?;
                hir_invariant.conditions.push(HirContractClause {
                    condition,
                    message: clause.message.clone(),
                });
            }

            self.module.type_invariants.insert(s.name.clone(), hir_invariant);
        }

        Ok(type_id)
    }

    /// Desugar an `@packed struct` with bit-width fields into `HirType::Bitfield`.
    ///
    /// The backing type is inferred from the struct fields: we find the first
    /// field whose type is a named integer type (u8/u16/u32/u64/i8 etc.) and use
    /// that as the backing storage.  All fields must have a `bit_width` annotation.
    /// Fields without a bit-width on an `@packed` struct are an error.
    ///
    /// Example:
    /// ```simple
    /// @packed
    /// struct StatusReg:
    ///     carry: u32:1
    ///     zero: u32:1
    ///     mode: u32:4
    /// ```
    /// This desugars to `HirType::Bitfield { backing: u32, fields: [...] }`.
    fn register_packed_struct_as_bitfield(&mut self, s: &ast::StructDef) -> LowerResult<TypeId> {
        // Determine the backing type from the fields.
        // All bit-width fields must share the same base type; we use the first.
        let backing = {
            let first = s.fields.iter().find(|f| f.bit_width.is_some()).ok_or_else(|| {
                LowerError::Unsupported(format!("@packed struct '{}' has no bit-width annotated fields", s.name))
            })?;
            let ty = self.resolve_type(&first.ty)?;
            if self.bit_width_for_type(ty).is_none() {
                return Err(LowerError::Unsupported(format!(
                    "@packed struct '{}' field '{}' must have an integer base type for bitfield packing",
                    s.name, first.name
                )));
            }
            ty
        };

        let backing_bits = self.bit_width_for_type(backing).unwrap();

        let mut offset = 0u32;
        let mut hir_fields = Vec::new();
        for field in &s.fields {
            let width = match field.bit_width {
                Some(w) => w as u32,
                None => {
                    return Err(LowerError::Unsupported(format!(
                        "@packed struct '{}' field '{}' is missing a bit-width annotation (`field: Type:N`)",
                        s.name, field.name
                    )));
                }
            };

            if offset + width > backing_bits {
                return Err(LowerError::Unsupported(format!(
                    "@packed struct '{}' uses {} bits but backing type only has {} bits",
                    s.name,
                    offset + width,
                    backing_bits
                )));
            }

            let is_reserved = field.name.starts_with('_');
            hir_fields.push(HirBitfieldField {
                name: field.name.clone(),
                bit_offset: offset,
                bit_width: width,
                is_reserved,
                ty: backing,
            });
            offset += width;
        }

        let hir_type = HirType::Bitfield {
            name: s.name.clone(),
            backing,
            fields: hir_fields,
            generic_params: s.generic_params.clone(),
            is_generic_template: s.is_generic_template,
            type_bindings: std::collections::HashMap::new(),
        };

        let type_id = self.module.types.update_named(s.name.clone(), hir_type);
        Ok(type_id)
    }

    pub(crate) fn register_bitfield(&mut self, bf: &ast::BitfieldDef) -> LowerResult<TypeId> {
        self.check_not_builtin_type_name("bitfield", &bf.name, &[])?;
        let backing = self.resolve_bitfield_backing_type(bf)?;
        let backing_bits = self.bit_width_for_type(backing).ok_or_else(|| {
            LowerError::Unsupported(format!("bitfield '{}' must use an integer backing type", bf.name))
        })?;

        let mut offset = 0u32;
        let mut fields = Vec::new();
        for field in &bf.fields {
            let width = field.bits as u32;
            if offset + width > backing_bits {
                return Err(LowerError::Unsupported(format!(
                    "bitfield '{}' uses {} bits but backing type only has {} bits",
                    bf.name,
                    offset + width,
                    backing_bits
                )));
            }

            fields.push(HirBitfieldField {
                name: field.name.clone(),
                bit_offset: offset,
                bit_width: width,
                is_reserved: field.is_reserved,
                ty: backing,
            });
            offset += width;
        }

        let hir_type = HirType::Bitfield {
            name: bf.name.clone(),
            backing,
            fields,
            generic_params: Vec::new(),
            is_generic_template: false,
            type_bindings: std::collections::HashMap::new(),
        };

        let type_id = self.module.types.update_named(bf.name.clone(), hir_type);
        Ok(type_id)
    }

    fn resolve_bitfield_backing_type(&mut self, bf: &ast::BitfieldDef) -> LowerResult<TypeId> {
        if let Some(base_type) = &bf.base_type {
            let ty = self.resolve_type(base_type)?;
            if self.bit_width_for_type(ty).is_some() {
                return Ok(ty);
            }
            return Err(LowerError::Unsupported(format!(
                "bitfield '{}' backing type must be an integer type",
                bf.name
            )));
        }

        let total_bits: u32 = bf.fields.iter().map(|f| f.bits as u32).sum();
        Ok(match total_bits {
            0..=8 => TypeId::U8,
            9..=16 => TypeId::U16,
            17..=32 => TypeId::U32,
            33..=64 => TypeId::U64,
            _ => {
                return Err(LowerError::Unsupported(format!(
                    "bitfield '{}' exceeds 64 bits; Rust seed bitfields currently cap at u64 backing storage",
                    bf.name
                )))
            }
        })
    }

    fn bit_width_for_type(&self, ty: TypeId) -> Option<u32> {
        match ty {
            TypeId::I8 | TypeId::U8 => Some(8),
            TypeId::I16 | TypeId::U16 => Some(16),
            TypeId::I32 | TypeId::U32 | TypeId::CHAR => Some(32),
            TypeId::I64 | TypeId::U64 => Some(64),
            _ => None,
        }
    }

    pub(crate) fn register_mixin(&mut self, m: &ast::MixinDef) -> LowerResult<TypeId> {
        self.check_not_builtin_type_name("mixin", &m.name, &[])?;
        // Lower fields
        let mut fields = Vec::new();
        for field in &m.fields {
            let ty = self.resolve_type(&field.ty)?;
            fields.push((field.name.clone(), ty));
        }

        // Lower method signatures
        let mut methods = Vec::new();
        for method in &m.methods {
            let params: Vec<TypeId> = method
                .params
                .iter()
                .map(|p| self.resolve_type_opt(&p.ty))
                .collect::<LowerResult<Vec<_>>>()?;
            let ret = self.resolve_type_opt(&method.return_type)?;

            methods.push(HirMixinMethod {
                name: method.name.clone(),
                params,
                ret,
            });
        }

        // Extract type parameters (use generic_params from MixinDef)
        let type_params = m.generic_params.clone();

        // Extract trait bounds (use required_traits from MixinDef)
        let trait_bounds = m.required_traits.clone();

        // Extract required method names
        let required_methods: Vec<String> = m.required_methods.iter().map(|rm| rm.name.clone()).collect();

        let hir_type = HirType::Mixin {
            name: m.name.clone(),
            type_params,
            fields,
            methods,
            trait_bounds,
            required_methods,
            is_generic_template: !m.generic_params.is_empty(),
        };

        let type_id = self.module.types.register_named(m.name.clone(), hir_type);

        Ok(type_id)
    }

    /// Erase a one-field record unit (`unit Name: T`) to its scalar `T` for
    /// native/JIT lowering. The name becomes an alias of `T`, so operators and
    /// parameter passing run on the scalar; see `lower_record_unit_ctor` and the
    /// `.value` identity in field access. Non-scalar bases are left to the
    /// existing (interpreter) path.
    pub(crate) fn register_record_unit_scalar(&mut self, u: &ast::UnitDef) {
        if u.base_types.len() != 1 {
            return;
        }
        let Ok(base) = self.resolve_type(&u.base_types[0]) else {
            return;
        };
        if !Self::is_scalar_type(self.module.types.get(base)) {
            return;
        }
        self.module.types.register_alias(u.name.clone(), base);
        self.record_unit_scalars.insert(u.name.clone(), base);
    }

    pub(crate) fn is_scalar_type(ty: Option<&HirType>) -> bool {
        matches!(
            ty,
            Some(HirType::Bool | HirType::Char | HirType::Int { .. } | HirType::Float { .. } | HirType::String)
        )
    }

    /// `Name(v)` / `Name(value: v)` for an erased record unit lowers to `v`.
    pub(crate) fn lower_record_unit_ctor(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        let Some(&base) = self.record_unit_scalars.get(name) else {
            return Ok(None);
        };
        if args.len() != 1 || args[0].name.as_deref().is_some_and(|n| n != "value") {
            return Ok(None);
        }
        let mut inner = self.lower_expr(&args[0].value, ctx)?;
        if inner.ty == TypeId::ANY {
            inner.ty = base;
        }
        Ok(Some(inner))
    }

    /// Register a type alias, with optional refinement predicate (CTR-020)
    pub(crate) fn register_type_alias(&mut self, ta: &ast::TypeAliasDef) -> LowerResult<TypeId> {
        self.check_not_builtin_type_name("type", &ta.name, &[])?;
        let base_type = self.resolve_type(&ta.ty)?;

        if let Some(target_name) = match &ta.ty {
            ast::Type::Simple(name) => Some(name.clone()),
            ast::Type::Generic { name, .. } => Some(name.clone()),
            ast::Type::Simd { lanes, element } => match element.as_ref() {
                ast::Type::Simple(name) if matches!(name.as_str(), "f32" | "f64" | "i32" | "i64") => {
                    Some(format!("{name}x{lanes}"))
                }
                _ => None,
            },
            _ => None,
        } {
            self.register_type_alias_mapping(ta.name.clone(), target_name);
        }
        // Aliases that name themselves, also through each other, have no expansion.
        if ta.generic_params.is_empty() {
            self.generic_aliases.remove(&ta.name);
        } else if self.alias_target_names(&ta.ty, &ta.name, 0) {
            let through: Vec<String> = self
                .generic_aliases
                .iter()
                .filter(|(_, alias)| self.alias_target_names(&alias.ty, &ta.name, 0))
                .map(|(name, _)| name.clone())
                .collect();
            for name in through {
                self.generic_aliases.remove(&name);
            }
            self.generic_aliases.remove(&ta.name);
        } else {
            self.generic_aliases.insert(ta.name.clone(), ta.clone());
        }

        // Register the type alias name as an alias to the base type
        // For now, we just use the base type ID directly
        // The refinement predicate is stored separately for runtime checks

        if let Some(ref where_clause) = ta.where_clause {
            // This is a refined type: `type PosI64 = i64 where self > 0`
            // Lower the predicate with a synthetic 'self' binding
            let mut ctx = FunctionContext::new(base_type);
            // Add 'self' as a local variable for the predicate
            ctx.add_local("self".to_string(), base_type, simple_parser::Mutability::Immutable);

            let predicate = self.lower_expr(where_clause, &mut ctx)?;

            let refined_type = HirRefinedType {
                name: ta.name.clone(),
                base_type,
                predicate,
            };

            self.module.refined_types.insert(ta.name.clone(), refined_type);
        }

        // Register the type alias name to map to the base type
        self.module.types.register_alias(ta.name.clone(), base_type);

        // Record the binding in the module log (FR-COMPILER-007)
        let alias_type_id = self.module.types.lookup(&ta.name).unwrap_or(base_type);
        self.module.type_bindings_log.push(TypeBinding {
            name: ta.name.clone(),
            source: alias_type_id,
            target: base_type,
            kind: BindingKind::Alias,
            scope: BindingScope::Module,
        });

        Ok(base_type)
    }

    /// Register a trait and populate its vtable slot information
    ///
    /// This is used for static polymorphism support - when a trait method is
    /// called via dynamic dispatch, we need to know the vtable slot index.
    pub(crate) fn register_trait(&mut self, t: &ast::TraitDef) -> LowerResult<()> {
        let file = self.current_file.clone();
        self.register_trait_in_file(t, file.as_deref())
    }

    pub(super) fn register_trait_in_file(&mut self, t: &ast::TraitDef, file: Option<&std::path::Path>) -> LowerResult<()> {
        self.check_not_builtin_type_name("trait", &t.name, &[])?;
        let mut trait_info = HirTraitInfo::new(t.name.clone());
        trait_info.generic_params = t.generic_params.clone();
        let previous_class_type = self.current_class_type;
        self.current_class_type = Some(TypeId::ANY);

        // Add each method with its vtable slot
        // Methods are assigned slots in declaration order (0-indexed)
        let result = (|| -> LowerResult<()> {
            let mut trait_params = t.generic_params.clone();
            if !trait_params.iter().any(|p| p == "Self") {
                trait_params.push("Self".to_string());
            }
            for method in &t.methods {
                let prev_generics = std::mem::take(&mut self.active_fn_generic_params);
                let mut active = trait_params.clone();
                for gp in &method.generic_params {
                    if !active.contains(gp) {
                        active.push(gp.clone());
                    }
                }
                self.active_fn_generic_params = active;

                // Resolve parameter types (skip self). Unwrap `&mut T` to `T`
                // to match the lowered impl method ABI; otherwise virtual
                // dispatch boxes a scalar `&mut` argument as a tagged pointer.
                let param_types: Vec<TypeId> = method
                    .params
                    .iter()
                    .filter(|p| p.name != "self")
                    .map(|p| {
                        self.resolve_type_opt(&p.ty)
                            .map(|ty| self.borrowed_mut_inner(ty).unwrap_or(ty))
                    })
                    .collect::<LowerResult<Vec<_>>>()?;

                // Resolve return type
                let return_type = self.resolve_type_opt(&method.return_type)?;
                self.active_fn_generic_params = prev_generics;

                let generic_bounds = Self::extract_generic_bounds(&method.where_clause);
                trait_info.add_generic_method(
                    method.name.clone(),
                    param_types,
                    return_type,
                    method.generic_params.clone(),
                    generic_bounds,
                );
            }
            Ok(())
        })();
        self.current_class_type = previous_class_type;
        result?;

        // Store trait info in module
        let owner = Self::flatten_owner_of(t.methods.iter().flat_map(|m| m.attributes.iter().map(|a| a.name.as_str())))
            .or_else(|| file.map(|p| crate::interpreter::normalize_path_key(p).to_string_lossy().into_owned()))
            .unwrap_or_else(|| "<local-module>".to_string());
        self.trait_declared_owners.entry(std::path::PathBuf::from(&owner)).or_default().insert(t.name.clone(), std::sync::Arc::new(crate::hir::HirTraitDeclarationOwner { owner: format!("{}::{}", owner, t.name), source_file: std::path::PathBuf::from(owner), info: trait_info.clone(), declaration: t.clone() }));
        self.module.trait_infos.insert(t.name.clone(), trait_info);

        // Also register the trait name as a type alias to ANY
        // This allows trait names to be used in type positions (return types, parameters)
        // At runtime, trait objects are dynamically dispatched
        self.module.types.register_alias(t.name.clone(), TypeId::ANY);

        Ok(())
    }
}

/// Static unit identity of an expression, for the SPL-UNIT-002 verdict table
/// (same table as `interpreter/expr/ops.rs`). `Unknown` is never checked.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum UnitKind {
    Unit(String),
    Raw,
    Unknown,
}

/// A callable as authored type names: `(param name, type name)` in order
/// (`self` excluded) and the return type name.
pub(crate) type UnitSig = (Vec<(String, Option<String>)>, Option<String>);

/// Outer unit facts saved while a lambda body is lowered.
pub(crate) type UnitScope = Option<(
    std::collections::HashMap<String, Option<String>>,
    std::collections::HashMap<String, String>,
    std::collections::HashMap<String, (Vec<(String, Option<String>)>, UnitKind)>,
)>;

impl Lowerer {
    /// Record `key` (`f` or `Type.m`) for SPL-UNIT-002. Two declarations that
    /// disagree leave an empty signature, so an ambiguous name is never checked.
    pub(crate) fn register_unit_sig(&mut self, key: String, f: &ast::FunctionDef) {
        let sig: UnitSig = (
            f.params
                .iter()
                .filter(|p| p.name != "self")
                .map(|p| (p.name.clone(), p.ty.as_ref().and_then(Self::simple_type_name)))
                .collect(),
            f.return_type.as_ref().and_then(Self::simple_type_name),
        );
        match self.fn_sig_type_names.get(&key) {
            Some(old) if *old != sig => {
                self.fn_sig_type_names.insert(key, (Vec::new(), None));
            }
            _ => {
                self.fn_sig_type_names.insert(key, sig);
            }
        }
    }

    /// Record a struct/class/impl's fields and methods for SPL-UNIT-002.
    /// `fields` is `None` for an `impl` block (methods only).
    pub(crate) fn register_unit_shape(
        &mut self,
        type_name: &str,
        fields: Option<&[ast::Field]>,
        methods: &[ast::FunctionDef],
    ) {
        if let Some(fields) = fields {
            let mut names: Vec<(String, Option<String>)> =
                fields.iter().map(|f| (f.name.clone(), Self::simple_type_name(&f.ty))).collect();
            if self.type_field_type_names.get(type_name).is_some_and(|old| *old != names) {
                names.clear();
            }
            self.type_field_type_names.insert(type_name.to_string(), names);
        }
        for m in methods {
            self.register_unit_sig(format!("{type_name}.{}", m.name), m);
        }
    }

    pub(crate) fn simple_type_name(ty: &ast::Type) -> Option<String> {
        match ty {
            ast::Type::Simple(n) => Some(n.clone()),
            _ => None,
        }
    }

    /// `Some(Some(unit))` for a record unit, `Some(None)` for a raw numeric
    /// scalar type name, `None` for anything else (unchecked).
    pub(crate) fn unit_kind_of_type_name(&self, name: &str) -> Option<Option<String>> {
        if self.record_unit_scalars.contains_key(name) {
            return Some(Some(name.to_string()));
        }
        const RAW: [&str; 13] = [
            "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "int", "float", "usize",
        ];
        RAW.contains(&name).then_some(None)
    }

    fn unit_kind_from_name(&self, name: Option<&String>) -> UnitKind {
        match name.and_then(|n| self.unit_kind_of_type_name(n)) {
            Some(Some(u)) => UnitKind::Unit(u),
            Some(None) => UnitKind::Raw,
            None => UnitKind::Unknown,
        }
    }

    /// Authored type name of an expression where it can be read off the
    /// declarations: a typed local, `p.field`, `p.method()`, `Type.method()`,
    /// a constructor, or a free-function call.
    pub(crate) fn type_name_of_expr(&self, e: &ast::Expr, ctx: &FunctionContext) -> Option<String> {
        use ast::Expr;
        match e {
            Expr::Identifier(n) => match ctx.local_unit_kinds.get(n) {
                Some(Some(u)) => Some(u.clone()),
                Some(None) => None,
                None => ctx.local_type_names.get(n).cloned(),
            },
            Expr::StructInit { name, .. } => Some(name.clone()),
            Expr::FieldAccess { receiver, field } => {
                let owner = self.type_name_of_expr(receiver, ctx)?;
                let fields = self.type_field_type_names.get(&owner)?;
                fields.iter().find(|(f, _)| f == field)?.1.clone()
            }
            Expr::MethodCall { receiver, method, .. } => self.method_unit_sig(receiver, method, ctx)?.1.clone(),
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::Identifier(n) if self.record_unit_scalars.contains_key(n) => Some(n.clone()),
                Expr::Identifier(n) if ctx.lookup(n).is_some() => None,
                Expr::Identifier(n) if self.type_field_type_names.contains_key(n) => Some(n.clone()),
                Expr::Identifier(n) => self.fn_sig_type_names.get(n)?.1.clone(),
                _ => None,
            },
            _ => None,
        }
    }

    /// Signature of `receiver.method(..)`: an instance call on a receiver of
    /// known type, or a static call `Type.method(..)`.
    fn method_unit_sig(&self, receiver: &ast::Expr, method: &str, ctx: &FunctionContext) -> Option<&UnitSig> {
        let owner = self.type_name_of_expr(receiver, ctx).or_else(|| match receiver {
            ast::Expr::Identifier(n) if ctx.lookup(n).is_none() => Some(n.clone()),
            _ => None,
        })?;
        self.fn_sig_type_names.get(&format!("{owner}.{method}"))
    }

    /// Bind a lambda's params for its body: a typed param carries its unit
    /// identity, an untyped one shadows any outer local of the same name.
    pub(crate) fn enter_lambda_unit_scope(&self, params: &[ast::LambdaParam], ctx: &mut FunctionContext) -> UnitScope {
        if self.record_unit_scalars.is_empty() {
            return None;
        }
        let saved = (
            ctx.local_unit_kinds.clone(),
            ctx.local_type_names.clone(),
            ctx.local_lambda_unit_sigs.clone(),
        );
        for p in params {
            let name = p.ty.as_ref().and_then(Self::simple_type_name);
            let kind = name.as_ref().and_then(|n| self.unit_kind_of_type_name(n));
            let type_name = if kind.is_some() { None } else { name };
            ctx.bind_local_unit_facts(&p.name, kind, type_name, None);
        }
        Some(saved)
    }

    pub(crate) fn leave_lambda_unit_scope(saved: UnitScope, ctx: &mut FunctionContext) {
        if let Some((kinds, names, sigs)) = saved {
            ctx.local_unit_kinds = kinds;
            ctx.local_type_names = names;
            ctx.local_lambda_unit_sigs = sigs;
        }
    }

    /// Typed params of a lambda and the unit identity of its body.
    pub(crate) fn lambda_unit_sig(
        &self,
        params: &[ast::LambdaParam],
        body: &ast::Expr,
        ctx: &mut FunctionContext,
    ) -> (Vec<(String, Option<String>)>, UnitKind) {
        let scope = self.enter_lambda_unit_scope(params, ctx);
        let ret = self.unit_kind_of_expr(body, ctx);
        Self::leave_lambda_unit_scope(scope, ctx);
        (
            params
                .iter()
                .map(|p| (p.name.clone(), p.ty.as_ref().and_then(Self::simple_type_name)))
                .collect(),
            ret,
        )
    }

    pub(crate) fn unit_kind_of_expr(&self, e: &ast::Expr, ctx: &FunctionContext) -> UnitKind {
        use ast::{BinOp, Expr};
        if self.record_unit_scalars.is_empty() {
            return UnitKind::Unknown;
        }
        match e {
            Expr::Integer(_) | Expr::Float(_) => UnitKind::Raw,
            Expr::Identifier(n) => match ctx.local_unit_kinds.get(n) {
                Some(Some(u)) => UnitKind::Unit(u.clone()),
                Some(None) => UnitKind::Raw,
                None => UnitKind::Unknown,
            },
            Expr::Unary { op: ast::UnaryOp::Neg, operand } => self.unit_kind_of_expr(operand, ctx),
            Expr::FieldAccess { receiver, field }
                if field == "value" && matches!(self.unit_kind_of_expr(receiver, ctx), UnitKind::Unit(_)) =>
            {
                UnitKind::Raw
            }
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::Identifier(n) if ctx.local_lambda_unit_sigs.contains_key(n) => {
                    ctx.local_lambda_unit_sigs[n].1.clone()
                }
                _ => self.unit_kind_from_name(self.type_name_of_expr(e, ctx).as_ref()),
            },
            Expr::FieldAccess { .. } | Expr::MethodCall { .. } => {
                self.unit_kind_from_name(self.type_name_of_expr(e, ctx).as_ref())
            }
            Expr::Binary { op, left, right } => {
                let (l, r) = (self.unit_kind_of_expr(left, ctx), self.unit_kind_of_expr(right, ctx));
                let cmp = matches!(
                    op,
                    BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq
                );
                match (l, r) {
                    (UnitKind::Unit(a), UnitKind::Unit(b)) if a == b && !cmp => match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mod => UnitKind::Unit(a),
                        BinOp::Mul | BinOp::Div => UnitKind::Raw,
                        _ => UnitKind::Unknown,
                    },
                    (UnitKind::Unit(a), UnitKind::Raw) if matches!(op, BinOp::Mul | BinOp::Div) => UnitKind::Unit(a),
                    (UnitKind::Raw, UnitKind::Unit(b)) if matches!(op, BinOp::Mul) => UnitKind::Unit(b),
                    (UnitKind::Raw, UnitKind::Raw) if !cmp => UnitKind::Raw,
                    _ => UnitKind::Unknown,
                }
            }
            _ => UnitKind::Unknown,
        }
    }

    fn unit_deny(why: String) -> LowerError {
        // The SIMPLE_JIT_STRICT marker keeps the driver from demoting this to
        // the interpreter: the denial is the language rule, not a JIT gap.
        LowerError::Unsupported(format!(
            "SIMPLE_JIT_STRICT: SPL-UNIT-002: {why} is not an approved unit operation; \
             convert explicitly through `.value`, or construct the intended unit"
        ))
    }

    /// SPL-UNIT-002 for a binary operator (mirrors `interpreter/expr/ops.rs`).
    pub(crate) fn check_unit_binary(
        &self,
        op: &ast::BinOp,
        left: &ast::Expr,
        right: &ast::Expr,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        use ast::BinOp;
        let cmp = matches!(
            op,
            BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq
        );
        let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod);
        if !(cmp || arith) || self.record_unit_scalars.is_empty() {
            return Ok(());
        }
        let sym = format!("{op:?}");
        let strict_scalar = cmp || matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mod);
        match (self.unit_kind_of_expr(left, ctx), self.unit_kind_of_expr(right, ctx)) {
            (UnitKind::Unit(l), UnitKind::Unit(r)) if l != r => {
                Err(Self::unit_deny(format!("`{l} {sym} {r}`: distinct units never mix implicitly")))
            }
            (UnitKind::Unit(l), UnitKind::Raw) if strict_scalar => {
                Err(Self::unit_deny(format!("`{l} {sym} <scalar>`")))
            }
            (UnitKind::Raw, UnitKind::Unit(r)) if strict_scalar => {
                Err(Self::unit_deny(format!("`<scalar> {sym} {r}`")))
            }
            _ => Ok(()),
        }
    }

    /// Passing unit A where unit B is declared is denied. Positional arguments
    /// bind by index up to the first named one; named arguments bind by name.
    fn check_unit_args(
        &self,
        callee: &str,
        params: &[(String, Option<String>)],
        named_only: bool,
        args: &[ast::Argument],
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let mut positional = !named_only;
        for (i, arg) in args.iter().enumerate() {
            let slot = match &arg.name {
                Some(n) => {
                    positional = false;
                    params.iter().find(|(p, _)| p == n)
                }
                None if positional => params.get(i),
                None => None,
            };
            let Some((param, Some(want))) = slot else {
                continue;
            };
            self.check_unit_passed(&arg.value, want, &format!("parameter `{param}` of `{callee}`"), ctx)?;
        }
        Ok(())
    }

    fn check_unit_passed(&self, value: &ast::Expr, want: &str, target: &str, ctx: &FunctionContext) -> LowerResult<()> {
        if !self.record_unit_scalars.contains_key(want) {
            return Ok(());
        }
        match self.unit_kind_of_expr(value, ctx) {
            UnitKind::Unit(got) if got != want => Err(Self::unit_deny(format!(
                "passing `{got}` for {target} (expects `{want}`)"
            ))),
            _ => Ok(()),
        }
    }

    /// SPL-UNIT-002 at `callee(..)`: a lambda-bound local, a struct/class
    /// constructor (named field arguments), or a free function.
    pub(crate) fn check_unit_call_args(
        &self,
        callee: &str,
        args: &[ast::Argument],
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        if self.record_unit_scalars.is_empty() {
            return Ok(());
        }
        if let Some((params, _)) = ctx.local_lambda_unit_sigs.get(callee) {
            return self.check_unit_args(callee, params, false, args, ctx);
        }
        if ctx.lookup(callee).is_some() {
            return Ok(());
        }
        if let Some(fields) = self.type_field_type_names.get(callee) {
            return self.check_unit_args(callee, fields, true, args, ctx);
        }
        match self.fn_sig_type_names.get(callee) {
            Some((params, _)) => self.check_unit_args(callee, params, false, args, ctx),
            None => Ok(()),
        }
    }

    /// SPL-UNIT-002 at `receiver.method(..)` / `Type.method(..)`.
    pub(crate) fn check_unit_method_call_args(
        &self,
        receiver: &ast::Expr,
        method: &str,
        args: &[ast::Argument],
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        if self.record_unit_scalars.is_empty() {
            return Ok(());
        }
        match self.method_unit_sig(receiver, method, ctx) {
            Some((params, _)) => self.check_unit_args(method, params, false, args, ctx),
            None => Ok(()),
        }
    }

    /// SPL-UNIT-002 at `Type { field: value }`.
    pub(crate) fn check_unit_field_init(
        &self,
        type_name: &str,
        field: &str,
        value: &ast::Expr,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        if self.record_unit_scalars.is_empty() {
            return Ok(());
        }
        let want = self
            .type_field_type_names
            .get(type_name)
            .and_then(|fields| fields.iter().find(|(f, _)| f == field))
            .and_then(|(_, ty)| ty.as_ref());
        match want {
            Some(want) => self.check_unit_passed(value, want, &format!("field `{field}` of `{type_name}`"), ctx),
            None => Ok(()),
        }
    }
}
