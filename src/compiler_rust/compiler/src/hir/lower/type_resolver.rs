use simple_parser::{ast::ReferenceCapability, Expr, Type};

use super::super::types::*;
use super::error::{LowerError, LowerResult};
use super::lowerer::Lowerer;

impl Lowerer {
    /// Recover a canonical nominal owner from resolver-fed declaration
    /// metadata. A bare spelling is accepted only when the import map proved
    /// it has one owner in the compilation closure.
    pub(super) fn global_struct_key_for_name(&self, name: &str) -> Option<String> {
        if let Some(Some(declaration_path)) = self.struct_decl_files.get(name) {
            if let Some(owners) = self.struct_module_owners.as_ref() {
                if let Some(module_owner) = owners.get(declaration_path).or_else(|| {
                    std::fs::canonicalize(declaration_path)
                        .ok()
                        .and_then(|canonical| owners.get(&canonical))
                }) {
                    return Some(format!("{}__{}", module_owner, name));
                }
            }
        }
        if let Some(owner) = self
            .unique_global_struct_owners
            .as_ref()
            .and_then(|owners| owners.get(name))
        {
            return Some(owner.clone());
        }
        // Plain-name fallback: `global_struct_defs` is keyed by the BARE struct
        // name whenever there is no cross-module owner map (single-module
        // compiles, and every direct `set_global_struct_defs` caller). Without
        // this, `global_struct_key_for_name` returned None for such a map, so
        // `global_struct_fields_for_name` -- and with it every name-based
        // global field/type lookup in `expr/access.rs` -- silently reported
        // "no such struct", collapsing `t.compiler_ctx.handle` to struct 'ANY'
        // and failing the field-type inference. Qualified owners still win, so
        // the multi-module keying is unchanged.
        self.global_struct_defs
            .as_ref()
            .is_some_and(|defs| defs.contains_key(name))
            .then(|| name.to_string())
    }

    pub(super) fn global_struct_fields_for_name(&self, name: &str) -> Option<&Vec<(String, Type)>> {
        let owner = self.global_struct_key_for_name(name)?;
        self.global_struct_defs.as_ref()?.get(&owner)
    }

    fn resolve_self_type(&self) -> LowerResult<TypeId> {
        if let Some(class_ty) = self.current_class_type {
            Ok(class_ty)
        } else if self.lenient_types {
            Ok(TypeId::ANY)
        } else {
            Err(LowerError::UnknownType {
                type_name: "Self".to_string(),
                available_types: vec![],
            })
        }
    }

    pub(super) fn resolve_duplicate_global_field_variant(
        &mut self,
        struct_name: &str,
        field_name: &str,
    ) -> Option<(usize, TypeId)> {
        let field_type = {
            let variants = self.duplicate_global_struct_defs.as_ref()?.get(struct_name)?;
            let mut matches = variants.iter().filter_map(|fields| {
                fields
                    .iter()
                    .enumerate()
                    .find_map(|(idx, (fname, ftype))| (fname == field_name).then(|| (idx, ftype.clone())))
            });
            let first = matches.next()?;
            for m in matches {
                if m.0 != first.0 {
                    return None;
                }
            }
            first
        };
        let (index, field_type) = field_type;
        let field_ty = self.resolve_type(&field_type).unwrap_or(TypeId::ANY);
        Some((index, field_ty))
    }

    pub(super) fn resolve_global_field_info(&mut self, field: &str) -> Option<(usize, TypeId, usize, String)> {
        let mut candidate: Option<(usize, Type, usize, String)> = None;
        let global_defs = self.global_struct_defs.clone()?;
        for (struct_name, fields) in global_defs.iter() {
            for (idx, (field_name, field_type)) in fields.iter().enumerate() {
                if field_name != field {
                    continue;
                }
                let count = fields.len();
                // A receiver-blind lookup may lower a field load only when
                // every candidate has the same slot and type. Choosing the
                // smallest slot avoids an OOB read, but can still read an
                // unrelated in-bounds field from a wider actual receiver.
                if let Some((known_idx, known_type, _, _)) = candidate.as_ref() {
                    if *known_idx != idx || known_type != field_type {
                        return None;
                    }
                } else {
                    candidate = Some((idx, field_type.clone(), count, struct_name.clone()));
                }
            }
        }

        let (idx, field_type, count, struct_name) = candidate?;
        let field_ty = self.resolve_type(&field_type).unwrap_or(TypeId::ANY);
        Some((idx, field_ty, count, struct_name))
    }

    /// Resolve a field without a nominal receiver only when every local
    /// candidate has the same physical slot and static type. `None` means
    /// either no candidate or an ambiguous layout; callers must then fail
    /// closed or use a receiver-aware recovery path.
    fn resolve_unambiguous_local_field_info(
        &self,
        field: &str,
        include_bitfields: bool,
    ) -> Option<(usize, TypeId, usize)> {
        let mut candidate: Option<(usize, TypeId, usize)> = None;
        for (_, hir_ty) in self.module.types.iter() {
            match hir_ty {
                HirType::Struct { fields, .. } => {
                    for (idx, (field_name, field_ty)) in fields.iter().enumerate() {
                        if field_name != field {
                            continue;
                        }
                        let count = fields.len();
                        if let Some((known_idx, known_ty, _)) = candidate {
                            if known_idx != idx || known_ty != *field_ty {
                                return None;
                            }
                        } else {
                            candidate = Some((idx, *field_ty, count));
                        }
                    }
                }
                HirType::Bitfield { fields, .. } if include_bitfields => {
                    for (idx, field_info) in fields.iter().enumerate() {
                        if field_info.name != field {
                            continue;
                        }
                        let count = fields.len();
                        if let Some((known_idx, known_ty, _)) = candidate {
                            if known_idx != idx || known_ty != field_info.ty {
                                return None;
                            }
                        } else {
                            candidate = Some((idx, field_info.ty, count));
                        }
                    }
                }
                _ => {}
            }
        }
        candidate
    }

    pub(super) fn has_local_field_candidate(&self, field: &str, include_bitfields: bool) -> bool {
        self.module.types.iter().any(|(_, hir_ty)| match hir_ty {
            HirType::Struct { fields, .. } => fields.iter().any(|(name, _)| name == field),
            HirType::Bitfield { fields, .. } if include_bitfields => {
                fields.iter().any(|field_info| field_info.name == field)
            }
            _ => false,
        })
    }

    fn has_global_field_candidate(&self, field: &str) -> bool {
        self.global_struct_defs
            .as_ref()
            .is_some_and(|defs| defs.values().any(|fields| fields.iter().any(|(name, _)| name == field)))
    }

    /// Resolve a receiver-blind field only when every local and imported
    /// candidate agrees on the physical slot and field type. Each scope can
    /// be internally unambiguous while still conflicting with the other.
    pub(super) fn resolve_unambiguous_receiver_blind_field_info(
        &mut self,
        field: &str,
        include_bitfields: bool,
    ) -> Option<(usize, TypeId)> {
        if self.blind_field_candidate_has_vtable_header(field) {
            return None;
        }
        let local = self.resolve_unambiguous_local_field_info(field, include_bitfields);
        let global = self.resolve_global_field_info(field);
        let has_local = self.has_local_field_candidate(field, include_bitfields);
        let has_global = self.has_global_field_candidate(field);

        match (local, global) {
            (Some((local_idx, local_ty, _)), Some((global_idx, global_ty, _, _)))
                if local_idx == global_idx && local_ty == global_ty =>
            {
                Some((local_idx, local_ty))
            }
            (Some((idx, ty, _)), None) if !has_global => Some((idx, ty)),
            (None, Some((idx, ty, _, _))) if !has_local => Some((idx, ty)),
            _ => None,
        }
    }

    /// True when a local struct declaring `field` implements a trait.
    ///
    /// Slot agreement is not layout agreement: a trait implementor's instance
    /// starts with an 8-byte vtable pointer, so its field `i` sits at byte
    /// `8 * (i + 1)`. A receiver-blind load has no owner for codegen to key
    /// that shift on (`effective_field_offset` sees `owner_name: None`) and
    /// emitted `8 * i` -- the previous field, silently (`b.width` of a
    /// `CompositorBackend` read its `id`). Such a load must fail closed.
    /// Bug: doc/08_tracking/bug/seed_jit_blind_field_load_ignores_vtable_header_2026-12-01.md
    pub(super) fn blind_field_candidate_has_vtable_header(&self, field: &str) -> bool {
        if self.trait_implementor_names.is_empty() {
            return false;
        }
        self.module.types.iter().any(|(_, hir_ty)| match hir_ty {
            HirType::Struct { name, fields, .. } => {
                self.trait_implementor_names.contains(name) && fields.iter().any(|(field_name, _)| field_name == field)
            }
            _ => false,
        })
    }

    fn instantiate_builtin_generic_enum(&mut self, family: &str, args: &[Type]) -> Option<LowerResult<TypeId>> {
        match (family, args.len()) {
            ("Option", 1) => {
                let inner = match self.resolve_type(&args[0]) {
                    Ok(inner) => inner,
                    Err(err) => return Some(Err(err)),
                };
                Some(Ok(self.module.types.register(HirType::Enum {
                    name: "Option".to_string(),
                    variants: vec![("Some".to_string(), Some(vec![inner])), ("None".to_string(), None)],
                    generic_params: vec!["T".to_string()],
                    is_generic_template: false,
                    type_bindings: std::collections::HashMap::from([("T".to_string(), inner)]),
                })))
            }
            ("Result", 1) | ("Result", 2) => {
                let ok_ty = match self.resolve_type(&args[0]) {
                    Ok(ok_ty) => ok_ty,
                    Err(err) => return Some(Err(err)),
                };
                // Single-argument `Result<T>` (27 owned signatures, e.g.
                // h1_client's `parse_status_line`) leaves the error type
                // unstated: it is dynamic, exactly like the bare `Result`
                // family below. It used to fall through to `_ => ANY`, which
                // erased the Ok payload too, so `val s = f()?; s.field` had an
                // ANY receiver and de-JITted the whole flattened program
                // whenever `field` was spelled by more than one struct.
                let err_ty = if args.len() == 2 {
                    match self.resolve_type(&args[1]) {
                        Ok(err_ty) => err_ty,
                        Err(err) => return Some(Err(err)),
                    }
                } else {
                    TypeId::ANY
                };
                Some(Ok(self.module.types.register(HirType::Enum {
                    name: "Result".to_string(),
                    variants: vec![
                        ("Ok".to_string(), Some(vec![ok_ty])),
                        ("Err".to_string(), Some(vec![err_ty])),
                    ],
                    generic_params: vec!["T".to_string(), "E".to_string()],
                    is_generic_template: false,
                    type_bindings: std::collections::HashMap::from([
                        ("T".to_string(), ok_ty),
                        ("E".to_string(), err_ty),
                    ]),
                })))
            }
            _ => None,
        }
    }

    /// `Bx(v: P(k: 3))` of `class Bx<T>: v: T` is a `Bx<P>`, as after `val b:
    /// Bx<P> = ..`. Only a parameter whose field is given a struct is bound.
    pub(super) fn instantiate_constructed(&mut self, mut built: HirExpr) -> HirExpr {
        let init = match &built.kind {
            HirExprKind::LetIn { body, .. } => body.as_ref(),
            _ => &built,
        };
        let HirExprKind::StructInit { ty, fields: given } = &init.kind else {
            return built;
        };
        let Some(template @ HirType::Struct { fields, generic_params, type_bindings, .. }) = self.module.types.get(*ty) else {
            return built;
        };
        if generic_params.is_empty() || !type_bindings.is_empty() || fields.len() != given.len() {
            return built;
        }
        let Some((_, declared)) = self.struct_field_declared_types.get(ty).and_then(Option::as_ref) else {
            return built;
        };
        let mut bindings = std::collections::HashMap::new();
        for ((name, _), value) in fields.iter().zip(given) {
            let Some(Type::Simple(param)) = declared.get(name) else { continue };
            if !generic_params.contains(param) {
                continue;
            }
            let is_struct = matches!(self.module.types.get(value.ty), Some(HirType::Struct { .. }));
            if !is_struct || bindings.insert(param.clone(), value.ty).is_some_and(|other| other != value.ty) {
                return built;
            }
        }
        if bindings.len() != generic_params.len() {
            return built;
        }
        let mut instance = template.clone();
        if let HirType::Struct { is_generic_template, type_bindings, .. } = &mut instance {
            *is_generic_template = false;
            *type_bindings = bindings;
        }
        let instance = self.module.types.register(instance);
        if let HirExprKind::LetIn { body, .. } = &mut built.kind {
            body.ty = instance;
        }
        built.ty = instance;
        built
    }

    /// `Po<Er>` for `enum Po<T>: Ready(value: T)` and a struct `Er`: a payload
    /// declared `T` is an `Er`, so `p.message` in the match arm has a type. The
    /// same for an enum and for an optional struct: `Po<Result<text, Er>>`. Any
    /// other `T` stays open: its payload is an erased value.
    fn instantiate_user_generic_enum(&mut self, family: TypeId, args: &[Type]) -> LowerResult<Option<TypeId>> {
        let Some(HirType::Enum { name, mut variants, generic_params, .. }) = self.module.types.get(family).cloned() else {
            return Ok(None);
        };
        let Some(declaration) = self.generic_enums.get(&name).cloned() else {
            return Ok(None);
        };
        if generic_params != declaration.generic_params || args.len() != generic_params.len() {
            return Ok(None);
        }
        let mut type_bindings = std::collections::HashMap::new();
        for (param, arg) in generic_params.iter().zip(args) {
            let ty = self.resolve_type(arg)?;
            let object = self.module.types.optional_inner(ty).unwrap_or(ty);
            if matches!(self.module.types.get(object), Some(HirType::Struct { .. } | HirType::Enum { .. })) {
                type_bindings.insert(param.clone(), ty);
            }
        }
        if type_bindings.is_empty() {
            return Ok(None);
        }
        for ((variant, payload), declared) in variants.iter_mut().zip(&declaration.variants) {
            let (Some(slots), Some(fields)) = (payload.as_mut(), declared.fields.as_ref()) else {
                continue;
            };
            if *variant != declared.name || slots.len() != fields.len() {
                return Ok(None);
            }
            for (slot, field) in slots.iter_mut().zip(fields) {
                if let Type::Simple(param) = &field.ty {
                    if let Some(ty) = type_bindings.get(param) {
                        *slot = *ty;
                    }
                }
            }
        }
        Ok(Some(self.module.types.register(HirType::Enum {
            name,
            variants,
            generic_params,
            is_generic_template: false,
            type_bindings,
        })))
    }

    /// Does `ty` name `name`, itself or through the generic aliases it uses?
    pub(super) fn alias_target_names(&self, ty: &Type, name: &str, depth: usize) -> bool {
        let through = |used: &str| {
            used == name
                || self
                    .generic_aliases
                    .get(used)
                    .is_some_and(|alias| depth > 16 || self.alias_target_names(&alias.ty, name, depth + 1))
                || self.type_aliases.get(used).is_some_and(|target| {
                    target != used
                        && (depth > 16 || self.alias_target_names(&Type::Simple(target.clone()), name, depth + 1))
                })
        };
        let within = |inner: &Type| self.alias_target_names(inner, name, depth);
        match ty {
            Type::Simple(used) => through(used),
            Type::Generic { name: used, args } => through(used) || args.iter().any(within),
            Type::Optional(inner) | Type::Pointer { inner, .. } | Type::Capability { inner, .. } => within(inner),
            Type::Array { element, .. } => within(element),
            Type::Tuple(parts) | Type::Union(parts) => parts.iter().any(within),
            Type::Function { params, ret } => params.iter().any(within) || ret.as_deref().is_some_and(within),
            _ => false,
        }
    }

    /// `Result<text, Er>` for `Br<text>` after `type Br<T> = Result<T, Er>`, and
    /// for `type Br<T, E = Er> = Result<T, E>`. `None` when `name` is not an
    /// alias with type parameters or the arguments do not fill them.
    fn expand_generic_alias(&self, name: &str, args: &[Type]) -> Option<Type> {
        let mut name = name;
        for _ in 0..=self.type_aliases.len() {
            if let Some(alias) = self.generic_aliases.get(name) {
                if args.len() > alias.generic_params.len() {
                    return None;
                }
                // The parameters get names no source can spell first, so that a
                // `T` inside an argument is not taken for the alias's own `T`.
                let own = |p: &str| format!("<alias {p}>");
                let rename: std::collections::HashMap<String, Type> = alias
                    .generic_params
                    .iter()
                    .map(|p| (p.name().to_string(), Type::Simple(own(p.name()))))
                    .collect();
                let mut given: std::collections::HashMap<String, Type> = std::collections::HashMap::new();
                for (i, param) in alias.generic_params.iter().enumerate() {
                    let value = match (args.get(i), param) {
                        (Some(arg), _) => arg.clone(),
                        (None, simple_parser::ast::GenericParam::Type { default: Some(ty), .. }) => {
                            Self::expand_declared_aliases(&Self::expand_declared_aliases(ty, &rename, 0), &given, 0)
                        }
                        _ => return None,
                    };
                    given.insert(own(param.name()), value);
                }
                let target = Self::expand_declared_aliases(&alias.ty, &rename, 0);
                return Some(Self::expand_declared_aliases(&target, &given, 0));
            }
            name = self.type_aliases.get(name)?;
        }
        None
    }

    pub(super) fn resolve_type(&mut self, ty: &Type) -> LowerResult<TypeId> {
        match ty {
            Type::Simple(name) => {
                // A registered alias carries the complete target TypeId. Its
                // textual family mapping (e.g. Alias -> Dict) omits generic
                // arguments and must not replace that structural binding.
                if self.type_aliases.contains_key(name) {
                    if let Some(id) = self.module.types.lookup(name) {
                        return Ok(id);
                    }
                }
                let name = self.resolve_type_alias(name).unwrap_or(name);
                // Handle "name?" pattern — some code paths produce Type::Simple("text?")
                // instead of Type::Optional(Type::Simple("text")). Normalize here.
                if let Some(base) = name.strip_suffix('?') {
                    if !base.is_empty() {
                        let inner = Type::Simple(base.to_string());
                        return self.resolve_type(&Type::Optional(Box::new(inner)));
                    }
                }
                // Legacy compiler sources use `has_T` to spell an optional T.
                // Normalize it here so the pure Simple native-build path can
                // lower older annotations without per-module rewrites.
                if let Some(base) = name.strip_prefix("has_") {
                    if !base.is_empty() {
                        let inner = Type::Simple(base.to_string());
                        return self.resolve_type(&Type::Optional(Box::new(inner)));
                    }
                }
                // Handle Self type in class/struct methods
                if name == "Self" {
                    return self.resolve_self_type();
                }
                if let Some(assoc) = name.strip_prefix("Self.") {
                    if let Some(bound_ty) = self.active_self_assoc_types.get(assoc).cloned() {
                        if !matches!(&bound_ty, Type::Simple(s) if s == name) {
                            return self.resolve_type(&bound_ty);
                        }
                    }
                    return Ok(TypeId::ANY);
                }
                if let Some(id) = self.module.types.lookup(name) {
                    return Ok(id);
                }
                if let Some((ns, member)) = name.split_once('.') {
                    if self.active_fn_generic_params.iter().any(|p| p == ns)
                        || self.active_impl_generic_params.iter().any(|p| p == ns)
                        || (ns.len() == 1 && ns.chars().all(|ch| ch.is_ascii_uppercase()))
                    {
                        return Ok(TypeId::ANY);
                    }
                    if let Some((_, ty_id)) = self.resolve_flatten_namespace_type(ns, member) {
                        return Ok(ty_id);
                    }
                }
                if self.active_fn_generic_params.iter().any(|p| p == name)
                    || self.active_impl_generic_params.iter().any(|p| p == name)
                    || (!name.is_empty() && name.chars().all(|ch| ch.is_ascii_digit()))
                {
                    return Ok(TypeId::ANY);
                }
                if name.len() == 1 && name.chars().all(|ch| ch.is_ascii_uppercase()) {
                    return Ok(TypeId::ANY);
                }
                // Fall back to cross-module struct definitions. This handles
                // files that use a struct type by name (e.g. as a parameter
                // annotation) without an explicit `use` statement — common
                // when a module is split across sibling files that share a
                // single top-level main.spl. Registering the struct locally
                // turns ANY-typed receivers into proper struct types so
                // `entry.name` lowers to a FieldGet instead of a method call.
                if let Some(field_specs) = self.global_struct_fields_for_name(name).cloned() {
                    let hir_fields: Vec<(String, TypeId)> = field_specs
                        .iter()
                        .map(|(fname, _ftype)| (fname.clone(), TypeId::ANY))
                        .collect();
                    let struct_ty = HirType::Struct {
                        name: name.to_string(),
                        fields: hir_fields,
                        has_snapshot: false,
                        generic_params: vec![],
                        is_generic_template: false,
                        type_bindings: std::collections::HashMap::new(),
                    };
                    let id = self.module.types.register_named(name.to_string(), struct_ty);
                    return Ok(id);
                }
                // A struct name that exists ONLY with conflicting layouts across the
                // project (build_import_map moves it from struct_defs into the
                // duplicate_struct_defs sidecar) is deliberately ERASED to ANY here:
                // no single field layout is correct, and expr/access.rs resolves
                // field accesses through such a receiver by NAME against the
                // sidecar (try_resolve_global_field_index_by_name). Reporting
                // UnknownType instead rejected every annotation naming it.
                if self
                    .duplicate_global_struct_defs
                    .as_ref()
                    .is_some_and(|defs| defs.contains_key(name))
                {
                    return Ok(TypeId::ANY);
                }
                // Bare type names from inference / cross-module signatures.
                match name {
                    "unit" => return Ok(TypeId::VOID),
                    "list" => {
                        return Ok(self.module.types.register(HirType::Array {
                            element: TypeId::ANY,
                            size: None,
                        }))
                    }
                    "tuple" => return Ok(self.module.types.register(HirType::Tuple(vec![]))),
                    // Bare container names occur in legacy annotations when
                    // generic arguments were omitted. Keep them dynamically
                    // typed, matching the generic Dict/Map fallback below.
                    "Dict" | "Map" | "HashMap" | "dict" | "set" => return Ok(TypeId::ANY),
                    "Option" => {
                        return Ok(self.module.types.register(HirType::Enum {
                            name: "Option".to_string(),
                            variants: vec![
                                ("Some".to_string(), Some(vec![TypeId::ANY])),
                                ("None".to_string(), None),
                            ],
                            generic_params: vec!["T".to_string()],
                            is_generic_template: false,
                            type_bindings: std::collections::HashMap::from([("T".to_string(), TypeId::ANY)]),
                        }))
                    }
                    "Result" => {
                        return Ok(self.module.types.register(HirType::Enum {
                            name: "Result".to_string(),
                            variants: vec![
                                ("Ok".to_string(), Some(vec![TypeId::ANY])),
                                ("Err".to_string(), Some(vec![TypeId::ANY])),
                            ],
                            generic_params: vec!["T".to_string(), "E".to_string()],
                            is_generic_template: false,
                            type_bindings: std::collections::HashMap::from([
                                ("T".to_string(), TypeId::ANY),
                                ("E".to_string(), TypeId::ANY),
                            ]),
                        }))
                    }
                    "usize" | "isize" => return Ok(TypeId::I64),
                    // BUG-U128-64BIT: neither engine has a 128-bit integer.
                    // The interpreter's `Value::Int` is an `i64`; the JIT/MIR
                    // value model is a tagged `i64` and
                    // `codegen::instr::units::clif_int_type_for_bits` saturates
                    // at `types::I64`. `u128`/`i128` annotations were therefore
                    // ALREADY silently 64-bit under the interpreter, while HIR
                    // lowering rejected them outright with
                    // `Unknown type: u128` — which demoted every module that
                    // merely mentions the spelling (all of `crypto.ed25519`,
                    // and anything importing it) to interpreter-only, making
                    // an engine A/B impossible.
                    //
                    // Resolving to `TypeId::I64` (NOT `U64`) is the
                    // semantics-preserving choice: `>>` dispatches sshr/ushr on
                    // LHS signedness (codegen/instr/core.rs `BinOp::ShiftRight`),
                    // so `I64` keeps the JIT's arithmetic shift byte-identical
                    // to the interpreter's `i64 >>`. Picking `U64` would make
                    // the JIT emit `ushr` and silently diverge from the
                    // interpreter on high-bit-set limbs.
                    //
                    // This does NOT make `u128` wide: values above 2^63-1 wrap,
                    // on both engines, exactly as they already did. Genuine
                    // 128-bit arithmetic needs a real `TypeId::I128` plus an
                    // interpreter value variant; see the bug doc.
                    "u128" | "i128" => return Ok(TypeId::I64),
                    _ => {}
                }
                if self.lenient_types {
                    // In lenient mode, treat unknown types as ANY to allow compilation to proceed
                    return Ok(TypeId::ANY);
                }
                let available_types = self.module.types.all_type_names();
                Err(LowerError::UnknownType {
                    type_name: name.to_string(),
                    available_types,
                })
            }
            Type::Pointer { kind, inner } => {
                let inner_id = self.resolve_type(inner)?;
                let ptr_kind: PointerKind = (*kind).into();
                // Determine capability based on pointer kind
                let capability = match ptr_kind {
                    PointerKind::Unique => ReferenceCapability::Isolated, // Sole owner
                    PointerKind::BorrowMut | PointerKind::RawMut => ReferenceCapability::Exclusive, // Mutable
                    _ => ReferenceCapability::Shared,                     // Shared, Borrow, Weak, Handle, RawConst
                };
                let ptr_type = HirType::Pointer {
                    kind: ptr_kind,
                    capability,
                    inner: inner_id,
                };
                Ok(self.module.types.register(ptr_type))
            }
            Type::Tuple(types) => {
                // `()` is the UNIT type, not a zero-element tuple. The parser
                // produces `Type::Tuple(vec![])` for it (parser_types.rs:756),
                // and registering that as `HirType::Tuple([])` handed back a
                // TypeId that is not `TypeId::VOID` — so a `-> ()` function's
                // `Return(None)` failed the `return_type == TypeId::VOID` test
                // in codegen/instr/body.rs and fell into the fail-fast trap arm,
                // emitting `ud2` with NO `ret` at all. In-guest on SimpleOS that
                // is a live fault, not a diagnostic: the mcp component row died
                // at `DispatchRegistry.register` (`me register(...) -> ():`),
                // x86_64 serial `FAULT @ 0x0000000008005e61`, which objdump maps
                // exactly to that function's terminating `ud2`.
                //
                // TypeId::VOID is the codebase's own stated home for this — see
                // type_system.rs:93 ("Use TypeId::VOID for empty/unit types"),
                // and the resolver already maps the bare name `unit` to VOID at
                // line 234. This makes the `()` spelling agree with it.
                if types.is_empty() {
                    return Ok(TypeId::VOID);
                }
                let mut type_ids = Vec::new();
                for t in types {
                    type_ids.push(self.resolve_type(t)?);
                }
                Ok(self.module.types.register(HirType::Tuple(type_ids)))
            }
            Type::LabeledTuple(fields) => {
                let mut hir_fields = Vec::new();
                for field in fields {
                    hir_fields.push((field.label.clone(), self.resolve_type(&field.ty)?));
                }
                Ok(self.module.types.register(HirType::LabeledTuple(hir_fields)))
            }
            Type::Array { element, size } => {
                let elem_id = self.resolve_type(element)?;
                let size_val = size.as_ref().and_then(|e| {
                    if let Expr::Integer(n) = e.as_ref() {
                        Some(*n as usize)
                    } else {
                        None
                    }
                });
                Ok(self.module.types.register(HirType::Array {
                    element: elem_id,
                    size: size_val,
                }))
            }
            Type::Simd { lanes, element } => {
                let elem_id = self.resolve_type(element)?;
                Ok(self.module.types.register(HirType::Simd {
                    lanes: *lanes,
                    element: elem_id,
                }))
            }
            Type::Function { params, ret } => {
                let mut param_ids = Vec::new();
                let mut borrowed = Vec::with_capacity(params.len());
                for p in params {
                    param_ids.push(self.signature_param_type(Some(p)));
                    borrowed.push(Self::borrowed_param_of_type(p, &[]));
                }
                let ret_id = if let Some(r) = ret {
                    self.resolve_type(r)?
                } else {
                    TypeId::VOID
                };
                let fn_ty = self.module.types.register(HirType::Function {
                    params: param_ids,
                    ret: ret_id,
                });
                if borrowed.iter().any(Option::is_some) {
                    self.fn_type_borrowed_params.insert(fn_ty, borrowed);
                }
                Ok(fn_ty)
            }
            Type::Optional(inner) => {
                let inner_id = self.resolve_type(inner)?;
                Ok(self.module.types.register_optional(inner_id))
            }
            Type::SelfType => self.resolve_self_type(),
            Type::Union(types) => {
                let mut variant_ids = Vec::new();
                for t in types {
                    variant_ids.push(self.resolve_type(t)?);
                }
                Ok(self.module.types.register(HirType::Union { variants: variant_ids }))
            }
            Type::UnitWithRepr {
                name,
                repr,
                constraints,
            } => {
                // Determine the underlying repr type
                let (bits, signedness, is_float, repr_id) = if let Some(r) = repr {
                    let signedness = if r.signed {
                        Signedness::Signed
                    } else {
                        Signedness::Unsigned
                    };
                    let repr_type = if r.is_float {
                        HirType::Float { bits: r.bits }
                    } else {
                        HirType::Int {
                            bits: r.bits,
                            signedness,
                        }
                    };
                    let repr_id = self.module.types.register(repr_type);
                    (r.bits, signedness, r.is_float, repr_id)
                } else {
                    // Default to i64 if no repr specified
                    (64, Signedness::Signed, false, TypeId::I64)
                };

                let hir_constraints = HirUnitConstraints {
                    range: constraints.range,
                    overflow: constraints.overflow.into(),
                };

                Ok(self.module.types.register(HirType::UnitType {
                    name: name.clone(),
                    repr: repr_id,
                    bits,
                    signedness,
                    is_float,
                    constraints: hir_constraints,
                }))
            }
            Type::Capability { capability, inner } => {
                // Resolve the inner type first
                let inner_id = self.resolve_type(inner)?;
                let is_optional_inner = self.module.types.optional_inner(inner_id).is_some();

                // Get the inner HIR type to check if it's already a pointer
                if let Some(inner_hir) = self.module.types.get(inner_id) {
                    match inner_hir {
                        HirType::Pointer {
                            kind,
                            capability: _,
                            inner: ptr_inner,
                        } => {
                            let kind = *kind;
                            let ptr_inner = *ptr_inner;
                            if is_optional_inner
                                && kind == PointerKind::Shared
                                && *capability == ReferenceCapability::Shared
                            {
                                return Ok(self.module.types.register_optional(ptr_inner));
                            }
                            // Inner is already a pointer, update its capability
                            let ptr_type = HirType::Pointer {
                                kind,
                                capability: *capability,
                                inner: ptr_inner,
                            };
                            Ok(self.module.types.register(ptr_type))
                        }
                        _ => {
                            // Inner is not a pointer, wrap it in a reference with the capability
                            // Use Borrow for shared, BorrowMut for exclusive/isolated
                            let kind = if capability.allows_mutation() {
                                PointerKind::BorrowMut
                            } else {
                                PointerKind::Borrow
                            };
                            let ptr_type = HirType::Pointer {
                                kind,
                                capability: *capability,
                                inner: inner_id,
                            };
                            Ok(self.module.types.register(ptr_type))
                        }
                    }
                } else {
                    // Cannot get inner type, error
                    Err(LowerError::UnknownType {
                        type_name: format!("capability inner type {:?}", inner),
                        available_types: self.module.types.all_type_names(),
                    })
                }
            }
            Type::Generic { name, args } => {
                if let Some(target) = self.expand_generic_alias(name, args) {
                    return self.resolve_type(&target);
                }
                let family_name = self.resolve_type_alias(name).unwrap_or(name).to_string();
                if let Some(family_ty) = self.module.types.lookup(&family_name) {
                    let family_type = self.module.types.get(family_ty).cloned();
                    let family_name = match &family_type {
                        Some(HirType::Enum { name, .. }) => Some(name.clone()),
                        _ => None,
                    };
                    if let Some(family) = family_name {
                        if let Some(instantiated) = self.instantiate_builtin_generic_enum(&family, args) {
                            return instantiated;
                        }
                    }
                    if let Some(instance) = self.instantiate_user_generic_enum(family_ty, args)? {
                        return Ok(instance);
                    }
                    if let Some(HirType::Struct {
                        name,
                        fields,
                        has_snapshot,
                        generic_params,
                        is_generic_template: _,
                        ..
                    }) = family_type
                    {
                        let mut type_bindings = std::collections::HashMap::new();
                        let mut const_bindings = std::collections::HashMap::new();
                        for (param, arg) in generic_params.iter().zip(args.iter()) {
                            if let Type::Simple(arg_str) = arg {
                                if let Ok(const_val) = arg_str.parse::<i64>() {
                                    const_bindings.insert(param.clone(), const_val);
                                    type_bindings.insert(param.clone(), TypeId::I64);
                                    continue;
                                }
                            }
                            type_bindings.insert(param.clone(), self.resolve_type(arg)?);
                        }
                        let struct_id = self.module.types.register(HirType::Struct {
                            name,
                            fields,
                            has_snapshot,
                            generic_params,
                            is_generic_template: false,
                            type_bindings,
                        });
                        if !const_bindings.is_empty() {
                            self.module.types.record_const_generic_bindings(struct_id, const_bindings);
                        }
                        return Ok(struct_id);
                    }
                }
                // Handle common generic types used in stdlib
                match family_name.as_str() {
                    // Dict<K, V> - dictionary type. Runtime representation is
                    // identical to Any (boxed RuntimeValue), but we thread the
                    // key/value types so that element reads (`d[k]`,
                    // `d.values()`) resolve field access against the real
                    // value struct instead of the global most-fields-wins
                    // ANY resolver (task #104).
                    "Dict" | "Map" | "HashMap" if args.len() == 2 => {
                        let key = self.resolve_type(&args[0])?;
                        let value = self.resolve_type(&args[1])?;
                        Ok(self.module.types.register(HirType::Dict { key, value }))
                    }
                    "Dict" | "Map" | "HashMap" => Ok(TypeId::ANY),
                    // Option<T> - preserve enum identity so builtin methods and
                    // payload extraction stay on the Option family.
                    "Option" if args.len() == 1 => self
                        .instantiate_builtin_generic_enum("Option", args)
                        .expect("Option arity checked above"),
                    // Result<T, E> - preserve enum identity so `expr?` and
                    // result helpers do not fall through to unrelated unwrap families.
                    "Result" if args.len() == 1 || args.len() == 2 => self
                        .instantiate_builtin_generic_enum("Result", args)
                        .expect("Result arity checked above"),
                    // List<T> / list<T> - same as array. Lowercase `list` must
                    // resolve identically: the bare-name fallback above already
                    // maps bare `list` to Array, and stdlib sources spell the
                    // generic lowercase almost everywhere. Leaving lowercase
                    // `list<T>` on the `_ => ANY` fallthrough erased every
                    // list-typed local/field/param to ANY at HIR, which made
                    // `self.entries + [item]` degrade to a native integer add
                    // (codegen/instr BinOp) instead of rt_array_concat -- the
                    // me-method store then wrote a garbage handle and the next
                    // element read trapped in-guest on riscv64 freestanding
                    // (doc/08_tracking/bug/riscv64_freestanding_me_method_invocation_traps_2026-08-31.md).
                    "List" | "list" if args.len() == 1 => {
                        let elem = self.resolve_type(&args[0])?;
                        Ok(self.module.types.register(HirType::Array {
                            element: elem,
                            size: None,
                        }))
                    }
                    // Set<T> without a registered Set struct falls back to
                    // Any. Registered generic structs preserve their named
                    // receiver above so native method dispatch can qualify
                    // Set.insert vs Map.insert.
                    "Set" => Ok(TypeId::ANY),
                    // Other generic types - treat as Any (dynamically typed)
                    _ => Ok(TypeId::ANY),
                }
            }
            Type::DynTrait(_) => Ok(TypeId::ANY),
            _ => {
                if self.lenient_types {
                    Ok(TypeId::ANY)
                } else {
                    Err(LowerError::Unsupported(format!("{:?}", ty)))
                }
            }
        }
    }

    pub(super) fn resolve_type_opt(&mut self, ty: &Option<Type>) -> LowerResult<TypeId> {
        match ty {
            Some(t) => self.resolve_type(t),
            None => Ok(TypeId::VOID),
        }
    }

    /// The type a function's signature gives a parameter. `p: &mut T` is a `T`,
    /// as in the lowered function; ANY stands for a type that does not resolve.
    pub(in crate::hir::lower) fn signature_param_type(&mut self, declared: Option<&Type>) -> TypeId {
        let ty = declared.and_then(|t| self.resolve_type(t).ok()).unwrap_or(TypeId::ANY);
        self.borrowed_mut_inner(ty).unwrap_or(ty)
    }

    /// `T` of a `&mut T` type.
    pub(in crate::hir::lower) fn borrowed_mut_inner(&self, ty: TypeId) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Pointer {
                kind: PointerKind::BorrowMut,
                capability: ReferenceCapability::Exclusive,
                inner,
            }) => Some(*inner),
            _ => None,
        }
    }

    pub(super) fn get_deref_type(&self, ptr_ty: TypeId) -> LowerResult<TypeId> {
        // Handle built-in ANY type
        if ptr_ty == TypeId::ANY {
            return Ok(TypeId::ANY);
        }
        if let Some(hir_ty) = self.module.types.get(ptr_ty) {
            match hir_ty {
                HirType::Pointer { inner, .. } => Ok(*inner),
                _ => {
                    if self.lenient_types {
                        Ok(TypeId::ANY)
                    } else {
                        Err(LowerError::CannotInferDerefType(format!("{:?}", hir_ty)))
                    }
                }
            }
        } else if self.lenient_types {
            Ok(TypeId::ANY)
        } else {
            Err(LowerError::CannotInferDerefType(format!("TypeId({:?})", ptr_ty)))
        }
    }

    /// Return a human-readable type name for error diagnostics.
    ///
    /// Avoids leaking Rust Debug-formatted internal types (e.g.
    /// `Array { element: TypeId(12), size: None }`) into user-facing error
    /// messages.  Named types (Struct, Enum, Bitfield, UnitType) return their
    /// source-level name; structural types return a compact description.
    fn hir_type_display_name(ty: &HirType) -> String {
        match ty {
            HirType::Struct { name, .. } => name.clone(),
            HirType::Enum { name, .. } => name.clone(),
            HirType::Bitfield { name, .. } => name.clone(),
            HirType::UnitType { name, .. } => name.clone(),
            HirType::Array { .. } => "Array".to_string(),
            HirType::Simd { lanes, .. } => format!("Simd<{}>", lanes),
            HirType::Tuple(elems) => format!("Tuple({})", elems.len()),
            HirType::LabeledTuple(fields) => format!("LabeledTuple({})", fields.len()),
            HirType::Dict { .. } => "Dict".to_string(),
            HirType::Pointer { .. } => "Pointer".to_string(),
            HirType::Function { .. } => "Function".to_string(),
            HirType::Union { .. } => "Union".to_string(),
            HirType::Promise { .. } => "Promise".to_string(),
            HirType::Void => "Void".to_string(),
            HirType::Bool => "Bool".to_string(),
            HirType::Any => "Any".to_string(),
            HirType::Char => "Char".to_string(),
            HirType::Int { bits, signedness } => {
                let prefix = match signedness {
                    Signedness::Signed => "i",
                    Signedness::Unsigned => "u",
                };
                format!("{}{}", prefix, bits)
            }
            HirType::Float { bits } => format!("f{}", bits),
            HirType::String => "String".to_string(),
            HirType::Nil => "Nil".to_string(),
            HirType::Mixin { name, .. } => name.clone(),
            HirType::ExternClass { name, .. } => name.clone(),
            HirType::Unknown => "Unknown".to_string(),
        }
    }

    pub(super) fn get_field_info(&mut self, struct_ty: TypeId, field: &str) -> LowerResult<(usize, TypeId)> {
        // Handle built-in ANY type - search all known structs for the field.
        //
        // An erased receiver has no nominal layout. A receiver-blind field
        // load is valid only when all candidates agree on both slot and type;
        // otherwise it must fail closed rather than read a wrong in-bounds
        // slot. This closes the Stage 2 field-offset corruption class.
        if struct_ty == TypeId::ANY {
            if let Some((idx, ty)) = self.resolve_unambiguous_receiver_blind_field_info(field, false) {
                if crate::hir::lower::trace_field_get_enabled() {
                    let fpath = self
                        .current_file
                        .as_ref()
                        .and_then(|p| p.file_name())
                        .and_then(|n| n.to_str())
                        .unwrap_or("unknown");
                    eprintln!("[FIELD-TRACE] ANY/{field} -> UNAMBIGUOUS idx={idx} in {fpath}");
                }
                return Ok((idx, ty));
            }
            return Err(LowerError::CannotInferFieldType {
                struct_name: "ANY".to_string(),
                field: field.to_string(),
                available_fields: vec![],
            });
        }

        if let Some(hir_ty) = self.module.types.get(struct_ty).cloned() {
            match hir_ty {
                // Any type may use receiver-blind lookup only for an
                // unambiguous local field layout.
                HirType::Any => {
                    if let Some((idx, ty)) = self.resolve_unambiguous_receiver_blind_field_info(field, false) {
                        if crate::hir::lower::trace_field_get_enabled() {
                            let fpath = self
                                .current_file
                                .as_ref()
                                .and_then(|p| p.file_name())
                                .and_then(|n| n.to_str())
                                .unwrap_or("unknown");
                            eprintln!("[FIELD-TRACE] AnyTy/{field} -> UNAMBIGUOUS idx={idx} in {fpath}");
                        }
                        return Ok((idx, ty));
                    }
                    Err(LowerError::CannotInferFieldType {
                        struct_name: "Any".to_string(),
                        field: field.to_string(),
                        available_fields: vec![],
                    })
                }
                HirType::Struct { name, fields, .. } => {
                    for (idx, (field_name, field_ty)) in fields.iter().enumerate() {
                        if field_name == field {
                            if *field_ty == TypeId::ANY {
                                if let Some((_global_idx, global_field_ty)) =
                                    self.try_resolve_global_field_for_struct(&name, field)
                                {
                                    return Ok((idx, global_field_ty));
                                }
                            }
                            return Ok((idx, *field_ty));
                        }
                    }
                    // Field not in local definition — try global/duplicate
                    // struct defs. Handles same-name structs from different
                    // modules where the locally-registered definition has
                    // different fields than the one actually in scope.
                    if let Some((global_idx, global_field_ty)) = self.try_resolve_global_field_for_struct(&name, field)
                    {
                        if crate::hir::lower::trace_field_get_enabled() {
                            let fpath = self
                                .current_file
                                .as_ref()
                                .and_then(|p| p.file_name())
                                .and_then(|n| n.to_str())
                                .unwrap_or("unknown");
                            eprintln!("[FT2] S-GLOBAL/{field} struct={name} idx={global_idx} in {fpath}");
                        }
                        return Ok((global_idx, global_field_ty));
                    }
                    if let Some((variant_idx, variant_field_ty)) =
                        self.try_resolve_registered_same_name_field_variant(&name, field)
                    {
                        if crate::hir::lower::trace_field_get_enabled() {
                            let fpath = self
                                .current_file
                                .as_ref()
                                .and_then(|p| p.file_name())
                                .and_then(|n| n.to_str())
                                .unwrap_or("unknown");
                            eprintln!("[FT2] S-SAMENAME/{field} struct={name} idx={variant_idx} in {fpath}");
                        }
                        return Ok((variant_idx, variant_field_ty));
                    }
                    // Language leniency, mirroring the HirType::Any branch
                    // above: the self-hosted reference compiler and the
                    // interpreter accept a field access on a nominal struct
                    // that does not declare the field when the field
                    // resolves globally UNAMBIGUOUSLY (observed live in the
                    // full-bootstrap closure: CompileOptions.target_opt_ctx
                    // sets, SymbolId.name / Template.name reads in
                    // debug-identity helpers, where the local registry view
                    // of the struct is incomplete). The Any branch already
                    // carries this risk class for dynamic receivers;
                    // globally-unresolvable fields (pure typos) still fail
                    // closed below.
                    if !self.is_ambiguous_global_field(field) {
                        if let Some((idx, field_ty, _count, _sname)) = self.resolve_global_field_info(field) {
                            if crate::hir::lower::trace_field_get_enabled() {
                                let fpath = self
                                    .current_file
                                    .as_ref()
                                    .and_then(|p| p.file_name())
                                    .and_then(|n| n.to_str())
                                    .unwrap_or("unknown");
                                eprintln!("[FT2] S-RECEIVER-BLIND/{field} struct={name} idx={idx} in {fpath}");
                            }
                            return Ok((idx, field_ty));
                        }
                    }
                    // An ambiguous spelling cannot supply a physical offset
                    // for this nominal receiver. In particular, a missing
                    // Template layout must not make type_params (slot 1) or
                    // body (slot 3) read name (slot 0). Fall through to the
                    // nominal error until the declaring layout is available.
                    // A nominal receiver is authoritative.  If `name` does not
                    // declare `field` in any same-name definition, borrowing a
                    // slot from an unrelated struct fabricates a field and can
                    // emit the wrong offset.  Receiver-blind lookup belongs only
                    // to the explicit dynamic (`Any`) branches above and to the
                    // unambiguous-global leniency immediately above.
                    let available_fields = fields.iter().map(|(name, _)| name.clone()).collect();
                    Err(LowerError::CannotInferFieldType {
                        struct_name: name,
                        field: field.to_string(),
                        available_fields,
                    })
                }
                HirType::Bitfield { name, fields, .. } => {
                    for (idx, field_info) in fields.iter().enumerate() {
                        if field_info.name == field {
                            return Ok((idx, field_info.ty));
                        }
                    }
                    let available_fields = fields.iter().map(|f| f.name.clone()).collect();
                    Err(LowerError::CannotInferFieldType {
                        struct_name: name,
                        field: field.to_string(),
                        available_fields,
                    })
                }
                HirType::Pointer { inner, .. } => self.get_field_info(inner, field),
                // Enum types - field access returns ANY (dynamic variant access)
                HirType::Enum { .. } => Ok((0, TypeId::ANY)),
                // Tuple types — numeric field access (.0, .1, ...)
                HirType::Tuple(element_types) => {
                    if let Ok(idx) = field.parse::<usize>() {
                        let elem_ty = element_types.get(idx).copied().unwrap_or(TypeId::ANY);
                        Ok((idx, elem_ty))
                    } else if self.lenient_types {
                        Ok((0, TypeId::ANY))
                    } else {
                        Err(LowerError::CannotInferFieldType {
                            struct_name: "Tuple".to_string(),
                            field: field.to_string(),
                            available_fields: (0..element_types.len()).map(|i| i.to_string()).collect(),
                        })
                    }
                }
                HirType::LabeledTuple(fields) => {
                    if let Ok(idx) = field.parse::<usize>() {
                        let elem_ty = fields.get(idx).map(|(_, ty)| *ty).unwrap_or(TypeId::ANY);
                        Ok((idx, elem_ty))
                    } else if let Some((idx, (_, field_ty))) =
                        fields.iter().enumerate().find(|(_, (name, _))| name == field)
                    {
                        Ok((idx, *field_ty))
                    } else if self.lenient_types {
                        Ok((0, TypeId::ANY))
                    } else {
                        Err(LowerError::CannotInferFieldType {
                            struct_name: "Tuple".to_string(),
                            field: field.to_string(),
                            available_fields: fields.iter().map(|(name, _)| name.clone()).collect(),
                        })
                    }
                }
                _ => {
                    if let Some((idx, owner_field_ty)) = self.try_resolve_current_owner_field(field) {
                        return Ok((idx, owner_field_ty));
                    }
                    // Same receiver-blind veto as the ANY and named-struct
                    // branches above: this arm is reached for VOID/Pointer
                    // receivers, i.e. exactly when a cross-module dependency
                    // failed to load, so guessing "the largest struct that
                    // declares this name" is guessing with no receiver
                    // information at all.
                    if let Some((idx, field_ty)) = self.resolve_unambiguous_receiver_blind_field_info(field, false) {
                        return Ok((idx, field_ty));
                    }
                    // For VOID, Pointer, or other non-struct types (often caused by
                    // cross-module imports where field types resolve to VOID because
                    // the dependency wasn't loaded yet), search known structs for
                    // a matching field name — same heuristic as the ANY case.
                    if self.lenient_types {
                        // An unresolved receiver has no layout proof. Reuse
                        // the same unambiguous-slot rule as TypeId::ANY.
                        if let Some((idx, ty)) = self.resolve_unambiguous_receiver_blind_field_info(field, true) {
                            return Ok((idx, ty));
                        }
                    }
                    Err(LowerError::CannotInferFieldType {
                        struct_name: Self::hir_type_display_name(&hir_ty),
                        field: field.to_string(),
                        available_fields: vec![],
                    })
                }
            }
        } else {
            Err(LowerError::CannotInferFieldType {
                struct_name: format!("unresolved(#{})", struct_ty.0),
                field: field.to_string(),
                available_fields: vec![],
            })
        }
    }

    fn try_resolve_registered_same_name_field_variant(
        &self,
        struct_name: &str,
        field_name: &str,
    ) -> Option<(usize, TypeId)> {
        let mut found: Option<(usize, TypeId)> = None;
        for (_, hir_ty) in self.module.types.iter() {
            let HirType::Struct { name, fields, .. } = hir_ty else {
                continue;
            };
            if name != struct_name {
                continue;
            }
            let Some((idx, field_ty)) = fields
                .iter()
                .enumerate()
                .find_map(|(idx, (fname, fty))| (fname == field_name).then_some((idx, *fty)))
            else {
                continue;
            };
            if let Some((existing_idx, existing_ty)) = found {
                if existing_idx != idx || existing_ty != field_ty {
                    return None;
                }
            } else {
                found = Some((idx, field_ty));
            }
        }
        found
    }

    fn try_resolve_current_owner_field(&mut self, field_name: &str) -> Option<(usize, TypeId)> {
        let owner = self
            .current_function_name
            .as_ref()
            .and_then(|name| name.split_once('.').map(|(owner, _)| owner.to_string()))?;
        if let Some(found) = self.try_resolve_global_field_for_struct(&owner, field_name) {
            return Some(found);
        }
        if let Some(found) = self.try_resolve_registered_same_name_field_variant(&owner, field_name) {
            return Some(found);
        }
        for (_, hir_ty) in self.module.types.iter() {
            let HirType::Struct { name, fields, .. } = hir_ty else {
                continue;
            };
            if name != &owner {
                continue;
            }
            if let Some((idx, field_ty)) = fields
                .iter()
                .enumerate()
                .find_map(|(idx, (fname, fty))| (fname == field_name).then_some((idx, *fty)))
            {
                return Some((idx, field_ty));
            }
        }
        None
    }

    fn try_resolve_global_field_for_struct(&mut self, struct_name: &str, field_name: &str) -> Option<(usize, TypeId)> {
        let (field_index, field_type_spec) =
            self.global_struct_fields_for_name(struct_name)
                .and_then(|fields| {
                    fields
                        .iter()
                        .enumerate()
                        .find_map(|(idx, (fname, ftype))| (fname == field_name).then_some((idx, ftype.clone())))
                })
                .or_else(|| {
                    // The nominal owner's layout lacks this field. When several
                    // modules declare same-named structs, the locally-registered
                    // definition is not necessarily the receiver's own (e.g. three
                    // `GlyphBitmap` classes; only spl_fonts' has `gbm_*` fields).
                    // Fall back to the duplicate-variant consensus scan: it
                    // resolves only when every variant that declares the field
                    // agrees on its index, and stays ambiguous (None) otherwise.
                    // Erroring here is strictly worse — it drops the whole module
                    // to the interpreter for a field exactly one variant owns.
                    self.duplicate_global_struct_defs
                        .as_ref()
                        .and_then(|defs| defs.get(struct_name))
                        .and_then(|variants| {
                            let mut matches = variants.iter().filter_map(|fields| {
                                fields.iter().enumerate().find_map(|(idx, (fname, ftype))| {
                                    (fname == field_name).then_some((idx, ftype.clone()))
                                })
                            });
                            let first = matches.next()?;
                            for m in matches {
                                if m.0 != first.0 {
                                    return None;
                                }
                            }
                            Some(first)
                        })
                })?;

        let field_ty = self.resolve_type(&field_type_spec).unwrap_or(TypeId::ANY);
        Some((field_index, field_ty))
    }

    pub(super) fn get_index_element_type(&self, arr_ty: TypeId) -> LowerResult<TypeId> {
        // Handle built-in ANY type directly
        if arr_ty == TypeId::ANY {
            return Ok(TypeId::ANY); // Indexing into Any returns Any
        }

        // Handle built-in String type (indexing into string returns string/char)
        if arr_ty == TypeId::STRING {
            return Ok(TypeId::STRING); // String indexing returns a single-char string
        }

        if let Some(hir_ty) = self.module.types.get(arr_ty) {
            match hir_ty {
                HirType::Array { element, .. } => Ok(*element),
                HirType::Simd { element, .. } => Ok(*element),
                // A bare `tuple` annotation (`fn f() -> tuple:`) lowers to a
                // Tuple with NO element types, so there is nothing to infer
                // from — indexing it is dynamic, exactly like `HirType::Any`
                // below, which is what the interpreter already does. Erroring
                // here instead made every `-> tuple` helper uncompilable in
                // native codegen (ml_kem `kpke_keygen_params`, ml_dsa
                // `power2round_poly`).
                HirType::Tuple(types) => Ok(types.first().copied().unwrap_or(TypeId::ANY)),
                HirType::LabeledTuple(fields) => Ok(fields.first().map(|(_, ty)| *ty).unwrap_or(TypeId::ANY)),
                HirType::Pointer { inner, .. } => self.get_index_element_type(*inner),
                // String type - indexing returns a single-char string
                HirType::String => Ok(TypeId::STRING),
                // Dict<K, V> - indexing `d[k]` returns the value type V so
                // field access on the retrieved value resolves against the
                // real struct layout (task #104).
                HirType::Dict { value, .. } => Ok(*value),
                // Any type (Dict, generic containers) - indexing returns Any
                HirType::Any => Ok(TypeId::ANY),
                // Struct type - dynamic indexing (like dict["key"]) returns Any
                HirType::Struct { .. } => Ok(TypeId::ANY),
                // Enum type - indexing is dynamic
                HirType::Enum { .. } => Ok(TypeId::ANY),
                _ => {
                    if self.lenient_types {
                        Ok(TypeId::ANY)
                    } else {
                        Err(LowerError::CannotInferIndexType(format!("{:?}", hir_ty)))
                    }
                }
            }
        } else if self.lenient_types {
            Ok(TypeId::ANY)
        } else {
            Err(LowerError::CannotInferIndexType(format!("TypeId({:?})", arr_ty)))
        }
    }
}

#[cfg(test)]
mod nominal_field_slot_tests {
    use super::*;

    fn incomplete_template() -> (Lowerer, TypeId) {
        let mut lowerer = Lowerer::new();
        let template = lowerer.module.types.register_named(
            "Template".to_string(),
            HirType::Struct {
                name: "Template".to_string(),
                fields: vec![],
                has_snapshot: false,
                generic_params: vec![],
                is_generic_template: false,
                type_bindings: std::collections::HashMap::new(),
            },
        );
        lowerer.set_ambiguous_field_names(std::sync::Arc::new(
            ["type_params".to_string(), "body".to_string()]
                .into_iter()
                .collect(),
        ));
        (lowerer, template)
    }

    #[test]
    fn incomplete_ambiguous_nominal_never_guesses_slot_zero() {
        let (mut lowerer, template) = incomplete_template();
        for field_name in ["type_params", "body"] {
            assert!(matches!(
                lowerer.get_field_info(template, field_name),
                Err(LowerError::CannotInferFieldType { struct_name, field, .. })
                    if struct_name == "Template" && field == field_name
            ));
        }
    }

    #[test]
    fn known_template_owner_recovers_nonzero_field_slots() {
        let (mut lowerer, template) = incomplete_template();
        let fields = ["name", "type_params", "kind", "body", "constraints"]
            .into_iter()
            .map(|name| (name.to_string(), Type::Simple("text".to_string())))
            .collect();
        lowerer.set_global_struct_defs(std::sync::Arc::new(
            [("linker__Template".to_string(), fields)].into_iter().collect(),
        ));
        lowerer.set_unique_global_struct_owners(std::sync::Arc::new(
            [("Template".to_string(), "linker__Template".to_string())]
                .into_iter()
                .collect(),
        ));
        assert_eq!(lowerer.get_field_info(template, "type_params").unwrap().0, 1);
        assert_eq!(lowerer.get_field_info(template, "body").unwrap().0, 3);
    }

    #[test]
    fn resolve_type_resolves_unique_qualified_global_struct_owner() {
        let mut lowerer = Lowerer::new();
        lowerer.set_lenient_types(true);
        let fields = vec![
            ("hash".to_string(), Type::Simple("u64".to_string())),
            ("backend_kind".to_string(), Type::Simple("u8".to_string())),
            ("opt_level".to_string(), Type::Simple("u8".to_string())),
        ];
        lowerer.set_global_struct_defs(std::sync::Arc::new(
            [(
                "compiler__driver__cache__compile_options_hash__CompileOptionsHash".to_string(),
                fields,
            )]
            .into_iter()
            .collect(),
        ));
        lowerer.set_unique_global_struct_owners(std::sync::Arc::new(
            [(
                "CompileOptionsHash".to_string(),
                "compiler__driver__cache__compile_options_hash__CompileOptionsHash".to_string(),
            )]
            .into_iter()
            .collect(),
        ));
        lowerer.set_ambiguous_field_names(std::sync::Arc::new(
            ["backend_kind".to_string()].into_iter().collect(),
        ));

        let ty = lowerer
            .resolve_type(&Type::Simple("CompileOptionsHash".to_string()))
            .expect("unique global struct should resolve");
        assert_ne!(ty, TypeId::ANY);
        assert_eq!(lowerer.get_field_info(ty, "backend_kind").unwrap(), (1, TypeId::U8));
    }

    #[test]
    fn resolve_type_erases_duplicate_global_struct_to_any() {
        let mut lowerer = Lowerer::new();
        lowerer.set_lenient_types(true);
        let fields_a = vec![("id".to_string(), Type::Simple("i64".to_string()))];
        let fields_b = vec![
            ("id".to_string(), Type::Simple("i64".to_string())),
            ("name".to_string(), Type::Simple("text".to_string())),
        ];
        lowerer.set_global_struct_defs(std::sync::Arc::new(
            [
                ("mod_a__Dup".to_string(), fields_a.clone()),
                ("mod_b__Dup".to_string(), fields_b.clone()),
            ]
            .into_iter()
            .collect(),
        ));
        lowerer.set_duplicate_global_struct_defs(std::sync::Arc::new(
            [("Dup".to_string(), vec![fields_a, fields_b])].into_iter().collect(),
        ));

        let ty = lowerer
            .resolve_type(&Type::Simple("Dup".to_string()))
            .expect("duplicate struct should erase cleanly");
        assert_eq!(ty, TypeId::ANY);
    }

    #[test]
    fn lower_module_resolves_ambiguous_field_on_globally_typed_return_and_try() {
        let source = "\
fn validated_smf_load(bytes: [u8]) -> Result<u8, text>:
    val current_hash = smf_expected_compile_options_hash()?
    val stored_hash = compile_options_hash_from_bytes(bytes)
    Ok(current_hash.backend_kind + stored_hash.backend_kind)
";
        let ast = simple_parser::Parser::new(source).parse().expect("parse");
        let mut lowerer = Lowerer::new();
        lowerer.set_lenient_types(true);

        let owner = "compiler__driver__cache__compile_options_hash__CompileOptionsHash".to_string();
        let fields = vec![
            ("hash".to_string(), Type::Simple("u64".to_string())),
            ("backend_kind".to_string(), Type::Simple("u8".to_string())),
            ("opt_level".to_string(), Type::Simple("u8".to_string())),
        ];
        lowerer.set_global_struct_defs(std::sync::Arc::new([(owner.clone(), fields)].into_iter().collect()));
        lowerer.set_unique_global_struct_owners(std::sync::Arc::new(
            [("CompileOptionsHash".to_string(), owner)].into_iter().collect(),
        ));
        lowerer.set_ambiguous_field_names(std::sync::Arc::new(
            ["backend_kind".to_string()].into_iter().collect(),
        ));

        let result_ty = Type::Generic {
            name: "Result".to_string(),
            args: vec![
                Type::Simple("CompileOptionsHash".to_string()),
                Type::Simple("text".to_string()),
            ],
        };
        let fn_from_bytes = "compiler__driver__cache__compile_options_hash__compile_options_hash_from_bytes";
        let fn_expected = "compiler__driver__driver_api_compile_single__smf_expected_compile_options_hash";
        lowerer.set_global_fn_return_types(std::sync::Arc::new(
            [
                (
                    fn_from_bytes.to_string(),
                    Type::Simple("CompileOptionsHash".to_string()),
                ),
                (fn_expected.to_string(), result_ty),
            ]
            .into_iter()
            .collect(),
        ));
        lowerer.set_qualified_import_functions(std::sync::Arc::new(
            [
                (
                    "compile_options_hash_from_bytes".to_string(),
                    fn_from_bytes.to_string(),
                ),
                (
                    "smf_expected_compile_options_hash".to_string(),
                    fn_expected.to_string(),
                ),
            ]
            .into_iter()
            .collect(),
        ));

        let hir = lowerer
            .lower_module(&ast)
            .expect("ambiguous field on globally typed return/? value must lower");
        let f = hir
            .functions
            .iter()
            .find(|f| f.name == "validated_smf_load")
            .expect("function present");
        let debug_str = format!("{:?}", f.body);
        assert!(
            debug_str.contains("FieldAccess") && debug_str.contains("field_index: 1"),
            "expected FieldAccess at slot 1 for backend_kind, got: {debug_str}"
        );
    }
}
