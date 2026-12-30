// Core type checking for AST nodes
//
// This module handles:
// - Trait implementation registration and coherence checking
// - Item registration (first pass)
// - Node type checking (second pass)
// - Pattern binding

/// Local (bound) name of a `__simple_flatten_import_binding__=` marker const.
///
/// Encoder: `simple_compiler::pipeline::module_loader::import_binding_marker_name`;
/// canonical full decoder: `simple_compiler::interpreter_state::decode_import_binding_marker`.
/// Neither is reachable from here -- `simple-compiler` depends on this crate, not
/// the other way round -- so this reads only the one field it needs, in the same
/// `<len>:<value>` framing. Keep the framing in sync with the encoder; a format
/// change makes this return `None`, which restores the previous (broken but not
/// wrong) behaviour rather than binding a wrong name.
fn flatten_import_binding_local_name(marker: &str) -> Option<&str> {
    let mut raw = marker.strip_prefix("__simple_flatten_import_binding__=")?;
    let mut field = || -> Option<&str> {
        let colon = raw.find(':')?;
        let len = raw[..colon].parse::<usize>().ok()?;
        let rest = &raw[colon + 1..];
        if len > rest.len() || !rest.is_char_boundary(len) {
            return None;
        }
        let (value, tail) = rest.split_at(len);
        raw = tail;
        Some(value)
    };
    let _importer = field()?;
    let local = field()?;
    // `*` is the glob marker, which binds no name.
    (local != "*").then_some(local)
}


impl TypeChecker {
    fn register_import_aliases(&mut self, target: &simple_parser::ast::ImportTarget) {
        use simple_parser::ast::ImportTarget;

        match target {
            ImportTarget::Aliased { alias, .. } => {
                let ty = self.fresh_var();
                self.env.insert(alias.clone(), ty);
            }
            ImportTarget::Group(targets) => {
                for target in targets {
                    self.register_import_aliases(target);
                }
            }
            ImportTarget::Single(_) | ImportTarget::Glob => {}
        }
    }

    fn register_trait_impl(&mut self, impl_block: &ImplBlock) -> Result<(), TypeError> {
        let is_default = impl_block.attributes.iter().any(|attr| attr.name == "default");

        let Some(trait_name) = &impl_block.trait_name else {
            if is_default {
                return Err(TypeError::Other("#[default] is only valid on trait impls".to_string()));
            }
            return Ok(());
        };

        let is_blanket = match &impl_block.target_type {
            AstType::Simple(name) => impl_block.generic_params.iter().any(|p| p == name),
            _ => false,
        };

        if is_default && !is_blanket {
            return Err(TypeError::Other(format!(
                "#[default] impl for trait `{}` must be a blanket impl (impl[T] Trait for T)",
                trait_name
            )));
        }

        let target_key = match &impl_block.target_type {
            AstType::Simple(name) => name.clone(),
            AstType::Generic { name, .. } => name.clone(),
            _ => "unknown".to_string(),
        };

        let registry = self.trait_impls.entry(trait_name.clone()).or_default();

        if is_blanket {
            if registry.blanket_impl {
                return Err(TypeError::Other(format!(
                    "duplicate blanket impl for trait `{}`",
                    trait_name
                )));
            }
            if !is_default && (!registry.specific_impls.is_empty() || registry.default_blanket_impl) {
                return Err(TypeError::Other(format!(
                    "overlapping impls for trait `{}`: blanket impl conflicts with existing impls",
                    trait_name
                )));
            }
            registry.blanket_impl = true;
            registry.default_blanket_impl = is_default;
            return Ok(());
        }

        if registry.specific_impls.contains(&target_key) {
            return Err(TypeError::Other(format!(
                "duplicate impl for trait `{}` and type `{}`",
                trait_name, target_key
            )));
        }

        if registry.blanket_impl && !registry.default_blanket_impl {
            return Err(TypeError::Other(format!(
                "overlapping impls for trait `{}`: specific impl for `{}` conflicts with blanket impl",
                trait_name, target_key
            )));
        }

        registry.specific_impls.insert(target_key);
        Ok(())
    }

    /// Helper to check match arms (pattern binding, guard, and body statements)
    fn check_match_arms(&mut self, arms: &[simple_parser::ast::MatchArm]) -> Result<(), TypeError> {
        for arm in arms {
            self.bind_pattern(&arm.pattern);
            if let Some(guard) = &arm.guard {
                let _ = self.infer_expr(guard)?;
            }
            self.check_block_with_macro_rules(&arm.body)?;
        }
        Ok(())
    }

    pub fn check_items(&mut self, items: &[Node]) -> Result<(), TypeError> {
        self.collect_ownership_decls(items);
        // Register built-in functions
        let range_ty = self.fresh_var();
        self.env.insert("range".to_string(), range_ty);
        let print_ty = self.fresh_var();
        self.env.insert("print".to_string(), print_ty);
        let len_ty = self.fresh_var();
        self.env.insert("len".to_string(), len_ty);
        let send_ty = self.fresh_var();
        self.env.insert("send".to_string(), send_ty);
        let recv_ty = self.fresh_var();
        self.env.insert("recv".to_string(), recv_ty);
        let reply_ty = self.fresh_var();
        self.env.insert("reply".to_string(), reply_ty);
        let join_ty = self.fresh_var();
        self.env.insert("join".to_string(), join_ty);
        let spawn_ty = self.fresh_var();
        self.env.insert("spawn".to_string(), spawn_ty);
        let spawn_isolated_ty = self.fresh_var();
        self.env.insert("spawn_isolated".to_string(), spawn_isolated_ty);
        // ThreadPool constructor
        let threadpool_ty = self.fresh_var();
        self.env.insert("ThreadPool".to_string(), threadpool_ty);
        // Option type constructors
        let some_ty = self.fresh_var();
        self.env.insert("Some".to_string(), some_ty);
        let none_ty = self.fresh_var();
        self.env.insert("None".to_string(), none_ty);
        // Result type constructors
        let ok_ty = self.fresh_var();
        self.env.insert("Ok".to_string(), ok_ty);
        let err_ty = self.fresh_var();
        self.env.insert("Err".to_string(), err_ty);

        // The builtin enum TYPE names, so the QUALIFIED construction form
        // (`Result.Ok(x)`, `Option.Some(y)`) resolves as well as the bare
        // constructor form bound just above.
        //
        // A source-declared `enum E` is bound below by the `Node::Enum` arm as
        // a fresh var, which is what makes `E.A(1)` check. `Option` and
        // `Result` have no such declaration in a normal compilation unit --
        // only their VARIANT constructors were ever bound -- so the receiver
        // `Result` fell through to `checker_infer.rs`'s `Expr::Identifier` arm
        // and aborted the whole unit with
        // `Undefined("undefined identifier: Result")` before HIR lowering ran.
        // The interpreter lane synthesizes real `enum Option` / `enum Result`
        // declarations (see `interpreter_eval.rs`) and so never hit this; that
        // lane split is why the qualified form is used ~1.7k times across the
        // tree yet blocked every baremetal `cstart.spl` entry point under AOT.
        //
        // Bound before the declaration pass so a real source-level `enum
        // Result` (e.g. `lib/std/src/core/result.spl`) in the unit overwrites
        // this binding rather than being shadowed by it.
        let option_ty = self.fresh_var();
        self.env.insert("Option".to_string(), option_ty);
        let result_ty = self.fresh_var();
        self.env.insert("Result".to_string(), result_ty);

        // First pass: register all function, class, struct, const, static names
        for item in items {
            match item {
                Node::Function(func) => {
                    let ty = self.fresh_var();
                    self.env.insert(func.name.clone(), ty);
                }
                Node::Class(class) => {
                    let ty = self.fresh_var();
                    self.env.insert(class.name.clone(), ty);
                }
                Node::Struct(s) => {
                    let ty = self.fresh_var();
                    self.env.insert(s.name.clone(), ty);
                }
                Node::Enum(e) => {
                    let ty = self.fresh_var();
                    self.env.insert(e.name.clone(), ty);
                }
                Node::Trait(t) => {
                    // Register trait as a type for now
                    let ty = self.fresh_var();
                    self.env.insert(t.name.clone(), ty);
                }
                Node::Const(c) => {
                    let ty = self.fresh_var();
                    self.env.insert(c.name.clone(), ty);
                    // A flattened selective-import alias binds a name that has
                    // no declaration of its own anywhere in the merged unit.
                    //
                    // The ENTRY module's `use m.{f as g}` survives flattening as
                    // a real `UseStmt`, so `register_import_aliases` above binds
                    // `g`. An IMPORTED module's `use` does NOT survive: the
                    // flattener replaces it with this marker const, and nothing
                    // here bound the alias -- so `g` was reported as
                    // `undefined identifier` and the AOT `compile --native` lane
                    // aborted the whole unit before HIR lowering ever ran (the
                    // JIT lane does not gate on this check, which is why the
                    // same program only failed under AOT).
                    //
                    // Bind it exactly as `register_import_aliases` binds the
                    // entry-module form: a fresh var, refined by use.
                    if let Some(local) = flatten_import_binding_local_name(&c.name) {
                        let ty = self.fresh_var();
                        self.env.insert(local.to_string(), ty);
                    }
                }
                Node::Static(s) => {
                    let ty = self.fresh_var();
                    self.env.insert(s.name.clone(), ty);
                }
                Node::Extern(ext) => {
                    let ty = self.fresh_var();
                    self.env.insert(ext.name.clone(), ty);
                }
                Node::ExternClass(ec) => {
                    // Register extern class as a type (SFFI object type)
                    let ty = self.fresh_var();
                    self.env.insert(ec.name.clone(), ty);
                }
                Node::Macro(m) => {
                    // Register macro as a special type (macros are compile-time)
                    let ty = self.fresh_var();
                    self.env.insert(m.name.clone(), ty);
                    self.macros.insert(m.name.clone(), m.clone());
                }
                Node::Actor(a) => {
                    // Register actor as a type
                    let ty = self.fresh_var();
                    self.env.insert(a.name.clone(), ty);
                }
                Node::Mixin(mixin) => {
                    // Register mixin as a type (Feature #2200)
                    let ty = self.fresh_var();
                    self.env.insert(mixin.name.clone(), ty);
                }
                Node::TypeAlias(t) => {
                    // Register type alias
                    let ty = self.fresh_var();
                    self.env.insert(t.name.clone(), ty);
                }
                Node::Unit(u) => {
                    // Register unit type
                    let ty = self.fresh_var();
                    self.env.insert(u.name.clone(), ty);
                }
                Node::UnitFamily(uf) => {
                    // Register unit family type
                    let ty = self.fresh_var();
                    self.env.insert(uf.name.clone(), ty);
                }
                Node::CompoundUnit(cu) => {
                    // Register compound unit type
                    let ty = self.fresh_var();
                    self.env.insert(cu.name.clone(), ty);
                }
                Node::HandlePool(hp) => {
                    // Register handle pool for type (no new type introduced)
                    // The pool manages handles to the type specified in type_name
                    let ty = self.fresh_var();
                    self.env.insert(format!("__handle_pool_{}", hp.type_name), ty);
                }
                Node::Bitfield(bf) => {
                    self.register_bitfield_def(bf);
                }
                Node::Impl(_) => {
                    // Impl blocks don't introduce new names
                }
                Node::Let(let_stmt) => {
                    // Module-level `val`/`var` must be visible to EVERY
                    // top-level item, not just the ones that follow it in
                    // source order. Functions/classes are pre-registered
                    // above precisely so they can forward-reference each
                    // other; a module-level binding that is only bound when
                    // the second pass walks past it makes resolution depend
                    // on item order, so any function checked before the
                    // declaration reports "undefined identifier". That order
                    // is not stable once modules are merged (e.g. the
                    // `native-build --entry-closure` lane), which made this
                    // surface as an intermittent, initializer-shape-looking
                    // failure. Pre-bind the names here; the second pass still
                    // runs and refines each type from the initializer.
                    let type_annotation = match &let_stmt.pattern {
                        Pattern::Typed { ty, .. } => Some(ty),
                        _ => let_stmt.ty.as_ref(),
                    };
                    self.bind_pattern(&let_stmt.pattern);
                    if let Some(ast_ty) = type_annotation {
                        if let Some(name) = self.pattern_root_name(&let_stmt.pattern).map(str::to_string) {
                            let expected_ty = self.ast_type_to_type(ast_ty);
                            self.env.insert(name, expected_ty);
                        }
                    }
                }
                Node::Assignment(_)
                | Node::Return(_)
                | Node::If(_)
                | Node::Match(_)
                | Node::For(_)
                | Node::While(_)
                | Node::Loop(_)
                | Node::Break(_)
                | Node::Continue(_)
                | Node::Assert(_)
                | Node::Assume(_)
                | Node::Admit(_)
                | Node::ProofHint(_)
                | Node::Calc(_)
                | Node::Context(_)
                | Node::With(_)
                | Node::Expression(_)
                | Node::Pass(_)
                | Node::Skip(_)
                | Node::Guard(_)
                | Node::Defer(_)
                | Node::ErrDefer(_)
                | Node::ClassAlias(_)
                | Node::FunctionAlias(_) => {
                    // Statement nodes at module level are checked in second pass
                }
                Node::UseStmt(use_stmt) => {
                    self.register_import_aliases(&use_stmt.target);
                }
                Node::MultiUse(multi_use) => {
                    for (_, target) in &multi_use.imports {
                        self.register_import_aliases(target);
                    }
                }
                Node::CommonUseStmt(use_stmt) => {
                    self.register_import_aliases(&use_stmt.target);
                }
                Node::ExportUseStmt(use_stmt) => {
                    self.register_import_aliases(&use_stmt.target);
                }
                // Other module system nodes are parsed but not type-checked here.
                Node::ModDecl(_)
                | Node::StructuredExportStmt(_)
                | Node::AutoImportStmt(_)
                | Node::RequiresCapabilities(_)
                | Node::FriendDecl(_)
                | Node::InternalExportDecl(_)
                | Node::LayerDecl(_)
                | Node::LeanBlock(_) => {
                    // Module system nodes and embedded lean blocks don't introduce type bindings directly
                }
                // AOP nodes (declarative configuration, not type bindings)
                Node::AopAdvice(_)
                | Node::DiBinding(_)
                | Node::InjectGraph(_)
                | Node::SecurityPolicy(_)
                | Node::SecurityGate(_)
                | Node::SandboxPolicy(_)
                | Node::CapabilityPolicy(_)
                | Node::UiPolicy(_)
                | Node::ArchitectureRule(_)
                | Node::MockDecl(_) => {
                    // AOP nodes are declarative and don't introduce type bindings
                }
                Node::InterfaceBinding(binding) => {
                    // Register interface binding for static polymorphism
                    // bind Logger = ConsoleLogger means Logger -> ConsoleLogger (static dispatch)
                    let impl_type = self.ast_type_to_type(&binding.impl_type);
                    self.interface_bindings
                        .insert(binding.interface_name.clone(), impl_type);
                }
                Node::LiteralFunction(_) => {
                    // Literal functions don't introduce new type bindings
                    // They register suffix → type mappings at runtime
                }
                Node::InlineAsm(_) => {
                    // Inline assembly doesn't introduce type bindings
                }
                Node::Newtype(nt) => {
                    // Register newtype wrapper as a type
                    let ty = self.fresh_var();
                    self.env.insert(nt.name.clone(), ty);
                }
                Node::Extend(_) => {
                    // Extension methods don't introduce new type names
                }
                Node::DomainBlock(d) => {
                    // Register domain block (schema/style/ui/music/bim/city/cad/rtl) as a type
                    let ty = self.fresh_var();
                    self.env.insert(d.name.clone(), ty);
                }
            }
        }
        // Second pass: check all nodes in order, enforcing macro definition order
        for item in items {
            if let Node::Macro(m) = item {
                self.available_macros.insert(m.name.clone());
            }
            self.check_node(item)?;
        }
        Ok(())
    }

    fn check_node(&mut self, node: &Node) -> Result<(), TypeError> {
        match node {
            Node::Let(let_stmt) => {
                if let Some(expr) = &let_stmt.value {
                    let inferred_ty = self.infer_expr(expr)?;

                    // Extract type annotation from Pattern::Typed or let_stmt.ty
                    let type_annotation = match &let_stmt.pattern {
                        Pattern::Typed { ty, .. } => Some(ty),
                        _ => let_stmt.ty.as_ref(),
                    };

                    // If there's a type annotation, check for ConstKeySet validation
                    if let Some(ast_ty) = type_annotation {
                        let expected_ty = self.ast_type_to_type(ast_ty);
                        // Validate dict keys against ConstKeySet if applicable
                        self.validate_dict_const_keys(expr, &expected_ty)?;
                        // Check dyn Trait coercion: if target is dyn Trait, verify source implements trait
                        if let Type::DynTrait(ref trait_name) = expected_ty {
                            let source_type_name = match &inferred_ty {
                                Type::Named(name) => Some(name.clone()),
                                _ => None,
                            };
                            if let Some(ref src_name) = source_type_name {
                                let implements = self
                                    .trait_impls
                                    .get(trait_name)
                                    .is_some_and(|r| r.specific_impls.contains(src_name) || r.blanket_impl);
                                if !implements {
                                    return Err(TypeError::Other(format!(
                                        "type `{}` does not implement trait `{}` (required for dyn coercion)",
                                        src_name, trait_name
                                    )));
                                }
                            }
                        }
                        self.check_ownership_flow(&inferred_ty, &expected_ty, "binding")?;
                        // Unify inferred type with expected type
                        let _ = self.unify(&inferred_ty, &expected_ty);
                    }

                    // Bind all identifiers in the pattern
                    self.bind_pattern(&let_stmt.pattern);
                    // Strict no-GC: the binding carries its pointer kind (declared,
                    // else inferred) so later uses are checked against it.
                    if self.nogc_strict {
                        if let Some(name) = self.pattern_root_name(&let_stmt.pattern).map(str::to_string) {
                            let bound = match type_annotation {
                                Some(ast_ty) => self.ast_type_to_type(ast_ty),
                                None => inferred_ty.clone(),
                            };
                            self.env.insert(name, bound);
                        }
                    }
                } else {
                    // Uninitialized declaration (`var name: [T; N]` with no
                    // initializer): still bind the pattern so later uses do
                    // not report "undefined identifier". The annotated type,
                    // if any, is applied via unification below.
                    self.bind_pattern(&let_stmt.pattern);
                    let type_annotation = match &let_stmt.pattern {
                        Pattern::Typed { ty, .. } => Some(ty),
                        _ => let_stmt.ty.as_ref(),
                    };
                    if let Some(ast_ty) = type_annotation {
                        if let Some(name) = self.pattern_root_name(&let_stmt.pattern).map(str::to_string) {
                            let expected_ty = self.ast_type_to_type(ast_ty);
                            self.env.insert(name, expected_ty);
                        }
                    }
                }
                Ok(())
            }
            Node::Const(const_stmt) => {
                let ty = self.infer_expr(&const_stmt.value)?;
                self.env.insert(const_stmt.name.clone(), ty);
                Ok(())
            }
            Node::Static(static_stmt) => {
                let ty = self.infer_expr(&static_stmt.value)?;
                self.env.insert(static_stmt.name.clone(), ty);
                Ok(())
            }
            Node::Extern(ext) => {
                // The parser emits `Node::Extern` for `extern fn` declarations
                // wherever they appear -- including INSIDE a function body
                // (kernel loader files declare their arch externs inside
                // `@cfg(<arch>)` bodies; see bug doc
                // seed_cfg_strip_kernel_closure_undefined_externs). Without
                // this arm a body-local declaration fell into the `_ => Ok(())`
                // wildcard, so the very next call to the extern aborted the
                // whole unit with `Undefined("undefined identifier: <name>")`.
                // Bind it exactly like the top-level registration pass. The
                // `contains_key` guard keeps the first-pass registration for
                // module-level externs (this arm also runs for top-level items
                // in the second pass), so only genuinely body-local names are
                // newly bound here.
                if !self.env.contains_key(&ext.name) {
                    let ty = self.fresh_var();
                    self.env.insert(ext.name.clone(), ty);
                }
                Ok(())
            }
            Node::Assignment(assign) => {
                let ty = self.infer_expr(&assign.value)?;
                // Python-like: assignment can create new variables
                if let Expr::Identifier(name) = &assign.target {
                    if self.nogc_strict {
                        if let Some(declared) = self.env.get(name).cloned() {
                            self.check_ownership_flow(&ty, &declared, "assignment")?;
                            // A strict binding keeps its declared kind.
                            if self.contains_sigil(&declared) {
                                return Ok(());
                            }
                        }
                    }
                    self.env.insert(name.clone(), ty);
                }
                Ok(())
            }
            Node::Function(func) => {
                // Register the function name in current scope (for nested functions)
                let func_ty = self.fresh_var();
                self.env.insert(func.name.clone(), func_ty.clone());

                let old_env = self.env.clone();
                for param in &func.params {
                    // Use type annotation if present, otherwise create fresh var
                    let ty = if let Some(ref ast_ty) = param.ty {
                        self.ast_type_to_type(ast_ty)
                    } else {
                        self.fresh_var()
                    };
                    self.env.insert(param.name.clone(), ty);
                }
                let declared_ret = if self.nogc_strict {
                    func.return_type.as_ref().map(|t| self.ast_type_to_type(t))
                } else {
                    None
                };
                let old_ret = std::mem::replace(&mut self.current_ret, declared_ret.clone());
                let mut body_result = self.check_block_with_macro_rules(&func.body);
                if body_result.is_ok() {
                    if let (Some(expected), Some(Node::Expression(tail))) = (&declared_ret, func.body.statements.last()) {
                        // Trailing-expression (implicit) return.
                        body_result = self
                            .infer_expr(tail)
                            .and_then(|found| self.check_ownership_flow(&found, expected, "return value"));
                    }
                }
                self.current_ret = old_ret;
                body_result?;
                self.env = old_env;
                // Re-add function name after restoring env (it was added before saving old_env)
                self.env.insert(func.name.clone(), func_ty);
                Ok(())
            }
            Node::Return(ret) => {
                if let Some(expr) = &ret.value {
                    let found = self.infer_expr(expr)?;
                    if let Some(expected) = self.current_ret.clone() {
                        self.check_ownership_flow(&found, &expected, "return value")?;
                    }
                }
                Ok(())
            }
            Node::Expression(expr) => {
                let _ = self.infer_expr(expr)?;
                Ok(())
            }
            Node::If(if_stmt) => {
                let _ = self.infer_expr(&if_stmt.condition)?;
                // Handle if let pattern binding
                if let Some(pattern) = &if_stmt.let_pattern {
                    self.bind_pattern(pattern);
                }
                self.check_block_with_macro_rules(&if_stmt.then_block)?;
                for (elif_pattern, cond, block) in &if_stmt.elif_branches {
                    let _ = self.infer_expr(cond)?;
                    if let Some(pattern) = elif_pattern {
                        self.bind_pattern(pattern);
                    }
                    self.check_block_with_macro_rules(block)?;
                }
                if let Some(block) = &if_stmt.else_block {
                    self.check_block_with_macro_rules(block)?;
                }
                Ok(())
            }
            Node::While(while_stmt) => {
                let _ = self.infer_expr(&while_stmt.condition)?;
                // Handle while let pattern binding
                if let Some(pattern) = &while_stmt.let_pattern {
                    self.bind_pattern(pattern);
                }
                self.check_block_with_macro_rules(&while_stmt.body)?;
                Ok(())
            }
            Node::For(for_stmt) => {
                let _ = self.infer_expr(&for_stmt.iterable)?;
                // Bind all identifiers in the pattern (handles tuple, array, struct, etc.)
                self.bind_pattern(&for_stmt.pattern);
                self.check_block_with_macro_rules(&for_stmt.body)?;
                Ok(())
            }
            Node::Loop(loop_stmt) => {
                self.check_block_with_macro_rules(&loop_stmt.body)?;
                Ok(())
            }
            Node::Context(ctx_stmt) => {
                // Check the context expression
                let _ = self.infer_expr(&ctx_stmt.context)?;
                // Check body statements - note: in context blocks, unknown methods
                // are dispatched to the context object, so we allow more flexibility
                for stmt in &ctx_stmt.body.statements {
                    // Be lenient with type checking inside context blocks
                    let _ = self.check_node(stmt);
                }
                Ok(())
            }
            Node::Match(match_stmt) => {
                let _ = self.infer_expr(&match_stmt.subject)?;
                self.check_match_arms(&match_stmt.arms)?;
                Ok(())
            }
            Node::Trait(trait_def) => {
                // Check all trait methods
                for method in &trait_def.methods {
                    let old_env = self.env.clone();
                    // Add self to environment for trait methods
                    let self_ty = self.fresh_var();
                    self.env.insert("self".to_string(), self_ty);
                    for param in &method.params {
                        if param.name != "self" {
                            let ty = self.fresh_var();
                            self.env.insert(param.name.clone(), ty);
                        }
                    }
                    self.check_block_with_macro_rules(&method.body)?;
                    self.env = old_env;
                }
                Ok(())
            }
            Node::Impl(impl_block) => {
                self.register_trait_impl(impl_block)?;
                // Check all impl methods
                for method in &impl_block.methods {
                    let old_env = self.env.clone();
                    // Add self to environment
                    let self_ty = self.fresh_var();
                    self.env.insert("self".to_string(), self_ty);
                    for param in &method.params {
                        if param.name != "self" {
                            let ty = self.fresh_var();
                            self.env.insert(param.name.clone(), ty);
                        }
                    }
                    self.check_block_with_macro_rules(&method.body)?;
                    self.env = old_env;
                }
                Ok(())
            }
            Node::Mixin(mixin) => {
                // Store mixin metadata for composition (Feature #2200)
                // Convert fields from AST to Type
                let fields: Vec<(String, Type)> = mixin
                    .fields
                    .iter()
                    .map(|f| (f.name.clone(), self.ast_type_to_type(&f.ty)))
                    .collect();

                // Convert methods to FunctionType
                let methods: Vec<(String, FunctionType)> = mixin
                    .methods
                    .iter()
                    .map(|m| {
                        let params: Vec<Type> = m
                            .params
                            .iter()
                            .filter_map(|p| p.ty.as_ref().map(|t| self.ast_type_to_type(t)))
                            .collect();
                        let ret = m
                            .return_type
                            .as_ref()
                            .map(|t| self.ast_type_to_type(t))
                            .unwrap_or(Type::Nil);
                        (m.name.clone(), FunctionType { params, ret })
                    })
                    .collect();

                // Store MixinInfo
                let required_mixins: Vec<String> = mixin.required_mixins.clone();

                let info = MixinInfo {
                    name: mixin.name.clone(),
                    type_params: mixin.generic_params.clone(),
                    fields,
                    methods,
                    required_traits: mixin.required_traits.clone(),
                    required_mixins,
                    required_methods: vec![],
                };
                self.mixins.insert(mixin.name.clone(), info);

                // Type check method bodies
                for method in &mixin.methods {
                    let old_env = self.env.clone();
                    // Add self to environment
                    let self_ty = self.fresh_var();
                    self.env.insert("self".to_string(), self_ty);
                    for param in &method.params {
                        if param.name != "self" {
                            let ty = self.fresh_var();
                            self.env.insert(param.name.clone(), ty);
                        }
                    }
                    self.check_block_with_macro_rules(&method.body)?;
                    self.env = old_env;
                }
                Ok(())
            }
            Node::With(with_stmt) => {
                // Check the resource expression
                let _ = self.infer_expr(&with_stmt.resource)?;
                // Bind the "as name" if present
                if let Some(name) = &with_stmt.name {
                    let ty = self.fresh_var();
                    self.env.insert(name.clone(), ty);
                }
                // Check body statements
                self.check_block_with_macro_rules(&with_stmt.body)?;
                Ok(())
            }
            Node::Bitfield(bf) => {
                self.register_bitfield_def(bf);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn pattern_root_name<'p>(&self, pattern: &'p Pattern) -> Option<&'p str> {
        match pattern {
            Pattern::Identifier(name)
            | Pattern::MutIdentifier(name)
            | Pattern::MoveIdentifier(name) => Some(name),
            Pattern::Typed { pattern, .. } => self.pattern_root_name(pattern),
            _ => None,
        }
    }

    pub(crate) fn bind_pattern(&mut self, pattern: &Pattern) {
        match pattern {
            Pattern::Identifier(name) => {
                let ty = self.fresh_var();
                self.env.insert(name.clone(), ty);
            }
            Pattern::MutIdentifier(name) => {
                let ty = self.fresh_var();
                self.env.insert(name.clone(), ty);
            }
            Pattern::MoveIdentifier(name) => {
                // Move pattern - binds name with move semantics (ownership transfer)
                let ty = self.fresh_var();
                self.env.insert(name.clone(), ty);
            }
            Pattern::Tuple(patterns) | Pattern::Array(patterns) => {
                for p in patterns {
                    self.bind_pattern(p);
                }
            }
            Pattern::Struct { fields, .. } => {
                for (_, p) in fields {
                    self.bind_pattern(p);
                }
            }
            Pattern::Enum { payload, .. } => {
                if let Some(patterns) = payload {
                    for p in patterns {
                        self.bind_pattern(p);
                    }
                }
            }
            Pattern::Or(patterns) => {
                for p in patterns {
                    self.bind_pattern(p);
                }
            }
            Pattern::Typed { pattern, .. } => {
                self.bind_pattern(pattern);
            }
            Pattern::Wildcard | Pattern::Literal(_) | Pattern::Rest | Pattern::Range { .. } => {
                // These patterns don't bind any names
            }
        }
    }

    /// Extract const_keys from FString expression
    ///
    /// Returns const_keys for direct FString literals (from type_meta)
    pub fn get_fstring_keys_from_expr(&self, expr: &Expr) -> Option<Vec<String>> {
        match expr {
            // Case 1: Direct FString literal - extract keys from type_meta
            Expr::FString { type_meta, .. } => type_meta.const_keys().cloned(),
            _ => None,
        }
    }

    /// Register FString const_keys for a variable binding
    ///
    /// When a variable is bound to an FString with known keys, store them
    /// so DependentKeys types (e.g., `var_name.keys`) can be resolved.
    pub fn register_fstring_keys(&mut self, var_name: &str, expr: &Expr) {
        if let Some(keys) = self.get_fstring_keys_from_expr(expr) {
            self.fstring_keys.insert(var_name.to_string(), keys);
        }
    }

    /// Resolve DependentKeys to ConstKeySet if possible
    pub fn resolve_dependent_keys(&self, source: &str) -> Option<Vec<String>> {
        self.fstring_keys.get(source).cloned()
    }

    fn register_bitfield_def(&mut self, bf: &simple_parser::ast::BitfieldDef) {
        let backing = bf
            .base_type
            .as_ref()
            .and_then(|ty| self.bitfield_backing_type(ty))
            .unwrap_or(BackingType::U32);
        let mut bitfield = Bitfield::new(bf.name.clone(), backing);
        for field in &bf.fields {
            let _ = bitfield.add_field(field.name.clone(), field.bits as u32);
        }
        self.bitfields.insert(bf.name.clone(), bitfield);
        self.env.insert(bf.name.clone(), Type::Bitfield(bf.name.clone()));
    }

    fn bitfield_backing_type(&self, ast_ty: &AstType) -> Option<BackingType> {
        match ast_ty {
            AstType::Simple(name) => match name.as_str() {
                "u8" | "i8" => Some(BackingType::U8),
                "u16" | "i16" => Some(BackingType::U16),
                "u32" | "i32" | "char" => Some(BackingType::U32),
                "u64" | "i64" => Some(BackingType::U64),
                "u128" | "i128" => Some(BackingType::U128),
                _ => None,
            },
            _ => None,
        }
    }

    /// Validate dict literal keys against ConstKeySet type annotation
    ///
    /// If the expected type is Dict<ConstKeySet, V>, extract literal string keys
    /// from the dict expression and validate they match the expected keys.
    fn validate_dict_const_keys(&self, expr: &Expr, expected_ty: &Type) -> Result<(), TypeError> {
        // Check if expected type is Dict with ConstKeySet key type
        let expected_keys: Vec<String> = match expected_ty {
            Type::Dict { key, .. } => {
                if let Type::ConstKeySet { keys } = key.as_ref() {
                    keys.clone()
                } else {
                    return Ok(()); // Not a ConstKeySet, skip validation
                }
            }
            Type::Generic { name, args } if name == "Dict" && !args.is_empty() => {
                if let Type::ConstKeySet { keys } = &args[0] {
                    keys.clone()
                } else {
                    return Ok(());
                }
            }
            _ => return Ok(()), // Not a Dict type, skip validation
        };

        // Extract literal keys from dict expression
        let dict_entries = match expr {
            Expr::Dict(entries) => entries,
            _ => return Ok(()), // Not a dict literal, skip validation
        };

        let mut literal_keys: Vec<String> = Vec::new();
        let mut has_non_literal = false;

        for (key_expr, _) in dict_entries {
            match key_expr {
                // Plain string literal
                Expr::String(s) => literal_keys.push(s.clone()),
                // FString that is a pure literal (no interpolation)
                Expr::FString { parts, .. } if parts.len() == 1 => {
                    use simple_parser::ast::FStringPart;
                    if let FStringPart::Literal(s) = &parts[0] {
                        literal_keys.push(s.clone());
                    } else {
                        has_non_literal = true;
                    }
                }
                Expr::DictSpread(_) => {
                    // Spread expressions add unknown keys at runtime
                    has_non_literal = true;
                }
                _ => {
                    // Non-literal key expression
                    has_non_literal = true;
                }
            }
        }

        // If there are non-literal keys, we can't fully validate at compile time
        // but we can still check that literal keys are valid
        if has_non_literal && literal_keys.is_empty() {
            // All keys are runtime-determined, can't validate
            return Ok(());
        }

        // Validate literal keys against expected ConstKeySet
        let validation = crate::validate_dict_keys_against_const_set(
            &literal_keys.iter().map(|k| Some(k.clone())).collect::<Vec<_>>(),
            &expected_keys,
        );

        // Report errors for unknown keys
        if let Some(unknown) = validation.unknown_keys.first() {
            return Err(TypeError::ConstKeyNotFound {
                key: unknown.clone(),
                expected_keys: expected_keys.clone(),
            });
        }

        // If all keys are literal, check for missing required keys
        if !has_non_literal {
            if let Some(missing) = validation.missing_keys.first() {
                return Err(TypeError::ConstKeyMissing {
                    key: missing.clone(),
                    provided_keys: literal_keys.clone(),
                });
            }
        }

        Ok(())
    }
}
