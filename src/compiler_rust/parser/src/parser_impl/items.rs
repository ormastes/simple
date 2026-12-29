//! Top-level item parsing
//!
//! This module handles parsing of public items and attributed items.

use crate::ast::*;
use crate::error::ParseError;
use crate::error_recovery::ErrorHint;
use crate::token::{Span, TokenKind};

use super::core::Parser;

impl<'a> Parser<'a> {
    fn mark_loop_simd_requested(&self, node: &mut Node) {
        match node {
            Node::For(stmt) => stmt.simd_requested = true,
            Node::While(stmt) => stmt.simd_requested = true,
            Node::Loop(stmt) => stmt.simd_requested = true,
            _ => {}
        }
    }

    fn parse_simd_annotated_loop(&mut self, decorator_span: Span, decorator_count: usize) -> Result<Node, ParseError> {
        let message = if decorator_count == 1 {
            "Loop-level @simd is accepted but ignored; loop SIMD lowering is not implemented yet.".to_string()
        } else {
            "Loop-level @simd annotations are accepted but ignored; loop SIMD lowering is not implemented yet."
                .to_string()
        };
        self.error_hints.push(
            ErrorHint::warning(message, decorator_span).with_help(
                "The parser accepts `@simd` before `for`, `while`, and `loop`, but the compiler does not yet carry loop SIMD metadata into HIR/MIR lowering."
                    .to_string(),
            ),
        );

        let mut node = match &self.current.kind {
            TokenKind::For => self.parse_for(),
            TokenKind::While => self.parse_while(),
            TokenKind::Loop => self.parse_loop(),
            _ => Err(ParseError::unexpected_token(
                "for, while, or loop after @simd",
                format!("{:?}", self.current.kind),
                self.current.span,
            )),
        }?;
        self.mark_loop_simd_requested(&mut node);
        Ok(node)
    }

    pub(super) fn parse_pub_item_with_doc(&mut self, doc_comment: Option<DocComment>) -> Result<Node, ParseError> {
        let visibility = self.parse_visibility_modifier_after_pub()?;
        match &self.current.kind {
            TokenKind::Fn | TokenKind::Kernel | TokenKind::Gen => {
                let mut node = self.parse_function_with_doc(doc_comment)?;
                if let Node::Function(ref mut f) = node {
                    f.visibility = visibility;
                } else if let Node::FunctionAlias(ref mut fa) = node {
                    fa.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Async => {
                let mut node = self.parse_async_function_with_doc(doc_comment)?;
                if let Node::Function(ref mut f) = node {
                    f.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Sync => {
                let mut node = self.parse_sync_function_with_doc(doc_comment)?;
                if let Node::Function(ref mut f) = node {
                    f.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Struct => {
                let mut node = self.parse_struct_with_doc(doc_comment)?;
                if let Node::Struct(ref mut s) = node {
                    s.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Class => {
                let mut node = self.parse_class_with_doc(doc_comment)?;
                if let Node::Class(ref mut c) = node {
                    c.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Enum => {
                let mut node = self.parse_enum_with_doc(doc_comment)?;
                if let Node::Enum(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Union => {
                let mut node = self.parse_union_with_doc(doc_comment)?;
                if let Node::Enum(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Trait => {
                let mut node = self.parse_trait_with_doc(doc_comment)?;
                if let Node::Trait(ref mut t) = node {
                    t.visibility = visibility;
                }
                Ok(node)
            }
            // Domain block declarations (FR-COMPILER-005): pub schema/style/ui/...
            TokenKind::Schema
            | TokenKind::Style
            | TokenKind::Ui
            | TokenKind::Music
            | TokenKind::Bim
            | TokenKind::City
            | TokenKind::Cad
            | TokenKind::Rtl => {
                let mut node = self.parse_domain_from_kind()?;
                if let Node::DomainBlock(ref mut d) = node {
                    d.doc_comment = doc_comment.or(d.doc_comment.take());
                    d.visibility = visibility;
                }
                Ok(node)
            }
            _ => self.parse_pub_item_with_visibility(visibility),
        }
    }

    pub(super) fn parse_pub_item(&mut self) -> Result<Node, ParseError> {
        let visibility = self.parse_visibility_modifier_after_pub()?;
        self.parse_pub_item_with_visibility(visibility)
    }

    pub(super) fn parse_pub_item_with_visibility(&mut self, visibility: Visibility) -> Result<Node, ParseError> {
        match &self.current.kind {
            TokenKind::Fn | TokenKind::Kernel | TokenKind::Gen => {
                let mut node = self.parse_function()?;
                if let Node::Function(ref mut f) = node {
                    f.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Async => {
                let mut node = self.parse_async_function()?;
                if let Node::Function(ref mut f) = node {
                    f.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Sync => {
                let mut node = self.parse_sync_function()?;
                if let Node::Function(ref mut f) = node {
                    f.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Struct => {
                let mut node = self.parse_struct()?;
                if let Node::Struct(ref mut s) = node {
                    s.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Class => {
                let mut node = self.parse_class()?;
                if let Node::Class(ref mut c) = node {
                    c.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Enum => {
                let mut node = self.parse_enum()?;
                if let Node::Enum(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Union => {
                let mut node = self.parse_union()?;
                if let Node::Enum(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Trait => {
                let mut node = self.parse_trait()?;
                if let Node::Trait(ref mut t) = node {
                    t.visibility = visibility;
                }
                Ok(node)
            }
            // Domain block declarations (FR-COMPILER-005): pub schema/style/ui/...
            TokenKind::Schema
            | TokenKind::Style
            | TokenKind::Ui
            | TokenKind::Music
            | TokenKind::Bim
            | TokenKind::City
            | TokenKind::Cad
            | TokenKind::Rtl => {
                let mut node = self.parse_domain_from_kind()?;
                if let Node::DomainBlock(ref mut d) = node {
                    d.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Actor => {
                let mut node = self.parse_actor()?;
                if let Node::Actor(ref mut a) = node {
                    a.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Const => {
                let mut node = self.parse_const()?;
                if let Node::Const(ref mut c) = node {
                    c.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Static => {
                let mut node = self.parse_static()?;
                if let Node::Static(ref mut s) = node {
                    s.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Type => {
                let mut node = self.parse_type_alias()?;
                if let Node::TypeAlias(ref mut t) = node {
                    t.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Alias => {
                let mut node = self.parse_class_alias()?;
                if let Node::ClassAlias(ref mut c) = node {
                    c.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Unit => {
                let mut node = self.parse_unit()?;
                if let Node::Unit(ref mut u) = node {
                    u.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Extern => {
                let mut node = self.parse_extern()?;
                if let Node::Extern(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Macro => {
                let mut node = self.parse_macro_def()?;
                if let Node::Macro(ref mut m) = node {
                    m.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Mod => self.parse_mod(visibility, vec![]),
            TokenKind::Use => {
                // pub use is equivalent to export use (re-export)
                let start_span = self.current.span;
                self.advance(); // consume 'use'
                let (path, target) = self.parse_use_path_and_target()?;
                let (path, target) = if path.segments.len() == 1 && matches!(target, ImportTarget::Glob) {
                    // `pub use Foo` is a local re-export of an already-imported symbol,
                    // not "re-export everything from module Foo". Normalize it to the
                    // same empty-path bare export shape as `export Foo`.
                    let symbol = path.segments[0].clone();
                    (ModulePath::new(Vec::new()), ImportTarget::Single(symbol))
                } else {
                    (path, target)
                };
                Ok(Node::ExportUseStmt(ExportUseStmt {
                    span: Span::new(
                        start_span.start,
                        self.previous.span.end,
                        start_span.line,
                        start_span.column,
                    ),
                    path,
                    target,
                    attributes: vec![],
                }))
            }
            TokenKind::Import => {
                // pub import is equivalent to export use (re-export)
                // Note: import is deprecated but still supported
                let start_span = self.current.span;
                self.advance(); // consume 'import'

                // Check for 'type' keyword after 'import'
                let _is_type_only = if self.check(&TokenKind::Type) {
                    self.advance();
                    true
                } else {
                    false
                };

                let (path, target) = self.parse_use_path_and_target()?;
                Ok(Node::ExportUseStmt(ExportUseStmt {
                    span: Span::new(
                        start_span.start,
                        self.previous.span.end,
                        start_span.line,
                        start_span.column,
                    ),
                    path,
                    target,
                    attributes: vec![],
                }))
            }
            TokenKind::Val => {
                // pub val - public immutable binding
                self.parse_val()
            }
            TokenKind::Var => {
                // pub var - public mutable binding
                self.parse_var()
            }
            // Handle 'pub effect Name:' as 'pub enum Name:' (effect types are enums)
            TokenKind::Identifier { name, .. } if name == "effect" => {
                self.advance(); // consume 'effect'
                let mut node = self.parse_enum_body_after_keyword()?;
                if let Node::Enum(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            // Handle 'pub me' as public mutable method
            TokenKind::Me => {
                let mut node = self.parse_function()?;
                if let Node::Function(ref mut f) = node {
                    f.visibility = visibility;
                }
                Ok(node)
            }
            _ => Err(ParseError::unexpected_token(
                "fn, struct, class, enum, trait, actor, const, static, type, extern, macro, mod, use, val, var, or import after 'pub'",
                format!("{:?}", self.current.kind),
                self.current.span,
            )),
        }
    }

    pub(super) fn parse_attributed_item_with_doc(
        &mut self,
        doc_comment: Option<DocComment>,
    ) -> Result<Node, ParseError> {
        let mut node = self.parse_attributed_item()?;
        // Set doc_comment on the parsed item
        match &mut node {
            Node::Function(f) => f.doc_comment = doc_comment,
            Node::Struct(s) => s.doc_comment = doc_comment,
            Node::Class(c) => c.doc_comment = doc_comment,
            Node::Enum(e) => e.doc_comment = doc_comment,
            Node::Trait(t) => t.doc_comment = doc_comment,
            _ => {}
        }
        Ok(node)
    }

    /// Parse an attributed item: @attr fn/struct/class/etc
    /// Only @ syntax is preferred. Legacy #[] syntax emits DEPR005 warning.
    pub(super) fn parse_attributed_item(&mut self) -> Result<Node, ParseError> {
        let mut attributes = Vec::new();

        // Parse all attributes: preferred @known_attr_name syntax plus legacy #[...]
        // for compatibility with existing Simple source and lint fixtures.
        loop {
            if self.check(&TokenKind::Hash) {
                let hash_span = self.current.span;
                let attr = self.parse_attribute()?;
                let attr_name = attr.name.clone();
                self.error_hints.push(
                    ErrorHint::warning(
                        format!(
                            "'#[{}]' uses deprecated syntax, use '@{}' instead",
                            attr_name, attr_name
                        ),
                        hash_span,
                    )
                    .with_help(format!("Replace '#[{}]' with '@{}'", attr_name, attr_name)),
                );
                attributes.push(attr);
            } else if self.check(&TokenKind::At) && self.is_at_known_attribute() {
                attributes.push(self.parse_at_as_attribute()?);
            } else {
                break;
            }
            // Skip newlines between attributes
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
        }

        // Skip docstrings between attributes and declaration.
        while matches!(&self.current.kind, TokenKind::String(_) | TokenKind::DocComment(_)) {
            self.advance();
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
        }

        if attributes.iter().any(|attribute| attribute.name == "collection_algorithm")
            && !matches!(self.current.kind, TokenKind::Val | TokenKind::Var)
        {
            return Err(ParseError::contextual_error(
                "collection algorithm",
                "@collection_algorithm requires a val or var declaration",
                self.current.span,
            ));
        }

        // Now parse the item with collected attributes
        // Could be function, struct, class, etc.
        match &self.current.kind {
            TokenKind::At => {
                // Attributes followed by decorators - extract effect decorators
                let mut decorators = Vec::new();
                let mut effects = Vec::new();
                while self.check(&TokenKind::At) {
                    // Compiler attributes may follow an effect decorator. Keep
                    // them on the attribute path instead of turning them into
                    // runtime decorators solely because of annotation order.
                    if self.is_at_known_attribute() {
                        attributes.push(self.parse_at_as_attribute()?);
                        while self.check(&TokenKind::Newline) {
                            self.advance();
                        }
                        continue;
                    }
                    let decorator = self.parse_decorator()?;

                    // Check if this is an effect decorator
                    if let Expr::Identifier(name) = &decorator.name {
                        if let Some(effect) = Effect::from_decorator_name(name) {
                            effects.push(effect);
                            while self.check(&TokenKind::Newline) {
                                self.advance();
                            }
                            continue;
                        }

                        // Check if this is @default before impl - convert to #[default] attribute
                        if name == "default" && self.check(&TokenKind::Impl) {
                            attributes.push(Attribute {
                                span: decorator.span,
                                name: "default".to_string(),
                                value: None,
                                args: None,
                                named_args: None,
                            });
                            return self.parse_impl_with_attrs(attributes);
                        }
                    }

                    decorators.push(decorator);
                    while self.check(&TokenKind::Newline) {
                        self.advance();
                    }
                }

                let simd_decorator_span = decorators.first().and_then(|decorator| match &decorator.name {
                    Expr::Identifier(name) if name == "simd" => Some(decorator.span),
                    _ => None,
                });
                let all_simd_decorators = !decorators.is_empty()
                    && decorators
                        .iter()
                        .all(|decorator| matches!(&decorator.name, Expr::Identifier(name) if name == "simd"));
                if all_simd_decorators
                    && attributes.is_empty()
                    && effects.is_empty()
                    && matches!(self.current.kind, TokenKind::For | TokenKind::While | TokenKind::Loop)
                {
                    return self
                        .parse_simd_annotated_loop(simd_decorator_span.unwrap_or(self.current.span), decorators.len());
                }

                // Check if decorators are followed by impl (e.g., @some_decorator impl Trait for T:)
                if self.check(&TokenKind::Impl) {
                    // Convert decorators to attributes for impl block
                    for dec in decorators {
                        if let Expr::Identifier(name) = dec.name {
                            attributes.push(Attribute {
                                span: dec.span,
                                name,
                                value: None,
                                args: None,
                                named_args: None,
                            });
                        }
                    }
                    return self.parse_impl_with_attrs(attributes);
                }

                let visibility = if self.check(&TokenKind::Pub) {
                    self.advance();
                    self.parse_visibility_modifier_after_pub()?
                } else {
                    Visibility::Private
                };

                let is_resource_decl = matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "resource")
                    && matches!(self.peek_next().kind, TokenKind::Identifier { .. });
                // After decorators, could be fn, class, struct, extern, etc.
                match &self.current.kind {
                    TokenKind::Class => {
                        let mut node = self.parse_class_with_attrs(attributes)?;
                        if let Node::Class(ref mut c) = node {
                            c.visibility = visibility;
                        }
                        return Ok(node);
                    }
                    TokenKind::Struct => {
                        let mut node = self.parse_struct_with_attrs(attributes)?;
                        if let Node::Struct(ref mut s) = node {
                            s.visibility = visibility;
                        }
                        return Ok(node);
                    }
                    TokenKind::Enum => {
                        let mut node = self.parse_enum_with_attrs(attributes)?;
                        if let Node::Enum(ref mut e) = node {
                            e.visibility = visibility;
                        }
                        return Ok(node);
                    }
                    TokenKind::Union => {
                        // `union` lowers to an enum node; without this arm a
                        // decorator-shaped attribute (`@doc("...")`) before a
                        // union fell through to the function parser and failed
                        // with "expected Fn, found Union".
                        let mut node = self.parse_union_with_attrs(attributes)?;
                        if let Node::Enum(ref mut e) = node {
                            e.visibility = visibility;
                        }
                        return Ok(node);
                    }
                    TokenKind::Extern => {
                        let mut node = self.parse_extern_with_attrs(attributes)?;
                        if let Node::Extern(ref mut e) = node {
                            e.visibility = visibility;
                        }
                        return Ok(node);
                    }
                    TokenKind::Mixin => return self.parse_mixin_with_attrs(attributes),
                    TokenKind::Unit => {
                        // `@c_abi("int32_t") unit Fd: i32 as fd` (owner decision
                        // 3B, 2026-11-16): the C ABI type is source metadata read
                        // by the SPL-SFFI-ABI-001 lint; the unit node itself
                        // carries no attributes, so they are dropped here.
                        let _ = attributes;
                        let mut node = self.parse_unit()?;
                        if let Node::Unit(ref mut u) = node {
                            u.visibility = visibility;
                        }
                        return Ok(node);
                    }
                    TokenKind::Trait => {
                        // Without this arm a decorator-shaped attribute
                        // (`@doc("...")`) before a trait fell through to the
                        // function parser and failed with "expected Fn,
                        // found Trait" — same root cause as the Union arm
                        // above.
                        return self.parse_trait_with_attrs(attributes);
                    }
                    TokenKind::Identifier { .. } if is_resource_decl => {
                        return self.parse_resource_decl(decorators, visibility);
                    }
                    _ => {}
                }
                let mut node = self.parse_function_with_attrs(decorators, attributes)?;
                if let Node::Function(ref mut f) = node {
                    f.effects = effects;
                    f.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Fn | TokenKind::Kernel | TokenKind::Gen => self.parse_function_with_attrs(vec![], attributes),
            TokenKind::Async => {
                self.advance();
                let mut func = self.parse_function_with_attrs(vec![], attributes)?;
                if let Node::Function(ref mut f) = func {
                    f.effects.push(Effect::Async);
                }
                Ok(func)
            }
            TokenKind::Sync => {
                self.advance();
                let mut func = self.parse_function_with_attrs(vec![], attributes)?;
                if let Node::Function(ref mut f) = func {
                    f.is_sync = true;
                }
                Ok(func)
            }
            TokenKind::Struct => self.parse_struct_with_attrs(attributes),
            TokenKind::Class => self.parse_class_with_attrs(attributes),
            TokenKind::Mixin => self.parse_mixin_with_attrs(attributes),
            TokenKind::Enum => self.parse_enum_with_attrs(attributes),
            TokenKind::Union => self.parse_union_with_attrs(attributes),
            // Domain block declarations (FR-COMPILER-005): @attr schema/style/ui/...
            TokenKind::Schema
            | TokenKind::Style
            | TokenKind::Ui
            | TokenKind::Music
            | TokenKind::Bim
            | TokenKind::City
            | TokenKind::Cad
            | TokenKind::Rtl => {
                let mut node = self.parse_domain_from_kind()?;
                if let Node::DomainBlock(ref mut d) = node {
                    d.attributes = attributes;
                }
                Ok(node)
            }
            TokenKind::Impl => self.parse_impl_with_attrs(attributes),
            TokenKind::Pub => {
                self.advance();
                self.parse_pub_item_with_attrs(attributes)
            }
            TokenKind::Mod => self.parse_mod(Visibility::Private, attributes),
            TokenKind::Extern => self.parse_extern_with_attrs(attributes),
            // Handle attributes before use/export/var/val/trait/mixin/from
            // Attributes like #[cfg(...)] before non-declaration items — skip attrs and parse item
            TokenKind::Var | TokenKind::Val => {
                let algorithm = self.collection_algorithm_attribute(&attributes)?;
                let mut node = self.parse_item()?;
                if let Some((algorithm, label)) = algorithm {
                    let Node::Let(ref mut binding) = node else {
                        return Err(ParseError::contextual_error(
                            "collection algorithm",
                            "@collection_algorithm requires a val or var declaration",
                            self.previous.span,
                        ));
                    };
                    let value = binding.value.take().ok_or_else(|| {
                        ParseError::contextual_error(
                            "collection algorithm",
                            "@collection_algorithm requires an initialized container",
                            binding.span,
                        )
                    })?;
                    let declared_type = binding.ty.clone().or_else(|| match &binding.pattern {
                        Pattern::Typed { ty, .. } => Some(ty.clone()),
                        _ => None,
                    });
                    let mut pattern = &binding.pattern;
                    while let Pattern::Typed { pattern: inner, .. } = pattern {
                        pattern = inner;
                    }
                    let name = match pattern {
                        Pattern::Identifier(name) | Pattern::MutIdentifier(name) => name,
                        _ => return Err(ParseError::contextual_error(
                            "collection algorithm",
                            "@collection_algorithm requires one named container binding",
                            binding.span,
                        )),
                    };
                    let site_id = match &label {
                        Some(label) => self.collection_label_site_id(label, binding.span)?,
                        None => self.collection_site_id(name, binding.span, false),
                    };
                    binding.value = Some(self.collection_attributed_value(
                        value, &algorithm, &site_id, binding.span, declared_type.as_ref()
                    )?);
                }
                Ok(node)
            }
            TokenKind::Use | TokenKind::Export | TokenKind::From | TokenKind::Import => {
                let mut node = self.parse_item()?;
                match &mut node {
                    Node::UseStmt(u) => u.attributes = attributes,
                    Node::MultiUse(m) => m.attributes = attributes,
                    Node::ExportUseStmt(e) => e.attributes = attributes,
                    _ => {}
                }
                Ok(node)
            }
            TokenKind::Trait => self.parse_item(),
            // Design A.5 data items: `@section/@align/@global const|static`
            // keep their attributes so the backend can place the bytes.
            TokenKind::Const | TokenKind::Static => {
                let mut node = self.parse_item()?;
                match &mut node {
                    Node::Const(c) => c.attributes = attributes,
                    Node::Static(s) => s.attributes = attributes,
                    _ => {}
                }
                Ok(node)
            }
            TokenKind::Type | TokenKind::Alias | TokenKind::Newtype | TokenKind::Extend | TokenKind::Bitfield | TokenKind::Asm => {
                self.parse_item()
            }
            // Handle attributes followed by empty block (Dedent/Eof)
            // This happens in conditional compilation or stub files
            TokenKind::Dedent | TokenKind::Eof => Ok(Node::Pass(PassStmt {
                span: self.current.span,
            })),
            _ => {
                // For identifiers (like describe, it, etc.), parse as expression/statement
                if matches!(&self.current.kind, TokenKind::Identifier { .. }) {
                    self.parse_item()
                } else {
                    Err(ParseError::unexpected_token(
                        "fn, struct, class, enum, union, impl, mod, extern, or pub after attributes",
                        format!("{:?}", self.current.kind),
                        self.current.span,
                    ))
                }
            }
        }
    }

    pub(super) fn parse_pub_item_with_attrs(&mut self, attributes: Vec<Attribute>) -> Result<Node, ParseError> {
        // `pub(peer)` / `pub(up)` etc. are legal after attributes too, so the scoped
        // visibility modifier must be consumed here exactly as the attribute-less
        // `parse_pub_item` path does; otherwise the `(` is seen as an item keyword.
        let visibility = self.parse_visibility_modifier_after_pub()?;
        match &self.current.kind {
            TokenKind::Fn | TokenKind::Kernel | TokenKind::Gen => {
                let mut node = self.parse_function_with_attrs(vec![], attributes)?;
                match node {
                    Node::Function(ref mut f) => f.visibility = visibility,
                    Node::FunctionAlias(ref mut fa) => fa.visibility = visibility,
                    // `@extern(...) pub fn` body-less alias (todo 1138).
                    Node::Extern(ref mut e) => e.visibility = visibility,
                    _ => {}
                }
                Ok(node)
            }
            TokenKind::Struct => {
                let mut node = self.parse_struct_with_attrs(attributes)?;
                if let Node::Struct(ref mut s) = node {
                    s.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Class => {
                let mut node = self.parse_class_with_attrs(attributes)?;
                if let Node::Class(ref mut c) = node {
                    c.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Mixin => {
                let mut node = self.parse_mixin_with_attrs(attributes)?;
                if let Node::Mixin(ref mut m) = node {
                    m.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Mod => self.parse_mod(visibility, attributes),
            TokenKind::Enum => {
                let mut node = self.parse_enum_with_attrs(attributes)?;
                if let Node::Enum(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            TokenKind::Union => {
                let mut node = self.parse_union_with_attrs(attributes)?;
                if let Node::Enum(ref mut e) = node {
                    e.visibility = visibility;
                }
                Ok(node)
            }
            // Domain block declarations (FR-COMPILER-005): pub @attr schema/style/ui/...
            TokenKind::Schema
            | TokenKind::Style
            | TokenKind::Ui
            | TokenKind::Music
            | TokenKind::Bim
            | TokenKind::City
            | TokenKind::Cad
            | TokenKind::Rtl => {
                let mut node = self.parse_domain_from_kind()?;
                if let Node::DomainBlock(ref mut d) = node {
                    d.attributes = attributes;
                    d.visibility = visibility;
                }
                Ok(node)
            }
            // Everything else (val/var/const/static/trait/type/actor/use/...) shares the
            // attribute-less `pub` item table rather than being rejected outright, while
            // preserving attributes on `pub use` / `pub const` / `pub static`.
            _ => {
                let mut node = self.parse_pub_item_with_visibility(visibility)?;
                match &mut node {
                    Node::ExportUseStmt(e) => e.attributes = attributes,
                    Node::Const(c) => c.attributes = attributes,
                    Node::Static(s) => s.attributes = attributes,
                    _ => {}
                }
                Ok(node)
            }
        }
    }
}
