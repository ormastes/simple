// Core type definitions and utilities for the interpreter

use std::collections::HashMap;
use std::sync::Arc;
use simple_parser::ast::{EnumDef, FunctionDef, Type, UnitDef};

/// Check if an expression is a simple identifier (for move tracking)
pub(crate) fn get_identifier_name(expr: &simple_parser::ast::Expr) -> Option<&str> {
    match expr {
        simple_parser::ast::Expr::Identifier(name) => Some(name.as_str()),
        _ => None,
    }
}

/// Extract the variable name from a pattern (for module-level global tracking)
pub(crate) fn get_pattern_name(pattern: &simple_parser::ast::Pattern) -> Option<String> {
    match pattern {
        simple_parser::ast::Pattern::Identifier(name) => Some(name.clone()),
        simple_parser::ast::Pattern::MutIdentifier(name) => Some(name.clone()),
        simple_parser::ast::Pattern::Typed { pattern, .. } => get_pattern_name(pattern),
        _ => None,
    }
}

pub(crate) fn visit_pattern_binding_names<'p>(pattern: &'p simple_parser::ast::Pattern, visit: &mut impl FnMut(&'p str)) {
    use simple_parser::ast::Pattern;

    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => visit(name),
        Pattern::Tuple(patterns) | Pattern::Array(patterns) | Pattern::Or(patterns) => {
            for pattern in patterns {
                visit_pattern_binding_names(pattern, visit);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, pattern) in fields {
                visit_pattern_binding_names(pattern, visit);
            }
        }
        Pattern::Enum { payload, .. } => {
            if let Some(patterns) = payload {
                for pattern in patterns {
                    visit_pattern_binding_names(pattern, visit);
                }
            }
        }
        Pattern::Typed { pattern, .. } => visit_pattern_binding_names(pattern, visit),
        Pattern::Wildcard | Pattern::Literal(_) | Pattern::Range { .. } | Pattern::Rest => {}
    }
}

/// Check if a variable name indicates immutability by naming pattern
/// Returns true if immutable (lowercase), false if mutable (ends with _)
pub(crate) fn is_immutable_by_pattern(name: &str) -> bool {
    if name.is_empty() {
        return true;
    }
    // Mutable if ends with underscore
    if name.ends_with('_') {
        return false;
    }
    // Otherwise immutable
    true
}

/// Stores enum definitions: name -> EnumDef (Arc-wrapped for cheap sharing)
pub(crate) type Enums = HashMap<String, Arc<EnumDef>>;

/// Stores class definitions: name -> ClassDef (Arc-wrapped for cheap sharing)
pub(crate) type Classes = HashMap<String, Arc<simple_parser::ast::ClassDef>>;

/// Convert a parsed `StructDef` into its runtime `ClassDef` representation,
/// preserving generic parameters, where clauses, attributes, docstrings,
/// invariants, and template specialization metadata.
pub(crate) fn struct_def_to_class_def(s: &simple_parser::ast::StructDef) -> simple_parser::ast::ClassDef {
    simple_parser::ast::ClassDef {
        span: s.span,
        name: s.name.clone(),
        generic_params: s.generic_params.clone(),
        where_clause: s.where_clause.clone(),
        fields: s.fields.clone(),
        methods: s.methods.clone(),
        parent: None,
        visibility: s.visibility,
        effects: Vec::new(),
        attributes: s.attributes.clone(),
        doc_comment: s.doc_comment.clone(),
        invariant: s.invariant.clone(),
        macro_invocations: Vec::new(),
        mixins: Vec::new(),
        is_generic_template: s.is_generic_template,
        specialization_of: s.specialization_of.clone(),
        type_bindings: s.type_bindings.clone(),
        is_value_type: true,
    }
}

/// Stores impl block methods: type_name -> list of methods
pub(crate) type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

/// Stores extern function declarations: name -> definition
pub(crate) type ExternFunctions = HashMap<String, simple_parser::ast::ExternDef>;

/// Stores macro definitions: name -> definition
pub(crate) type Macros = HashMap<String, simple_parser::ast::MacroDef>;

/// Stores unit type definitions: suffix -> UnitDef
pub(crate) type Units = HashMap<String, UnitDef>;

/// Stores unit family definitions: family_name -> (base_type, variants with factors)
/// Used for to_X() conversion methods between related units
pub(crate) type UnitFamilies = HashMap<String, UnitFamilyInfo>;

/// Information about a unit family for conversion support
#[derive(Debug, Clone)]
#[allow(dead_code)] // Fields used when to_X() method dispatch is implemented // reason: reachable via SFFI or future entry point; not yet wired
pub(crate) struct UnitFamilyInfo {
    /// Base type (e.g., f64)
    pub base_type: Type,
    /// Map of suffix -> conversion factor to base unit
    pub conversions: HashMap<String, f64>,
}

/// Stores trait definitions: trait_name -> all TraitDefs with that name.
///
/// The interpreter flattens every imported module into one namespace, so two
/// modules may declare same-named traits (the historic `RenderBackend3D`
/// collision has since been disambiguated into `RhiBackend3D` and `RenderBackend3D`). Keeping every candidate
/// lets impl-block conformance checking resolve against the trait the impl
/// actually satisfies instead of whichever registration won the single slot.
pub(crate) type Traits = HashMap<String, Vec<simple_parser::ast::TraitDef>>;

/// Stores trait implementations: (trait_name, type_name) -> list of methods
/// Used to track which types implement which traits
pub(crate) type TraitImpls = HashMap<(String, String), Vec<Arc<FunctionDef>>>;

/// Control flow for statement execution.
pub(crate) enum Control {
    Next,
    Return(crate::value::Value),
    #[allow(dead_code)] // reason: reachable via SFFI or future entry point; not yet wired
    Break(Option<crate::value::Value>, Option<String>),
    Continue(Option<String>),
}
