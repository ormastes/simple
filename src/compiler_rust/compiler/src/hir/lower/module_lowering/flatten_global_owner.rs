//! Owner-qualified symbols for same-named module globals of a flattened unit.
//!
//! `pipeline::module_loader::load_module_with_imports` merges every imported
//! module into one item list, so two modules that each declare `var g_x`
//! reached HIR lowering under one bare name. Registration is last-write-wins,
//! so a function of the importer of `a.g_x` read `b.g_x` instead (measured:
//! `Cannot infer field type: struct 'BoxB' field 'a_field'`, a whole-module
//! JIT fallback to the interpreter). PR #1936 fixed the interpreter half; this
//! is the codegen half, mirroring the function-side `flatten_fn_owners` scheme.
//!
//! The flattener precedes every imported global declaration with a
//! `__simple_flatten_global_owner__=<owner>` marker const (entry-module
//! globals carry none, owner `None`). A name declared by two or more distinct
//! owners is a collision: every such declaration is renamed to
//! [`flattened_global_symbol`] on a clone of the module (only when a collision
//! exists, so collision-free units pay nothing), which makes every registry
//! keyed by the AST name -- `globals`, the `global_init_*` maps,
//! `dynamic_init_globals`, the module-init stores -- owner-exact at once.
//! References are resolved through the owner of the function being lowered by
//! `Lowerer::resolve_flatten_owned_global`.
//!
//! Units with no owner markers (native-project lane, single files) have every
//! owner `None`, so no name ever collides and this pass is a no-op there.

use std::collections::{HashMap, HashSet};

use simple_parser::ast::{Expr, FStringPart, LetStmt, Mutability, Node, Pattern, StorageClass, Type};
use simple_parser::NumericSuffix;
use simple_parser::Module;

use crate::interpreter::{flatten_owner_mangled_name, FLATTEN_GLOBAL_OWNER_MARKER_PREFIX};

/// Colliding global name -> owner of each declaration in item order.
pub(crate) type FlattenGlobalOwners = HashMap<String, Vec<Option<String>>>;

/// Prefix shared by every synthetic marker const the flattener emits.
const FLATTEN_MARKER_PREFIX: &str = "__simple_flatten_";

/// Symbol the global `name` declared by `owner` is lowered under.
///
/// Same policy as `Lowerer::flatten_emitted_symbol` for functions: the entry
/// module's declaration keeps the bare name when it has one, else the last
/// declaration does (exactly the one bare-name last-write-wins picked before),
/// so references nothing can attribute to an owner keep their old meaning.
/// Every other owner gets its owner-mangled symbol.
pub(crate) fn flattened_global_symbol(
    owners: &[Option<String>],
    owner: Option<&str>,
    name: &str,
    extern_owns_bare_name: bool,
) -> String {
    if extern_owns_bare_name {
        return flatten_owner_mangled_name(owner.unwrap_or("<entry>"), name);
    }
    let Some(owner) = owner else {
        return name.to_string();
    };
    let entry_declares = owners.iter().any(Option::is_none);
    if !entry_declares && owners.last().and_then(|o| o.as_deref()) == Some(owner) {
        return name.to_string();
    }
    flatten_owner_mangled_name(owner, name)
}

fn global_decl_name(node: &Node) -> Option<&str> {
    let name = match node {
        Node::Let(l) => pattern_name(&l.pattern)?,
        Node::Const(c) => c.name.as_str(),
        Node::Static(s) => s.name.as_str(),
        _ => return None,
    };
    (!name.starts_with(FLATTEN_MARKER_PREFIX)).then_some(name)
}

fn pattern_name(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => Some(n.as_str()),
        Pattern::Typed { pattern, .. } => pattern_name(pattern),
        _ => None,
    }
}

fn rename_pattern(pattern: &mut Pattern, symbol: String) {
    match pattern {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => *n = symbol,
        Pattern::Typed { pattern, .. } => rename_pattern(pattern, symbol),
        _ => {}
    }
}

fn owner_marker(node: &Node) -> Option<&str> {
    match node {
        Node::Const(c) => c.name.strip_prefix(FLATTEN_GLOBAL_OWNER_MARKER_PREFIX),
        _ => None,
    }
}

/// Owner of each global declaration, in item order: the owner marker
/// immediately preceding it, or `None` (entry module / unflattened unit).
fn declaration_owners(items: &[Node]) -> Vec<(usize, &str, Option<String>)> {
    let mut out = Vec::new();
    let mut pending: Option<&str> = None;
    for (index, item) in items.iter().enumerate() {
        if let Some(owner) = owner_marker(item) {
            pending = Some(owner);
            continue;
        }
        if let Some(name) = global_decl_name(item) {
            out.push((index, name, pending.take().map(str::to_string)));
        } else {
            pending = None;
        }
    }
    out
}

/// `(owner, name)` of every module-global declaration -> its initializer when
/// the declaration is a `const`, or an immutable `val`, bound to a scalar
/// literal, else `None`. A name one owner declares twice is `None` too (no
/// single value to pick).
pub(crate) type ConstLiteralCensus = HashMap<(Option<String>, String), Option<Expr>>;

/// True when `value` is a scalar literal whose natural type agrees with the
/// const's annotation (or there is none), so inlining it elsewhere cannot
/// change its type.
fn scalar_literal_matches(value: &Expr, ty: Option<&Type>) -> bool {
    let annotated = |names: &[&str]| match ty {
        None => true,
        Some(Type::Simple(name)) => names.contains(&name.as_str()),
        Some(_) => false,
    };
    match value {
        Expr::String(_) => annotated(&["text", "str", "String"]),
        Expr::FString { parts, .. } => {
            parts.iter().all(|part| matches!(part, FStringPart::Literal(_))) && annotated(&["text", "str", "String"])
        }
        Expr::Integer(_) => annotated(&["i64", "int"]),
        Expr::Float(_) => annotated(&["f64", "float"]),
        Expr::Bool(_) => annotated(&["bool"]),
        Expr::TypedInteger(..) | Expr::TypedFloat(..) | Expr::TypedString(..) => ty.is_none(),
        Expr::Unary { operand, .. } => {
            ty.is_none() && matches!(operand.as_ref(), Expr::Integer(_) | Expr::Float(_))
        }
        _ => false,
    }
}

/// The literal a call site may inline for a global declared `: ty = value`:
/// `value` itself when its natural type is the annotation, or, for a plain
/// integer under a narrower or unsigned integer annotation (`: u64 = 268435456`),
/// the same value as a typed literal (`268435456u64`) when it is in range, so
/// the inlined literal keeps the declared type. Anything else is `None`.
fn inlinable_literal(value: &Expr, ty: Option<&Type>) -> Option<Expr> {
    if scalar_literal_matches(value, ty) {
        return Some(value.clone());
    }
    let (Expr::Integer(v), Some(Type::Simple(name))) = (value, ty) else {
        return None;
    };
    let (suffix, min, max) = match name.as_str() {
        // A plain integer literal is never negative: `-5` parses as a unary
        // minus, which stays rejected under any annotation.
        "i8" => (NumericSuffix::I8, 0, i8::MAX as i64),
        "i16" => (NumericSuffix::I16, 0, i16::MAX as i64),
        "i32" => (NumericSuffix::I32, 0, i32::MAX as i64),
        "u8" => (NumericSuffix::U8, 0, u8::MAX as i64),
        "u16" => (NumericSuffix::U16, 0, u16::MAX as i64),
        "u32" => (NumericSuffix::U32, 0, u32::MAX as i64),
        "u64" => (NumericSuffix::U64, 0, i64::MAX),
        _ => return None,
    };
    (min..=max).contains(v).then(|| Expr::TypedInteger(*v, suffix))
}

/// Literal of an immutable module `val NAME[: T] = <literal>`: a plain
/// identifier binding (not `var`, ghost, suspend `~=`, or GPU-shared), whose
/// annotation is on the statement or on a typed pattern.
fn val_literal(l: &LetStmt) -> Option<Expr> {
    if !matches!(l.mutability, Mutability::Immutable)
        || l.is_ghost
        || l.is_suspend
        || !matches!(l.storage_class, StorageClass::Auto)
    {
        return None;
    }
    let ty = match &l.pattern {
        Pattern::Identifier(_) => l.ty.as_ref(),
        Pattern::Typed { pattern, ty } if matches!(pattern.as_ref(), Pattern::Identifier(_)) && l.ty.is_none() => {
            Some(ty)
        }
        _ => return None,
    };
    inlinable_literal(l.value.as_ref()?, ty)
}

/// Census of every module-global declaration's owning module(s), colliding or
/// not. Must run BEFORE `module_with_owner_qualified_globals` renames
/// colliding declarations.
pub(crate) fn all_global_owners(items: &[Node]) -> FlattenGlobalOwners {
    let mut owners: FlattenGlobalOwners = HashMap::new();
    for (_, name, owner) in declaration_owners(items) {
        owners.entry(name.to_string()).or_default().push(owner);
    }
    owners
}

/// Census of literal consts per owner. Must run on the module BEFORE
/// `module_with_owner_qualified_globals` renames colliding declarations.
pub(crate) fn const_literal_census(items: &[Node]) -> ConstLiteralCensus {
    let mut census = ConstLiteralCensus::new();
    for (index, name, owner) in declaration_owners(items) {
        let literal = match &items[index] {
            Node::Const(c) => inlinable_literal(&c.value, c.ty.as_ref()),
            Node::Let(l) => val_literal(l),
            _ => None,
        };
        census
            .entry((owner, name.to_string()))
            .and_modify(|existing| *existing = None)
            .or_insert(literal);
    }
    census
}

/// Defaults of an IMPORTED callable's `params` (free function, or a method's
/// user parameters) as an omitting call site may lower them. A default that is
/// a bare name of a scalar-literal `const` (or immutable `val`) declared by the callable's own file
/// (`own_consts`, the census of `items`) is replaced by that literal, so the
/// slot takes the value the CALLEE's scope gives the name. A sibling parameter
/// or a function of that name shadows the const; a non-literal or duplicated
/// const, and a const the file merely imports, are kept verbatim and stay
/// subject to `is_fillable_default` (rejected).
/// Local twin (callee in the unit being lowered, imports followed):
/// `Lowerer::call_site_defaults` in `module_pass.rs`; keep the guards in step.
pub(crate) fn imported_call_site_defaults(
    items: &[Node],
    own_consts: &ConstLiteralCensus,
    params: &[simple_parser::ast::Parameter],
) -> Vec<Option<Expr>> {
    params
        .iter()
        .map(|param| match &param.default {
            Some(Expr::Identifier(name))
                if !params.iter().any(|other| other.name == *name)
                    && !items.iter().any(|item| matches!(item, Node::Function(f) if f.name == *name)) =>
            {
                own_consts.get(&(None, name.clone())).cloned().flatten().or_else(|| param.default.clone())
            }
            default => default.clone(),
        })
        .collect()
}
/// Rename every colliding flattened global to its owner-exact symbol.
///
/// Include globals sharing a name with a C alias so data loads and alias
/// references continue to reach their own symbols after flattening.
pub(crate) fn module_with_owner_qualified_globals(
    ast_module: &Module,
) -> Option<(Module, FlattenGlobalOwners, HashMap<String, Option<String>>, HashSet<String>)> {
    let declarations = declaration_owners(&ast_module.items);
    let mut owners: FlattenGlobalOwners = HashMap::new();
    for (_, name, owner) in &declarations {
        owners.entry((*name).to_string()).or_default().push(owner.clone());
    }
    let extern_names: HashSet<String> = ast_module
        .items
        .iter()
        .filter_map(|item| match item {
            Node::Extern(ext) => super::extern_attribute_link_target(&ext.attributes)
                .filter(|target| target != &ext.name && owners.contains_key(&ext.name))
                .map(|_| ext.name.clone()),
            _ => None,
        })
        .collect();
    owners.retain(|name, list| extern_names.contains(name) || list.iter().any(|owner| owner != &list[0]));
    if owners.is_empty() {
        return None;
    }

    let mut renames: Vec<(usize, String)> = Vec::new();
    let mut symbol_owners: HashMap<String, Option<String>> = HashMap::new();
    for (index, name, owner) in &declarations {
        let Some(list) = owners.get(*name) else {
            continue;
        };
        let symbol = flattened_global_symbol(list, owner.as_deref(), name, extern_names.contains(*name));
        symbol_owners.insert(symbol.clone(), owner.clone());
        if symbol != *name {
            renames.push((*index, symbol));
        }
    }

    let mut module = ast_module.clone();
    for (index, symbol) in renames {
        match &mut module.items[index] {
            Node::Let(l) => rename_pattern(&mut l.pattern, symbol),
            Node::Const(c) => c.name = symbol,
            Node::Static(s) => s.name = symbol,
            _ => {}
        }
    }
    Some((module, owners, symbol_owners, extern_names))
}
