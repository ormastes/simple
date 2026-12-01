//! `impl Trait for Type:` conformance: every abstract trait method must be
//! defined INSIDE the impl block.
//!
//! A method of the same name in the class body (or an inherent `impl Type:`)
//! is not a trait implementation. The interpreter rejects such an impl when it
//! registers it (`interpreter_eval.rs`, "does not implement required method"),
//! and the self-hosted checker does the same (`src/compiler/25.traits/trait_impl.spl`).
//! HIR lowering used to accept it and publish a `HirImpl` without that method;
//! MIR then built a vtable with a `None` slot and the JIT core-dumped on the
//! first call through a trait-typed receiver.
//! doc/08_tracking/bug/seed_jit_trait_method_in_class_body_vtable_hole_2026-12-01.md
//!
//! Mirrors the interpreter: only abstract methods are required (an
//! unoverridden default is fine), and same-named trait declarations are all
//! candidates — the impl conforms when ANY of them is satisfied. Arity is out
//! of scope here.

use std::collections::HashSet;

use simple_parser::ast::{Node, TraitDef};

use crate::hir::lower::error::{LowerError, LowerResult};

/// Abstract methods of `trait_def` that `impl_method_names` does not define,
/// in declaration order.
fn missing_abstract_methods<'a>(trait_def: &'a TraitDef, impl_method_names: &HashSet<&str>) -> Vec<&'a str> {
    trait_def
        .methods
        .iter()
        .filter(|m| m.is_abstract && !impl_method_names.contains(m.name.as_str()))
        .map(|m| m.name.as_str())
        .collect()
}

/// Fail when `selected` (the trait lowering resolved for this impl) leaves an
/// abstract method unimplemented and no other same-named trait in `items` is
/// satisfied. The message is the interpreter's, byte for byte.
pub(super) fn check_trait_impl_conformance(
    items: &[Node],
    selected: &TraitDef,
    trait_name: &str,
    type_name: &str,
    impl_method_names: &HashSet<&str>,
) -> LowerResult<()> {
    let missing = missing_abstract_methods(selected, impl_method_names);
    if missing.is_empty() {
        return Ok(());
    }
    let other_candidate_satisfied = items.iter().any(|item| {
        matches!(item, Node::Trait(t) if t.name == trait_name
            && missing_abstract_methods(t, impl_method_names).is_empty())
    });
    if other_candidate_satisfied {
        return Ok(());
    }
    let messages: Vec<String> = missing
        .iter()
        .map(|method| {
            format!(
                "type `{}` does not implement required method `{}` from trait `{}`",
                type_name, method, trait_name
            )
        })
        .collect();
    Err(LowerError::TraitConformance(messages.join("; ")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_parser::Parser;

    fn parse(src: &str) -> Vec<Node> {
        Parser::new(src).parse().expect("parse").items
    }

    fn first_trait(items: &[Node]) -> &TraitDef {
        items
            .iter()
            .find_map(|i| match i {
                Node::Trait(t) => Some(t),
                _ => None,
            })
            .expect("trait")
    }

    #[test]
    fn class_body_method_does_not_satisfy_trait() {
        let items = parse("trait Back:\n    fn get_px() -> i64\n    fn tag() -> i64\n");
        let names: HashSet<&str> = ["tag"].into_iter().collect();
        let err = check_trait_impl_conformance(&items, first_trait(&items), "Back", "A", &names)
            .expect_err("missing abstract method must be rejected");
        assert_eq!(
            err.to_string(),
            "type `A` does not implement required method `get_px` from trait `Back`"
        );
    }

    #[test]
    fn unoverridden_default_method_is_not_required() {
        let items = parse("trait Back:\n    fn get_px() -> i64\n    fn tag() -> i64:\n        7\n");
        let names: HashSet<&str> = ["get_px"].into_iter().collect();
        assert!(check_trait_impl_conformance(&items, first_trait(&items), "Back", "A", &names).is_ok());
    }

    #[test]
    fn any_satisfied_same_named_candidate_accepts() {
        // Two same-named traits (e.g. flattened from different modules): the
        // first leaves `sector_count` abstract, the second gives it a default.
        let items = parse(
            "trait Dev:\n    fn read() -> i64\n    fn sector_count() -> i64\n\
             trait Dev:\n    fn read() -> i64\n    fn sector_count() -> i64:\n        0\n",
        );
        let names: HashSet<&str> = ["read"].into_iter().collect();
        assert!(check_trait_impl_conformance(&items, first_trait(&items), "Dev", "D", &names).is_ok());
    }

    #[test]
    fn every_missing_method_is_reported() {
        let items = parse("trait Back:\n    fn a() -> i64\n    fn b() -> i64\n");
        let names: HashSet<&str> = HashSet::new();
        let err = check_trait_impl_conformance(&items, first_trait(&items), "Back", "A", &names)
            .expect_err("rejected");
        let text = err.to_string();
        assert!(text.contains("method `a`") && text.contains("method `b`"), "{text}");
    }
}
