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
//! Mirrors the interpreter (`interpreter_eval.rs`): only abstract methods are
//! required (an unoverridden default is fine), receiver-normalized arity must
//! match for every implemented method, and same-named trait declarations are
//! all candidates — the impl conforms when ANY of them is satisfied. When no
//! candidate conforms, problems are reported against the closest candidate
//! (fewest missing/arity problems).

use std::collections::{HashMap, HashSet};

use simple_parser::ast::{FunctionDef, Node, TraitDef};

use crate::hir::lower::error::{LowerError, LowerResult};

fn trait_conformance_arity(f: &FunctionDef) -> usize {
    f.params.iter().filter(|p| p.name != "self" && p.name != "me").count()
}

/// Conformance problems (missing abstract methods and receiver-normalized arity
/// mismatches) of `impl_methods_by_name` against `trait_def`, in declaration order.
fn trait_conformance_problems(
    trait_def: &TraitDef,
    trait_name: &str,
    type_name: &str,
    impl_method_names: &HashSet<&str>,
    impl_methods_by_name: &HashMap<&str, &FunctionDef>,
) -> Vec<String> {
    let mut problems = Vec::new();
    for trait_method in &trait_def.methods {
        let name = trait_method.name.as_str();
        if let Some(impl_method) = impl_methods_by_name.get(name) {
            let declared = trait_conformance_arity(trait_method);
            let implemented = trait_conformance_arity(impl_method);
            if declared != implemented {
                problems.push(format!(
                    "type `{}` implements method `{}` from trait `{}` with {} parameter(s), but the trait declares {}",
                    type_name, trait_method.name, trait_name, implemented, declared
                ));
            }
        } else if !impl_method_names.contains(name) && trait_method.is_abstract {
            problems.push(format!(
                "type `{}` does not implement required method `{}` from trait `{}`",
                type_name, trait_method.name, trait_name
            ));
        }
    }
    problems
}

/// Return the satisfied trait definition for `impl_methods` (preferring
/// `selected` when satisfied, otherwise the best-overlapping satisfied
/// same-named candidate in `items`), or fail with the interpreter's exact
/// message against the closest candidate when no candidate is satisfied.
pub(super) fn resolve_conforming_trait<'a>(
    items: &'a [Node],
    selected: &'a TraitDef,
    trait_name: &str,
    type_name: &str,
    impl_method_names: &HashSet<&str>,
    impl_methods: &[FunctionDef],
) -> LowerResult<&'a TraitDef> {
    let impl_methods_by_name: HashMap<&str, &FunctionDef> =
        impl_methods.iter().map(|m| (m.name.as_str(), m)).collect();
    let selected_problems =
        trait_conformance_problems(selected, trait_name, type_name, impl_method_names, &impl_methods_by_name);
    if selected_problems.is_empty() {
        return Ok(selected);
    }
    let mut best_problems: Vec<String> = selected_problems;
    let mut satisfied: Vec<&'a TraitDef> = Vec::new();
    for item in items {
        let Node::Trait(t) = item else { continue };
        if t.name != trait_name || std::ptr::eq(t, selected) {
            continue;
        }
        let problems = trait_conformance_problems(t, trait_name, type_name, impl_method_names, &impl_methods_by_name);
        if problems.is_empty() {
            satisfied.push(t);
        } else if problems.len() < best_problems.len() {
            best_problems = problems;
        }
    }
    if let Some(best) = super::module_pass::select_impl_trait_by_overlap(&satisfied, impl_method_names) {
        return Ok(best);
    }
    Err(LowerError::TraitConformance(best_problems.join("; ")))
}

/// Fail when `selected` (the trait lowering resolved for this impl) fails
/// conformance and no other same-named trait in `items` is satisfied.
/// The message matches the interpreter, byte for byte.
pub(super) fn check_trait_impl_conformance(
    items: &[Node],
    selected: &TraitDef,
    trait_name: &str,
    type_name: &str,
    impl_method_names: &HashSet<&str>,
    impl_methods: &[FunctionDef],
) -> LowerResult<()> {
    resolve_conforming_trait(items, selected, trait_name, type_name, impl_method_names, impl_methods).map(|_| ())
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

    fn parse_impl_methods(src: &str) -> Vec<FunctionDef> {
        parse(src)
            .into_iter()
            .find_map(|i| match i {
                Node::Impl(im) => Some(im.methods),
                _ => None,
            })
            .expect("impl")
    }

    #[test]
    fn class_body_method_does_not_satisfy_trait() {
        let items = parse("trait Back:\n    fn get_px() -> i64\n    fn tag() -> i64\n");
        let names: HashSet<&str> = ["tag"].into_iter().collect();
        let err = check_trait_impl_conformance(&items, first_trait(&items), "Back", "A", &names, &[])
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
        assert!(check_trait_impl_conformance(&items, first_trait(&items), "Back", "A", &names, &[]).is_ok());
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
        assert!(check_trait_impl_conformance(&items, first_trait(&items), "Dev", "D", &names, &[]).is_ok());
        let resolved = resolve_conforming_trait(&items, first_trait(&items), "Dev", "D", &names, &[])
            .expect("must resolve to satisfied candidate");
        let sector = resolved
            .methods
            .iter()
            .find(|m| m.name == "sector_count")
            .expect("sector_count");
        assert!(
            !sector.is_abstract,
            "resolved trait must be the satisfied candidate with default sector_count, not the abstract one"
        );
    }

    #[test]
    fn every_missing_method_is_reported() {
        let items = parse("trait Back:\n    fn a() -> i64\n    fn b() -> i64\n");
        let names: HashSet<&str> = HashSet::new();
        let err = check_trait_impl_conformance(&items, first_trait(&items), "Back", "A", &names, &[])
            .expect_err("rejected");
        let text = err.to_string();
        assert!(text.contains("method `a`") && text.contains("method `b`"), "{text}");
    }

    #[test]
    fn arity_mismatch_is_rejected_with_interpreter_message() {
        let items = parse("trait Back:\n    fn get_px(x: i64) -> i64\n");
        let methods = parse_impl_methods("impl Back for A:\n    fn get_px() -> i64:\n        1\n");
        let names: HashSet<&str> = ["get_px"].into_iter().collect();
        let err = check_trait_impl_conformance(&items, first_trait(&items), "Back", "A", &names, &methods)
            .expect_err("arity mismatch must be rejected");
        assert_eq!(
            err.to_string(),
            "type `A` implements method `get_px` from trait `Back` with 0 parameter(s), but the trait declares 1"
        );
    }

    #[test]
    fn split_name_and_arity_across_same_named_candidates_does_not_pass() {
        // Candidate 1 matches arity on `f` but misses `g`; Candidate 2 lacks `g` requirement
        // but mismatches arity on `f`. Neither candidate conforms completely.
        let items = parse(
            "trait Dev:\n    fn f(x: i64) -> i64\n    fn g() -> i64\n\
             trait Dev:\n    fn f() -> i64\n",
        );
        let methods = parse_impl_methods("impl Dev for D:\n    fn f(x: i64) -> i64:\n        x\n");
        let names: HashSet<&str> = ["f"].into_iter().collect();
        assert!(check_trait_impl_conformance(&items, first_trait(&items), "Dev", "D", &names, &methods).is_err());
    }

    #[test]
    fn reports_against_closest_same_named_candidate() {
        // `selected` (first) is missing 2 methods (`a`, `b`), while second candidate is
        // missing only 1 (`c`). Closest candidate wins.
        let items = parse(
            "trait Dev:\n    fn a() -> i64\n    fn b() -> i64\n\
             trait Dev:\n    fn tag() -> i64\n    fn c() -> i64\n",
        );
        let methods = parse_impl_methods("impl Dev for D:\n    fn tag() -> i64:\n        1\n");
        let names: HashSet<&str> = ["tag"].into_iter().collect();
        let err = check_trait_impl_conformance(&items, first_trait(&items), "Dev", "D", &names, &methods)
            .expect_err("must reject");
        assert_eq!(
            err.to_string(),
            "type `D` does not implement required method `c` from trait `Dev`"
        );
    }
}
