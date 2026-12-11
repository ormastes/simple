//! Cold native builds must print the same value whether a declaration and its
//! use live in one module or in two.
//!
//! Found by the object-cache warm-vs-cold probes (2026-12-09,
//! `doc/08_tracking/bug/seed_native_cross_module_wrong_values_found_by_cache_probes_2026-12-09.md`):
//! these are COLD builds in fresh caches, so the object cache plays no part.
//! Each case builds the single-module form and the split form and compares
//! both with the expected value printed by `cons__consume()`.

#![cfg(target_os = "linux")]

use super::object_cache_slice_tests::{run_consume, Fixture};

const OTHER: &str = "fn other_value() -> i64:\n    return 5\n";

fn cold(files: &[(&str, &str)]) -> String {
    let fixture = Fixture::new(files);
    fixture.build("cold");
    run_consume(&fixture, "cold")
}

fn cold_build_error(files: &[(&str, &str)]) -> String {
    let fixture = Fixture::new(files);
    match fixture.try_build("cold") {
        Ok(_) => String::new(),
        Err(err) => err,
    }
}

/// An inherited trait default method called from a module other than the
/// impl's module printed 3 (the nil tag); inside the impl module it printed 7.
#[cfg(target_os = "linux")]
#[test]
fn trait_default_method_called_cross_module_takes_the_default_body() {
    let tr = "trait Coder:\n    fn code(self) -> i64:\n        return 7\n";
    let pt = "struct Pt:\n    x: i64\n\nimpl Coder for Pt:\n    fn other(self) -> i64:\n        return 1\n\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n";
    let call = "fn consume() -> i64:\n    val p = make_pt()\n    return p.code() as i64\n";
    let single = format!("{tr}\n{pt}\n{call}");
    assert_eq!(cold(&[("cons", single.as_str()), ("other", OTHER)]), "consume=7", "single module");
    let prov = format!("use tr.{{Coder}}\n\n{pt}");
    let cons = format!("use prov.{{make_pt, Pt}}\nuse tr.{{Coder}}\n\n{call}");
    assert_eq!(
        cold(&[("tr", tr), ("prov", prov.as_str()), ("cons", cons.as_str()), ("other", OTHER)]),
        "consume=7",
        "trait, impl and caller in three modules"
    );
    let cons_with_impl = format!("use tr.{{Coder}}\n\n{pt}\n{call}");
    assert_eq!(
        cold(&[("tr", tr), ("cons", cons_with_impl.as_str()), ("other", OTHER)]),
        "consume=7",
        "caller in the impl module, trait elsewhere"
    );
    let prov2 = format!("{tr}\n{pt}");
    let cons2 = format!("use prov.{{make_pt, Pt, Coder}}\n\n{call}");
    assert_eq!(cold(&[("prov", prov2.as_str()), ("cons", cons2.as_str()), ("other", OTHER)]), "consume=7", "trait and impl together, caller elsewhere");
    // The two other ways a type takes a trait's defaults: a struct trait
    // header and a `class ... with Trait`.
    for owner in ["struct Pt(Coder):\n    x: i64\n", "class Pt with Coder:\n    x: i64\n"] {
        let prov = format!("use tr.{{Coder}}\n\n{owner}\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n");
        assert_eq!(
            cold(&[("tr", tr), ("prov", prov.as_str()), ("cons", cons.as_str()), ("other", OTHER)]),
            "consume=7",
            "{owner}"
        );
    }
}

/// A trait default returning `f64` is inherited the same way by all three
/// forms: before the import loader registered the inherited signature for the
/// struct-header and class-with forms, the caller read the raw f64 bits.
#[cfg(target_os = "linux")]
#[test]
fn inherited_f64_trait_default_called_cross_module_in_all_three_forms() {
    let tr = "trait Coder:\n    fn code(self) -> f64:\n        return 7.5\n";
    let call = "fn consume() -> i64:\n    val p = make_pt()\n    return (p.code() * 2.0) as i64\n";
    let cons = format!("use prov.{{make_pt, Pt}}\nuse tr.{{Coder}}\n\n{call}");
    for owner in [
        "struct Pt:\n    x: i64\n\nimpl Coder for Pt:\n    fn a(self) -> i64:\n        return 1\n",
        "struct Pt(Coder):\n    x: i64\n",
        "class Pt with Coder:\n    x: i64\n",
    ] {
        let prov = format!("use tr.{{Coder}}\n\n{owner}\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n");
        assert_eq!(
            cold(&[("tr", tr), ("prov", prov.as_str()), ("cons", cons.as_str()), ("other", OTHER)]),
            "consume=15",
            "{owner}"
        );
    }
}

/// A method the type defines itself -- in an inherent `impl T` or its class
/// body -- wins over a same-named trait default the trait impl does not
/// override, across modules as in one: the inherited row must not replace its
/// return type or its parameter defaults.
#[cfg(target_os = "linux")]
#[test]
fn own_method_named_like_a_trait_default_wins_across_modules() {
    let tr = "trait Coder:\n    fn code(self) -> i64:\n        return 7\n";
    let timpl = "impl Coder for Pt:\n    fn zz(self) -> i64:\n        return 1\n";
    let mk = "fn make_pt() -> Pt:\n    return Pt(x: 1)\n";
    let callf = "fn consume() -> i64:\n    val p = make_pt()\n    return (p.code() * 2.0) as i64\n";
    let calli = "fn consume() -> i64:\n    val p = make_pt()\n    return p.code() as i64\n";
    for (own, call, want) in [
        ("struct Pt:\n    x: i64\n\nimpl Pt:\n    fn code(self) -> f64:\n        return 2.5\n", callf, "consume=5"),
        ("class Pt:\n    x: i64\n    fn code(self) -> f64:\n        return 2.5\n", callf, "consume=5"),
        ("struct Pt:\n    x: i64\n\nimpl Pt:\n    fn code(self, k: i64 = 5) -> i64:\n        return 9 + k\n", calli, "consume=14"),
    ] {
        let single = format!("{tr}\n{own}\n{timpl}\n{mk}\n{call}");
        assert_eq!(cold(&[("cons", single.as_str()), ("other", OTHER)]), want, "single module: {own}");
        let prov = format!("use tr.{{Coder}}\n\n{own}\n{timpl}\n{mk}");
        let cons = format!("use prov.{{make_pt, Pt}}\n\n{call}");
        assert_eq!(
            cold(&[("tr", tr), ("prov", prov.as_str()), ("cons", cons.as_str()), ("other", OTHER)]),
            want,
            "cross module: {own}"
        );
    }
}

/// An UNRELATED same-named type in another module does not take the default
/// away: its own `Pt.code` belongs to that module only. Keying the own-method
/// check on the bare `Pt.code` made the caller of b's `Pt` call a's method
/// (100, or a's `f64` bits through the default's `i64` signature), and when
/// both `Pt`s inherit the default the second one lost its row (101, a's
/// `base()`, instead of 11).
#[cfg(target_os = "linux")]
#[test]
fn same_named_type_in_another_module_keeps_its_own_trait_default() {
    let tr = "trait Coder:\n    fn code(self) -> i64:\n        return 7\n";
    let b = "use tr.{Coder}\n\nstruct Pt:\n    x: i64\n\nimpl Coder for Pt:\n    fn zz(self) -> i64:\n        return 1\n\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n";
    let cons = "use b.{make_pt, Pt}\n\nfn consume() -> i64:\n    val p = make_pt()\n    return p.code() as i64\n";
    for a_code in ["    fn code(self) -> i64:\n        return 100\n", "    fn code(self) -> f64:\n        return 2.5\n"] {
        let a = format!("struct Pt:\n    y: i64\n    z: i64\n\nimpl Pt:\n{a_code}\nfn make_a() -> Pt:\n    return Pt(y: 1, z: 2)\n");
        assert_eq!(
            cold(&[("tr", tr), ("a", a.as_str()), ("b", b), ("cons", cons), ("other", OTHER)]),
            "consume=7",
            "unrelated a.Pt with {a_code}"
        );
    }
    let trs = "trait Coder:\n    fn base(self) -> i64\n    fn code(self) -> i64:\n        return self.base() + 1\n";
    let a2 = "use tr.{Coder}\n\nstruct Pt:\n    y: i64\n\nimpl Coder for Pt:\n    fn base(self) -> i64:\n        return 100\n\nfn make_a() -> Pt:\n    return Pt(y: 1)\n";
    let b2 = "use tr.{Coder}\n\nstruct Pt:\n    x: i64\n\nimpl Coder for Pt:\n    fn base(self) -> i64:\n        return 10\n\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n";
    assert_eq!(
        cold(&[("tr", trs), ("a", a2), ("b", b2), ("cons", cons), ("other", OTHER)]),
        "consume=11",
        "both same-named types inherit the default"
    );
}

/// The trait impl lives in a THIRD module (`c`: `use b.{Pt}` then
/// `impl Coder for Pt`) and the type's declaring module `b` defines its own
/// `code`. The own method wins whether or not another module declares a
/// same-named `Pt`, and for an `f64` own method the caller importing `c` must
/// not read it through the default's `i64` signature (it printed
/// 9223372036854775807; with a second `Pt` declared, the default replaced the
/// own method: 7 instead of 50, 14 instead of 5).
#[cfg(target_os = "linux")]
#[test]
fn trait_impl_in_a_third_module_keeps_the_declaring_modules_own_method() {
    let tr = "trait Coder:\n    fn code(self) -> i64:\n        return 7\n";
    let a_plain = "struct Pt:\n    y: i64\n    z: i64\n\nfn make_a() -> Pt:\n    return Pt(y: 1, z: 2)\n";
    let c_impl = "use b.{Pt}\nuse tr.{Coder}\n\nimpl Coder for Pt:\n    fn zz(self) -> i64:\n        return 1\n";
    let b_own = "struct Pt:\n    x: i64\n\nimpl Pt:\n    fn code(self) -> i64:\n        return 50\n\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n";
    let b_ownf = "struct Pt:\n    x: i64\n\nimpl Pt:\n    fn code(self) -> f64:\n        return 2.5\n\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n";
    let cons = "use b.{make_pt, Pt}\nuse c.*\n\nfn consume() -> i64:\n    val p = make_pt()\n    return p.code() as i64\n";
    let consf = "use b.{make_pt, Pt}\nuse c.*\n\nfn consume() -> i64:\n    val p = make_pt()\n    return (p.code() * 2.0) as i64\n";
    for (b, call, want) in [(b_own, cons, "consume=50"), (b_ownf, consf, "consume=5")] {
        assert_eq!(
            cold(&[("tr", tr), ("b", b), ("c", c_impl), ("cons", call), ("other", OTHER)]),
            want,
            "unique Pt: {b}"
        );
        assert_eq!(
            cold(&[("tr", tr), ("a", a_plain), ("b", b), ("c", c_impl), ("cons", call), ("other", OTHER)]),
            want,
            "Pt also declared in a: {b}"
        );
    }
}

/// The importer binds `Pt.code` through the trait's default, so an edit of
/// that default's signature must rebuild the caller even though the caller
/// never names the trait.
#[cfg(target_os = "linux")]
#[test]
fn inherited_trait_default_signature_edit_recompiles_the_caller() {
    let tr = "trait Coder:\n    fn code(self) -> i64:\n        return 7\n\nfn tr_value() -> i64:\n    return 0\n";
    let prov = "use tr.{Coder}\n\nstruct Pt:\n    x: i64\n\nimpl Coder for Pt:\n    fn other(self) -> i64:\n        return 1\n\nfn make_pt() -> Pt:\n    return Pt(x: 1)\n";
    let cons = "use prov.{make_pt, Pt}\n\nfn consume() -> i64:\n    val p = make_pt()\n    return p.code() as i64\n";
    super::object_cache_slice_tests::assert_warm_rebuild_matches_cold(
        &[("tr", tr), ("prov", prov), ("cons", cons), ("other", OTHER)],
        "tr",
        "fn code(self) -> i64:\n        return 7",
        "fn code(self) -> f64:\n        return 7.5",
        &["cons", "prov", "tr"],
        "consume=7",
        "consume=7",
    );
}

/// An int argument to an imported static method's f64 parameter printed 0;
/// int->f64 is allowed on every backend (owner decision 2026-11-13).
#[cfg(target_os = "linux")]
#[test]
fn int_argument_to_cross_module_static_f64_parameter_is_converted() {
    let pt = "struct Pt:\n    x: i64\n\nimpl Pt:\n    static fn mk(k: f64) -> i64:\n        return (k * 2.0) as i64\n";
    for arg in ["3", "3.0"] {
        let call = format!("fn consume() -> i64:\n    return Pt.mk({arg})\n");
        let single = format!("{pt}\n{call}");
        assert_eq!(cold(&[("cons", single.as_str()), ("other", OTHER)]), "consume=6", "single module, arg {arg}");
        let cons = format!("use prov.{{Pt}}\n\n{call}");
        assert_eq!(cold(&[("prov", pt), ("cons", cons.as_str()), ("other", OTHER)]), "consume=6", "cross module, arg {arg}");
    }
}

/// `val B = 2` as the default of an f64 field printed 0 in one module (the
/// cross-module form already printed 4).
#[cfg(target_os = "linux")]
#[test]
fn int_global_into_f64_field_default_is_converted() {
    let pt = "val B = 2\n\nstruct Pt:\n    pub x: i64\n    pub y: f64 = B\n";
    let call = "fn consume() -> i64:\n    val p = Pt(x: 1)\n    return (p.y * 2.0) as i64\n";
    let single = format!("{pt}\n{call}");
    assert_eq!(cold(&[("cons", single.as_str()), ("other", OTHER)]), "consume=4", "single module");
    let cons = format!("use prov.{{Pt}}\n\n{call}");
    assert_eq!(cold(&[("prov", pt), ("cons", cons.as_str()), ("other", OTHER)]), "consume=4", "cross module");
}

/// `val B = 1.5` as the default of an i64 field emitted raw f64 bits cross
/// module and 0 locally. float->int is a type error (owner decision
/// 2026-11-24), so both forms must fail to build.
#[cfg(target_os = "linux")]
#[test]
fn float_global_into_int_field_default_is_a_compile_error() {
    let pt = "val B = 1.5\n\nstruct Pt:\n    x: i64\n    y: i64 = B\n";
    let call = "fn consume() -> i64:\n    val p = Pt(x: 1)\n    return p.y\n";
    let single = format!("{pt}\n{call}");
    let err = cold_build_error(&[("cons", single.as_str()), ("other", OTHER)]);
    assert!(err.contains("field default"), "single module must not build: {err:?}");
    let cons = format!("use prov.{{Pt}}\n\n{call}");
    let err = cold_build_error(&[("prov", pt), ("cons", cons.as_str()), ("other", OTHER)]);
    assert!(err.contains("field default"), "cross module must not build: {err:?}");
}

/// A `var` global as a field default printed 1 cross module and 11 locally.
/// A mutable global is not a call-site constant; parameter defaults already
/// reject it, so field defaults do too.
#[cfg(target_os = "linux")]
#[test]
fn var_global_field_default_is_a_compile_error() {
    let pt = "var B = 11\n\nstruct Pt:\n    x: i64\n    y: i64 = B\n";
    let call = "fn consume() -> i64:\n    val p = Pt(x: 1)\n    return p.y\n";
    let single = format!("{pt}\n{call}");
    let err = cold_build_error(&[("cons", single.as_str()), ("other", OTHER)]);
    assert!(err.contains("field default"), "single module must not build: {err:?}");
    let cons = format!("use prov.{{Pt}}\n\n{call}");
    let err = cold_build_error(&[("prov", pt), ("cons", cons.as_str()), ("other", OTHER)]);
    assert!(err.contains("field default"), "cross module must not build: {err:?}");
}
