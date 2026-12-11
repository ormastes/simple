//! E1003: a `T?` used where a function declared `-> T` (`T` a generic
//! parameter) returns its payload. `T` erases to `any` in the seed, so the
//! concrete `-> i64` check (`validate_declared_return_type`) never saw it.
//! Owner rule: an optional is used as its payload only when explicitly
//! unwrapped or presence-guarded.

use super::parse_and_lower;

fn lower_err(source: &str) -> String {
    match parse_and_lower(source) {
        Ok(_) => panic!("expected HIR lowering error, succeeded for:\n{source}"),
        Err(e) => e.to_string(),
    }
}

#[test]
fn generic_option_into_payload_return_is_e1003() {
    let cases = [
        ("tail", "fn g<T>(o: T?) -> T:\n    o\n"),
        ("explicit return", "fn g<T>(o: T?, d: T) -> T:\n    return o\n"),
        ("tail if arm", "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if k:\n        o\n    else:\n        d\n"),
        ("guard on another name", "fn g<T>(o: T?, p: T?, d: T) -> T:\n    if p.?:\n        return o\n    d\n"),
        ("after guarded block", "fn g<T>(o: T?, d: T) -> T:\n    if o.?:\n        val x = 1\n    o\n"),
        ("Option<T> spelling", "fn g<T>(o: Option<T>) -> T:\n    o\n"),
        ("generic method field", "class Holder<T>:\n    v: T?\n    fn get() -> T:\n        self.v\n"),
    ];
    for (label, src) in cases {
        let msg = lower_err(src);
        assert!(
            msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && msg.contains("returns an optional"),
            "{label}: expected E1003 generic optional return, got: {msg}"
        );
    }
}

#[test]
fn generic_option_return_accepts_guarded_and_unwrapped_values() {
    let cases = [
        ("presence guard return", "fn g<T>(o: T?, d: T) -> T:\n    if o.?:\n        return o\n    d\n"),
        ("presence guard tail", "fn g<T>(o: T?, d: T) -> T:\n    if o.?:\n        o\n    else:\n        d\n"),
        ("is_some guard", "fn g<T>(o: T?, d: T) -> T:\n    if o.is_some():\n        return o\n    d\n"),
        ("absence else arm", "fn g<T>(o: T?, d: T) -> T:\n    if o.is_none():\n        d\n    else:\n        o\n"),
        ("diverging absence guard", "fn g<T>(o: T?, d: T) -> T:\n    if o.is_none():\n        return d\n    o\n"),
        ("coalesce", "fn g<T>(o: T?, d: T) -> T:\n    o ?? d\n"),
        ("unwrap", "fn g<T>(o: T?) -> T:\n    o.unwrap()\n"),
        ("if val", "fn g<T>(o: T?, d: T) -> T:\n    if val v = o:\n        return v\n    d\n"),
        ("optional return slot", "fn g<T>(o: T?) -> T?:\n    o\n"),
        ("plain T", "fn g<T>(x: T) -> T:\n    x\n"),
        ("guarded method field", "class Holder<T>:\n    v: T?\n    d: T\n    fn get() -> T:\n        self.v ?? self.d\n"),
    ];
    for (label, src) in cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }
}
