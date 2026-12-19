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

#[test]
fn generic_option_return_accepts_divergence_elif_and_while_guards() {
    let cases = [
        ("panic guard", "fn g<T>(o: T?) -> T:\n    if o.is_none():\n        panic(\"none\")\n    o\n"),
        ("exit guard", "fn g<T>(o: T?) -> T:\n    if o.is_none():\n        exit(1)\n    o\n"),
        (
            "all branches return",
            "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if o.is_none():\n        if k:\n            return d\n        else:\n            panic(\"none\")\n    o\n",
        ),
        (
            "diverging guard with elif",
            "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if o.is_none():\n        return d\n    elif k:\n        val x = 1\n    o\n",
        ),
        ("elif presence guard", "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if k:\n        return d\n    elif o.?:\n        return o\n    d\n"),
        (
            "elif after absence test",
            "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if o.is_none():\n        return d\n    elif k:\n        return o\n    d\n",
        ),
        (
            "else after absence test and elif",
            "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if o.is_none():\n        d\n    elif k:\n        d\n    else:\n        o\n",
        ),
        ("while guard", "fn g<T>(o: T?, d: T) -> T:\n    while o.?:\n        return o\n    d\n"),
    ];
    for (label, src) in cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }
}

#[test]
fn generic_option_guard_ends_at_reassignment() {
    // `o` is a `var` of type `T?`; each case reassigns it after (or, in a
    // loop, around) the guard, so the returned `o` is unguarded again.
    // A `var` of a generic `T?` is itself rejected by W1003 after lowering;
    // E1003 fires during lowering first. Control: the same guarded `var`
    // without a reassignment passes E1003 and reaches only W1003.
    let control = lower_err("fn g<T>(p: T?, d: T) -> T:\n    var o = p\n    if o.?:\n        return o\n    d\n");
    assert!(
        control.contains("W1003") && !control.contains("returns an optional"),
        "guarded var control: expected only W1003, got: {control}"
    );
    let cases = [
        (
            "reassigned in guarded block",
            "fn g<T>(p: T?, q: T?, d: T) -> T:\n    var o = p\n    if o.?:\n        o = q\n        return o\n    d\n",
        ),
        (
            "reassigned after diverging guard",
            "fn g<T>(p: T?, q: T?, d: T) -> T:\n    var o = p\n    if o.is_none():\n        return d\n    o = q\n    o\n",
        ),
        (
            "reassigned in elif of diverging guard",
            "fn g<T>(p: T?, q: T?, d: T, k: bool) -> T:\n    var o = p\n    if o.is_none():\n        return d\n    elif k:\n        o = q\n    o\n",
        ),
        (
            "reassigned later in loop",
            "fn g<T>(p: T?, q: T?, d: T, k: bool) -> T:\n    var o = p\n    if o.is_none():\n        return d\n    while k:\n        if k:\n            return o\n        o = q\n    d\n",
        ),
        (
            "reassigned by a tuple target in guarded block",
            "fn g<T>(p: T?, q: T?, d: T) -> T:\n    var o = p\n    var x = 0\n    if o.?:\n        (o, x) = (q, 1)\n        return o\n    d\n",
        ),
        (
            "reassigned by a tuple target after diverging guard",
            "fn g<T>(p: T?, q: T?, d: T) -> T:\n    var o = p\n    var x = 0\n    if o.is_none():\n        return d\n    (x, o) = (1, q)\n    o\n",
        ),
        (
            "reassigned by a tuple target later in loop",
            "fn g<T>(p: T?, q: T?, d: T, k: bool) -> T:\n    var o = p\n    var x = 0\n    if o.is_none():\n        return d\n    while k:\n        if k:\n            return o\n        (o, x) = (q, 1)\n    d\n",
        ),
        ("not diverging: else falls through", "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if o.is_none():\n        if k:\n            return d\n    o\n"),
        ("elif presence guard is not else", "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if k:\n        d\n    elif o.?:\n        d\n    else:\n        o\n"),
        // The `else` after `elif val v = o` runs exactly when `o` is absent.
        (
            "else after elif val on the subject",
            "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if k:\n        return d\n    elif val v = o:\n        return v\n    else:\n        o\n",
        ),
        // Control falls out of `elif val v = o: return v` only when `o` is
        // absent: a diverging `elif val` is not an absence test.
        (
            "after a diverging elif val on the subject",
            "fn g<T>(o: T?, d: T, k: bool) -> T:\n    if k:\n        return d\n    elif val v = o:\n        return v\n    o\n",
        ),
        // A nested `if`/`elif` with no `else` falls through when neither
        // condition holds, so the absence branch does not diverge.
        (
            "nested if/elif without else",
            "fn g<T>(o: T?, d: T, j: bool, k: bool) -> T:\n    if o.is_none():\n        if j:\n            return d\n        elif k:\n            panic(\"none\")\n    o\n",
        ),
        (
            "nested if/elif without else inside a diverging elif",
            "fn g<T>(o: T?, d: T, j: bool, k: bool) -> T:\n    if j:\n        return d\n    elif o.is_none():\n        if k:\n            return d\n        elif j:\n            exit(1)\n    o\n",
        ),
    ];
    for (label, src) in cases {
        let msg = lower_err(src);
        assert!(
            msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && msg.contains("returns an optional"),
            "{label}: expected E1003 generic optional return, got: {msg}"
        );
    }
}

/// TODO 1222: field places (`self.v`) guard like bare names for the generic
/// E1003 path -- `if self.v.?:` / `is_some()` / a diverging absence guard /
/// `while self.v.?:` all prove the field present. Every name is a field of a
/// generic `Holder<T>`, so each bare `self.v` in `-> T` position is the
/// unguarded-optional E1003 unless the guard covers it.
#[test]
fn generic_option_return_accepts_guarded_field_places() {
    let cases = [
        (
            "presence guard return",
            "class Holder<T>:\n    v: T?\n    fn get(d: T) -> T:\n        if self.v.?:\n            return self.v\n        d\n",
        ),
        (
            "presence guard tail",
            "class Holder<T>:\n    v: T?\n    fn get(d: T) -> T:\n        if self.v.?:\n            self.v\n        else:\n            d\n",
        ),
        (
            "is_some guard",
            "class Holder<T>:\n    v: T?\n    fn get(d: T) -> T:\n        if self.v.is_some():\n            return self.v\n        d\n",
        ),
        (
            "diverging absence guard",
            "class Holder<T>:\n    v: T?\n    fn get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        self.v\n",
        ),
        (
            "while guard",
            "class Holder<T>:\n    v: T?\n    fn get(d: T) -> T:\n        while self.v.?:\n            return self.v\n        d\n",
        ),
        (
            "other root receiver",
            "class Holder<T>:\n    v: T?\n    fn get(h: Holder<T>, d: T) -> T:\n        if h.v.?:\n            return h.v\n        d\n",
        ),
        (
            "array target of other names keeps the guard",
            "fn g<T>(o: T?, d: T) -> T:\n    var x = 0\n    var y = 0\n    if o.?:\n        [x, y] = [1, 2]\n        return o\n    d\n",
        ),
    ];
    for (label, src) in cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }
}

/// TODO 1222 positives: a field-place guard ends where the name guard ends --
/// at an assignment to the place (or to the name through an array-destructuring
/// target) and at any method call on the root receiver, which can reset the
/// field. A guard on a sibling field or receiver covers nothing.
#[test]
fn generic_option_field_guard_ends_at_assignment_and_method_call() {
    let cases = [
        (
            "field reassigned in guarded block",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            self.v = None\n            return self.v\n        d\n",
        ),
        (
            "field reassigned after diverging guard",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        self.v = None\n        self.v\n",
        ),
        (
            "method call on self resets the field",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        self.touch()\n        self.v\n",
        ),
        (
            "method call between guard and use",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(d: T) -> T:\n        if self.v.?:\n            self.touch()\n            return self.v\n        d\n",
        ),
        (
            "guard on a sibling field covers nothing",
            "class Holder<T>:\n    v: T?\n    w: T?\n    fn get(d: T) -> T:\n        if self.w.?:\n            return self.v\n        d\n",
        ),
        (
            "guard on another receiver covers nothing",
            "class Holder<T>:\n    v: T?\n    fn get(h: Holder<T>, d: T) -> T:\n        if h.v.?:\n            return self.v\n        d\n",
        ),
        (
            "reassigned by an array target in guarded block",
            "fn g<T>(p: T?, q: T?, d: T) -> T:\n    var o = p\n    var x = 0\n    if o.?:\n        [o, x] = [q, 1]\n        return o\n    d\n",
        ),
        (
            "reassigned by an array target after diverging guard",
            "fn g<T>(p: T?, q: T?, d: T) -> T:\n    var o = p\n    var x = 0\n    if o.is_none():\n        return d\n    [x, o] = [1, q]\n    o\n",
        ),
    ];
    for (label, src) in cases {
        let msg = lower_err(src);
        assert!(
            msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && msg.contains("returns an optional"),
            "{label}: expected E1003 generic optional return, got: {msg}"
        );
    }
}

/// TODO 1222: closure, nested fn, callback, passed-root, and loop invalidation
/// of guarded field places (`self.v`).
#[test]
fn generic_option_field_guard_ends_at_closure_and_passed_root_calls() {
    let positive_cases = [
        (
            "local closure mutation after presence guard",
            "class Holder<T>:\n    v: T?\n    me clear():\n        self.v = None\n    me get(d: T) -> T:\n        val g = \\: self.clear()\n        if self.v.?:\n            g()\n            return self.v\n        d\n",
        ),
        (
            "local closure mutation after diverging absence guard",
            "class Holder<T>:\n    v: T?\n    me clear():\n        self.v = None\n    me get(d: T) -> T:\n        val g = \\: self.clear()\n        if self.v.is_none():\n            return d\n        g()\n        self.v\n",
        ),
        (
            "nested fn mutation inside guarded block",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        fn g():\n            self.v = None\n        if self.v.?:\n            g()\n            return self.v\n        d\n",
        ),
        (
            "callback parameter invocation inside guarded block",
            "class Holder<T>:\n    v: T?\n    me get(f: fn(), d: T) -> T:\n        if self.v.?:\n            f()\n            return self.v\n        d\n",
        ),
        (
            "free function passed self root inside guarded block",
            "fn reset<T>(h: Holder<T>):\n    pass\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            reset(self)\n            return self.v\n        d\n",
        ),
        (
            "immediate lambda invocation inside guarded block",
            "class Holder<T>:\n    v: T?\n    me clear():\n        self.v = None\n    me get(d: T) -> T:\n        if self.v.?:\n            (\\: self.clear())()\n            return self.v\n        d\n",
        ),
        (
            "closure called in nested if condition before return",
            "class Holder<T>:\n    v: T?\n    me get(g: fn() -> bool, d: T) -> T:\n        if self.v.?:\n            if g():\n                return self.v\n        d\n",
        ),
        (
            "closure called in elif condition before elif return",
            "class Holder<T>:\n    v: T?\n    me get(flag: bool, g: fn() -> bool, d: T) -> T:\n        if self.v.?:\n            if flag:\n                return d\n            elif g():\n                return self.v\n        d\n",
        ),
        (
            "loop body calling touch invalidates post-loop return",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(flag: bool, d: T) -> T:\n        if self.v.?:\n            var run = flag\n            while run:\n                self.touch()\n                run = false\n            return self.v\n        d\n",
        ),
        (
            "diverging field guard does not leak out of nested block",
            "class Holder<T>:\n    v: T?\n    fn get(flag: bool, d: T) -> T:\n        if flag:\n            if self.v.is_none():\n                return d\n        return self.v\n",
        ),
        (
            "field assignment inside if branch invalidates following return",
            "class Holder<T>:\n    v: T?\n    me get(flag: bool, d: T) -> T:\n        if self.v.is_some():\n            if flag:\n                self.v = None\n            return self.v\n        d\n",
        ),
        (
            "field assignment inside match arm invalidates following return",
            "class Holder<T>:\n    v: T?\n    me get(x: i64, d: T) -> T:\n        if self.v.is_some():\n            match x:\n                1:\n                    self.v = None\n                _:\n                    pass\n            return self.v\n        d\n",
        ),
        (
            "branch-local nested fn mutation invalidates following return",
            "class Holder<T>:\n    v: T?\n    me get(flag: bool, d: T) -> T:\n        if self.v.is_some():\n            if flag:\n                fn g():\n                    self.v = None\n                g()\n            return self.v\n        d\n",
        ),
        (
            "else branch closure after diverging absence guard",
            "class Holder<T>:\n    v: T?\n    me get(g: fn(), d: T) -> T:\n        if self.v.is_none():\n            return d\n        else:\n            g()\n            return self.v\n",
        ),
        (
            "post-if return after else closure on diverging absence guard",
            "class Holder<T>:\n    v: T?\n    me get(g: fn(), d: T) -> T:\n        if self.v.is_none():\n            return d\n        else:\n            g()\n        return self.v\n",
        ),
        (
            "elif condition closure invalidates inherited absence guard",
            "class Holder<T>:\n    v: T?\n    me get(g: fn() -> bool, d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif g():\n            return self.v\n        d\n",
        ),
        (
            "else branch after elif condition closure invalidates inherited absence guard",
            "class Holder<T>:\n    v: T?\n    me get(g: fn() -> bool, d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif g():\n            return d\n        else:\n            return self.v\n",
        ),
        (
            "compound presence condition with closure invalidates then branch",
            "class Holder<T>:\n    v: T?\n    me get(g: fn() -> bool, d: T) -> T:\n        if self.v.is_some() and g():\n            return self.v\n        d\n",
        ),
        (
            "loop-local nested fn mutation invalidates earlier return inside loop",
            "class Holder<T>:\n    v: T?\n    me get(flag: bool, d: T) -> T:\n        if self.v.is_some():\n            var run = flag\n            while run:\n                if flag:\n                    return self.v\n                fn g():\n                    self.v = None\n                g()\n                run = false\n        d\n",
        ),
    ];
    for (label, src) in positive_cases {
        let msg = lower_err(src);
        assert!(
            msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && msg.contains("returns an optional"),
            "{label}: expected E1003 generic optional return, got: {msg}"
        );
    }

    let negative_cases = [
        (
            "unrelated top-level call keeps field guard",
            "fn helper(n: i64) -> i64:\n    n\nclass Holder<T>:\n    v: T?\n    fn get(d: T) -> T:\n        if self.v.?:\n            val _x = helper(1)\n            return self.v\n        d\n",
        ),
        (
            "flow-sensitive then-branch preserves guard when else calls closure",
            "class Holder<T>:\n    v: T?\n    me get(flag: bool, g: fn(), d: T) -> T:\n        if self.v.?:\n            if flag:\n                return self.v\n            else:\n                g()\n        d\n",
        ),
        (
            "pure is_some check on sibling field preserves guarded field",
            "class Holder<T>:\n    a: T?\n    b: T?\n    fn get(d: T) -> T:\n        if self.a.?:\n            if self.b.is_some():\n                return self.a\n        d\n",
        ),
    ];
    for (label, src) in negative_cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }
}
