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

/// TODO 1222 positives: invoking a closure, nested `fn`, function-typed param,
/// immediately invoked lambda, reassigning a guarded root local, or passing a
/// guarded root to a top-level helper ends field-place guards.
#[test]
fn generic_option_field_guard_ends_at_closure_and_opaque_calls() {
    let cases = [
        (
            "closure defined before guard and called inside guard",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        val g = \\:\n            self.v = None\n        if self.v.?:\n            g()\n            return self.v\n        d\n",
        ),
        (
            "closure defined inside guard and called inside guard",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val g = \\:\n                self.v = None\n            g()\n            return self.v\n        d\n",
        ),
        (
            "closure called after diverging absence guard",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        val g = \\:\n            self.v = None\n        if self.v.is_none():\n            return d\n        g()\n        self.v\n",
        ),
        (
            "immediately invoked lambda",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            (\\:\n                self.v = None)()\n            return self.v\n        d\n",
        ),
        (
            "nested fn mutating self.v and invoked",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            fn reset():\n                self.v = None\n            reset()\n            return self.v\n        d\n",
        ),
        (
            "function-typed parameter invoked",
            "class Holder<T>:\n    v: T?\n    me get(cb: fn() -> (), d: T) -> T:\n        if self.v.?:\n            cb()\n            return self.v\n        d\n",
        ),
        (
            "root local reassigned",
            "class Holder<T>:\n    v: T?\nfn get<T>(h0: Holder<T>, other: Holder<T>, d: T) -> T:\n    var h = h0\n    if h.v.?:\n        h = other\n        return h.v\n    d\n",
        ),
        (
            "root passed to top-level helper",
            "fn clear_holder<T>(h: Holder<T>):\n    val _ = h\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            clear_holder(self)\n            return self.v\n        d\n",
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

/// TODO 1222 negatives: merely defining an uninvoked closure, passing an
/// uninvoked callback to a top-level helper, or calling an unrelated helper
/// must not clear an active field-place guard.
#[test]
fn generic_option_field_guard_survives_uninvoked_closures_and_unrelated_calls() {
    let cases = [
        (
            "uninvoked closure defined inside guard",
            "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val g = \\:\n                self.v = None\n            val _ = g\n            return self.v\n        d\n",
        ),
        (
            "uninvoked closure with method call defined inside guard",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(d: T) -> T:\n        if self.v.?:\n            val g = \\:\n                self.touch()\n            val _ = g\n            return self.v\n        d\n",
        ),
        (
            "uninvoked callback registration",
            "fn register(cb: fn() -> ()):\n    val _ = cb\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            register(\\:\n                self.v = None)\n            return self.v\n        d\n",
        ),
        (
            "unrelated top-level helper call",
            "fn helper(n: i64) -> i64:\n    n\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = helper(1)\n            return self.v\n        d\n",
        ),
    ];
    for (label, src) in cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }
}

/// TODO 1222 P1 regressions: non-diverging `elif`/`else` side effects, loop-local
/// closures, nested field reassignment/args, functional-update args, `PipeForward`,
/// `UnwrapElse`, and `go` all end active field-place guards.
#[test]
fn generic_option_field_guard_ends_at_branch_loop_nested_and_invoke_forms() {
    let cases = [
        (
            "non-diverging elif method call",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(k: bool, d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif k:\n            self.touch()\n        self.v\n",
        ),
        (
            "non-diverging elif root reassignment",
            "class Holder<T>:\n    v: T?\nfn get<T>(h0: Holder<T>, other: Holder<T>, k: bool, d: T) -> T:\n    var h = h0\n    if h.v.is_none():\n        return d\n    elif k:\n        h = other\n    h.v\n",
        ),
        (
            "non-diverging else method call",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        else:\n            self.touch()\n        self.v\n",
        ),
        (
            "loop body declares and calls closure",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(flag: bool, d: T) -> T:\n        if self.v.?:\n            while flag:\n                if flag:\n                    return self.v\n                val g = \\:\n                    self.touch()\n                g()\n        d\n",
        ),
        (
            "nested field reassignment",
            "class Inner<T>:\n    v: T?\nclass Outer<T>:\n    inner: Inner<T>\n    me get(other: Inner<T>, d: T) -> T:\n        if self.inner.v.?:\n            self.inner = other\n            return self.inner.v\n        d\n",
        ),
        (
            "nested field passed as argument",
            "class Inner<T>:\n    v: T?\nfn clear_inner<T>(x: Inner<T>):\n    val _ = x\nclass Outer<T>:\n    inner: Inner<T>\n    me get(d: T) -> T:\n        if self.inner.v.?:\n            clear_inner(self.inner)\n            return self.inner.v\n        d\n",
        ),
        (
            "functional update argument",
            "class Other:\n    n: i64\n    me consume<T>(h: Holder<T>) -> Other:\n        self\nclass Holder<T>:\n    v: T?\n    me get(o0: Other, d: T) -> T:\n        var other = o0\n        if self.v.?:\n            other->consume(self)\n            return self.v\n        d\n",
        ),
        (
            "pipe forward root argument",
            "fn clear_holder<T>(h: Holder<T>):\n    val _ = h\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = self |> clear_holder\n            return self.v\n        d\n",
        ),
        (
            "pipe forward lambda callee",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = 1 |> (\\_: self.touch())\n            return self.v\n        d\n",
        ),
        (
            "go expression spawns task",
            "fn poke():\n    val _ = 0\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = go \\: poke()\n            return self.v\n        d\n",
        ),
        (
            "elif val callback invoked after diverging absence guard",
            "class Holder<T>:\n    v: T?\n    me get(opt_cb: (fn() -> ())?, d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif val cb = opt_cb:\n            cb()\n        self.v\n",
        ),
        (
            "mutating elif condition invalidates guard in elif body",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif self.touch_bool():\n            return self.v\n        else:\n            return d\n",
        ),
        (
            "mutating elif condition invalidates guard in else body",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif self.touch_bool():\n            return d\n        else:\n            return self.v\n",
        ),
        (
            "nested mutating elif condition clears base_places guard in elif body",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(d: T) -> T:\n        if self.v.?:\n            if self.v.is_none():\n                return d\n            elif self.touch_bool():\n                return self.v\n            else:\n                return d\n        d\n",
        ),
        (
            "nested mutating elif condition clears base_places guard in else body",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(d: T) -> T:\n        if self.v.?:\n            if self.v.is_none():\n                return d\n            elif self.touch_bool():\n                return d\n            else:\n                return self.v\n        d\n",
        ),
        (
            "mutating then branch in expression if clears guard after expression",
            "class Holder<T>:\n    v: T?\n    me touch() -> T:\n        self.v = None\n        panic(\"t\")\n    me get(cond: bool, d: T) -> T:\n        if self.v.?:\n            val _ = if cond: self.touch() else: self.v\n            return self.v\n        d\n",
        ),
        (
            "re-proved then mutated in same elif condition stays invalidated",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif self.touch_bool():\n            return d\n        elif self.v.? and self.touch_bool():\n            return self.v\n        else:\n            return d\n",
        ),
        (
            "mutating main absence if condition invalidates inherited elif guard",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(k: bool, d: T) -> T:\n        if self.v.is_none() or self.touch_bool():\n            return d\n        elif k:\n            return self.v\n        else:\n            return d\n",
        ),
        (
            "mutating absence elif condition invalidates later elif guard",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(k: bool, m: bool, d: T) -> T:\n        if k:\n            return d\n        elif self.v.is_none() or self.touch_bool():\n            return d\n        elif m:\n            return self.v\n        else:\n            return d\n",
        ),
    ];
    for (label, src) in cases {
        let msg = lower_err(src);
        assert!(
            msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && msg.contains("returns an optional"),
            "{label}: expected E1003 generic optional return, got: {msg}"
        );
    }

    // `Expr::UnwrapElse` is currently rejected as `Unsupported` in HIR lowering,
    // so verify both that status and that the invalidation walker clears active
    // field guards directly.
    let unwrap_else_err = lower_err(
        "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(opt: T?, d: T) -> T:\n        if self.v.?:\n            val _ = opt unwrap else: \\: self.touch()\n            return self.v\n        d\n",
    );
    assert!(
        unwrap_else_err.contains("Unsupported feature: UnwrapElse"),
        "expected UnwrapElse to remain Unsupported in HIR lowering (update this test once lowered), got: {unwrap_else_err}"
    );
    let mut ctx = crate::hir::lower::context::FunctionContext::new(crate::hir::types::TypeId::I64);
    ctx.presence_guarded_places.push("self.v".to_string());
    let expr = simple_parser::ast::Expr::UnwrapElse {
        expr: Box::new(simple_parser::ast::Expr::Identifier("opt".to_string())),
        fallback_fn: Box::new(simple_parser::ast::Expr::Lambda {
            params: Vec::new(),
            body: Box::new(simple_parser::ast::Expr::Nil),
            move_mode: simple_parser::ast::MoveMode::Copy,
            capture_all: false,
            return_type: None,
        }),
    };
    let mut local_bindings = Vec::new();
    crate::hir::lower::stmt_lowering::invalidate_presence_guarded_places_in_expr(
        &expr,
        &mut local_bindings,
        &mut ctx,
        false,
    );
    assert!(
        ctx.presence_guarded_places.iter().all(String::is_empty),
        "UnwrapElse with lambda fallback must clear all guarded field places, got: {:?}",
        ctx.presence_guarded_places
    );
}

/// TODO 1222 P1/P2 negative regressions: sibling `if` branch clears must not
/// poison each other, read-only `is_some`/`is_none` on field places must not
/// clear sibling guards, passing a sibling field must not clear `self.v`, and
/// generic top-level helper calls must preserve active field-place guards.
#[test]
fn generic_option_field_guard_survives_sibling_branches_and_readonly_predicates() {
    let cases = [
        (
            "sibling else branch mutates self",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(cond: bool, d: T) -> T:\n        if self.v.?:\n            if cond:\n                return self.v\n            else:\n                self.touch()\n        d\n",
        ),
        (
            "sibling then branch mutates self",
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(cond: bool, d: T) -> T:\n        if self.v.?:\n            if cond:\n                self.touch()\n            else:\n                return self.v\n        d\n",
        ),
        (
            "two-field diverging absence guards",
            "class Holder<T>:\n    a: T?\n    b: T?\n    me get(d: T) -> T:\n        if self.a.is_none():\n            return d\n        if self.b.is_none():\n            return d\n        self.a\n",
        ),
        (
            "sibling scalar field passed to top-level helper",
            "fn touch_n(n: i64) -> i64:\n    n\nclass Holder<T>:\n    v: T?\n    n: i64\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = touch_n(self.n)\n            return self.v\n        d\n",
        ),
        (
            "generic top-level helper call",
            "fn id_helper<U>(x: U) -> U:\n    x\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = id_helper<i64>(1)\n            return self.v\n        d\n",
        ),
        (
            "expression if sibling else branch mutates self",
            "class Holder<T>:\n    v: T?\n    me touch() -> T:\n        self.v = None\n        panic(\"t\")\n    me get(cond: bool, d: T) -> T:\n        if self.v.?:\n            val _ = if cond: self.touch() else: self.v\n            return d\n        d\n",
        ),
        (
            "expression match sibling arm mutates self",
            "class Holder<T>:\n    v: T?\n    me touch() -> T:\n        self.v = None\n        panic(\"t\")\n    me get(k: i64, d: T) -> T:\n        if self.v.?:\n            val _ = match k:\n                case 1:\n                    self.touch()\n                    d\n                case _:\n                    if true:\n                        return self.v\n                    d\n            return d\n        d\n",
        ),
        (
            "re-proved elif condition after earlier mutating elif restores guard",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif self.touch_bool():\n            return d\n        elif self.v.?:\n            return self.v\n        else:\n            return d\n",
        ),
        (
            "pure elif condition preserves guard in elif and else",
            "class Holder<T>:\n    v: T?\n    me get(k: bool, d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif k:\n            return self.v\n        else:\n            return self.v\n",
        ),
    ];
    for (label, src) in cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }

    // Verify `walk_bodies = false` does not pre-walk `Expr::If`, `Expr::Match`,
    // or `Expr::DoBlock` bodies (their own lowering boundaries isolate arms),
    // while `walk_bodies = true` clears guarded places inside them.
    let touch_expr = simple_parser::ast::Expr::MethodCall {
        receiver: Box::new(simple_parser::ast::Expr::Identifier("self".to_string())),
        method: "touch".to_string(),
        args: Vec::new(),
        generic_args: Vec::new(),
    };
    let if_expr = simple_parser::ast::Expr::If {
        let_pattern: None,
        condition: Box::new(simple_parser::ast::Expr::Bool(true)),
        then_branch: Box::new(touch_expr.clone()),
        else_branch: Some(Box::new(simple_parser::ast::Expr::Nil)),
    };
    let do_expr = simple_parser::ast::Expr::DoBlock(vec![simple_parser::ast::Node::Expression(touch_expr.clone())]);
    let match_expr = simple_parser::ast::Expr::Match {
        subject: Box::new(simple_parser::ast::Expr::Integer(1)),
        arms: vec![simple_parser::ast::MatchArm {
            span: simple_parser::token::Span::new(0, 0, 1, 1),
            pattern: simple_parser::ast::Pattern::Wildcard,
            guard: None,
            body: simple_parser::ast::Block {
                span: simple_parser::token::Span::new(0, 0, 1, 1),
                statements: vec![simple_parser::ast::Node::Expression(touch_expr)],
            },
        }],
    };
    for (label, expr) in [("Expr::If", if_expr), ("Expr::DoBlock", do_expr), ("Expr::Match", match_expr)] {
        let mut ctx = crate::hir::lower::context::FunctionContext::new(crate::hir::types::TypeId::I64);
        ctx.presence_guarded_places.push("self.v".to_string());
        let mut local_bindings = Vec::new();
        crate::hir::lower::stmt_lowering::invalidate_presence_guarded_places_in_expr(
            &expr,
            &mut local_bindings,
            &mut ctx,
            false,
        );
        assert_eq!(
            ctx.presence_guarded_places,
            vec!["self.v".to_string()],
            "{label}: walk_bodies=false must not clear guarded field places from bodies/arms"
        );
        crate::hir::lower::stmt_lowering::invalidate_presence_guarded_places_in_expr(
            &expr,
            &mut local_bindings,
            &mut ctx,
            true,
        );
        assert!(
            ctx.presence_guarded_places.iter().all(String::is_empty),
            "{label}: walk_bodies=true must clear guarded field places from bodies/arms"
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

/// TODO 1222 follow-up: loop pattern bindings (`for cb in cbs:`, `while val cb = ...:`),
/// compound `if`/`elif` conditions containing `Expr::If` or `Expr::DoBlock` assignments,
/// `spawn` call/keyword forms, and non-leaking `&mut` condition scans.
#[test]
fn generic_option_field_guard_loop_pattern_compound_cond_and_spawn_followup() {
    let positive_cases = [
        (
            "for loop callback binding invoked after earlier guarded return",
            "class Holder<T>:\n    v: T?\n    me get(cbs: [fn()], flag: bool, d: T) -> T:\n        if self.v.?:\n            for cb in cbs:\n                if flag:\n                    return self.v\n                cb()\n        d\n",
        ),
        (
            "while val callback binding invoked after earlier guarded return",
            "fn next_cb() -> (fn() -> ())?:\n    None\nclass Holder<T>:\n    v: T?\n    me get(flag: bool, d: T) -> T:\n        if self.v.?:\n            while val cb = next_cb():\n                if flag:\n                    return self.v\n                cb()\n        d\n",
        ),
        (
            "compound if condition with nested expression if mutating self",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        true\n    me get(flag: bool, d: T) -> T:\n        if self.v.? and (if flag: self.touch_bool() else: true):\n            return self.v\n        d\n",
        ),
        (
            "elif condition with nested expression if mutating self invalidates else",
            "class Holder<T>:\n    v: T?\n    me touch_bool() -> bool:\n        self.v = None\n        false\n    me get(flag: bool, d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif (if flag: self.touch_bool() else: false):\n            return d\n        else:\n            return self.v\n",
        ),
        (
            "borrowed guarded field passed by &mut clears field guard",
            "fn clear_opt<T>(x: &mut T?):\n    val _ = x\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            clear_opt(&mut self.v)\n            return self.v\n        d\n",
        ),
        (
            "spawn call form clears guarded field places",
            "fn poke():\n    val _ = 0\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = spawn(\\: poke())\n            return self.v\n        d\n",
        ),
        (
            "spawn keyword form clears guarded field places",
            "fn poke():\n    val _ = 0\nclass Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = spawn \\: poke()\n            return self.v\n        d\n",
        ),
    ];
    for (label, src) in positive_cases {
        let msg = lower_err(src);
        assert!(
            msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && msg.contains("returns an optional"),
            "{label}: expected E1003 generic optional return, got: {msg}"
        );
    }
    // The `self` of a generic class may hold a list, so the thread cannot have it.
    for form in ["spawn(\\: self.touch())", "spawn \\: self.touch()", "go \\: self.touch()"] {
        let msg = lower_err(&format!(
            "class Holder<T>:\n    v: T?\n    me touch():\n        self.v = None\n    me get(d: T) -> T:\n        if self.v.?:\n            val _ = {form}\n            return self.v\n        d\n"
        ));
        assert!(
            msg.contains("`spawn` cannot copy `self`") && msg.contains("pass the parts it needs as plain values or text"),
            "{form}: expected the spawn refusal, got: {msg}"
        );
    }

    let mut ctx = crate::hir::lower::context::FunctionContext::new(crate::hir::types::TypeId::I64);
    ctx.presence_guarded_places = vec!["self.v".to_string()];
    let spawn_expr = simple_parser::ast::Expr::Spawn(Box::new(simple_parser::ast::Expr::Nil));
    let mut local_bindings = Vec::new();
    crate::hir::lower::stmt_lowering::invalidate_presence_guarded_places_in_expr(
        &spawn_expr,
        &mut local_bindings,
        &mut ctx,
        false,
    );
    assert!(
        ctx.presence_guarded_places.iter().all(String::is_empty),
        "Expr::Spawn must clear all guarded field places even without an inner call, got: {:?}",
        ctx.presence_guarded_places
    );

    // Simple has no surface `do:` expression keyword, so splice a parsed
    // `[self.v = None, true]` `Expr::DoBlock` directly into a condition AST
    // (`if self.v.? and <DoBlock>:` and `elif <DoBlock>:`) and run full
    // `lower(&module)` to verify `Node::Assignment` target clears under
    // `walk_bodies = true`.
    let do_items = simple_parser::Parser::new("self.v = None\ntrue\n")
        .parse()
        .expect("do-block items parse")
        .items;
    let mut do_if_module = simple_parser::Parser::new(
        "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.? and true:\n            return self.v\n        d\n",
    )
    .parse()
    .expect("base if module parses");
    let mut spliced_if = false;
    if let Some(simple_parser::ast::Node::Class(class_def)) = do_if_module.items.first_mut() {
        if let Some(method) = class_def.methods.iter_mut().find(|m| m.name == "get") {
            if let Some(simple_parser::ast::Node::If(if_stmt)) = method.body.statements.first_mut() {
                if let simple_parser::ast::Expr::Binary { right, .. } = &mut if_stmt.condition {
                    **right = simple_parser::ast::Expr::DoBlock(do_items.clone());
                    spliced_if = true;
                }
            }
        }
    }
    assert!(
        spliced_if,
        "expected to splice Expr::DoBlock into Holder.get if condition"
    );
    let do_if_msg = crate::hir::lower::lower(&do_if_module)
        .expect_err("expected E1003 when if condition DoBlock assigns self.v = None")
        .to_string();
    assert!(
        do_if_msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && do_if_msg.contains("returns an optional"),
        "if condition DoBlock assignment: expected E1003 generic optional return, got: {do_if_msg}"
    );

    let mut do_elif_module = simple_parser::Parser::new(
        "class Holder<T>:\n    v: T?\n    me get(d: T) -> T:\n        if self.v.is_none():\n            return d\n        elif false:\n            return d\n        else:\n            return self.v\n",
    )
    .parse()
    .expect("base elif module parses");
    let mut spliced_elif = false;
    if let Some(simple_parser::ast::Node::Class(class_def)) = do_elif_module.items.first_mut() {
        if let Some(method) = class_def.methods.iter_mut().find(|m| m.name == "get") {
            if let Some(simple_parser::ast::Node::If(if_stmt)) = method.body.statements.first_mut() {
                if let Some((_, cond, _)) = if_stmt.elif_branches.first_mut() {
                    *cond = simple_parser::ast::Expr::DoBlock(do_items);
                    spliced_elif = true;
                }
            }
        }
    }
    assert!(
        spliced_elif,
        "expected to splice Expr::DoBlock into Holder.get elif condition"
    );
    let do_elif_msg = crate::hir::lower::lower(&do_elif_module)
        .expect_err("expected E1003 when elif condition DoBlock assigns self.v = None")
        .to_string();
    assert!(
        do_elif_msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && do_elif_msg.contains("returns an optional"),
        "elif condition DoBlock assignment: expected E1003 generic optional return, got: {do_elif_msg}"
    );

    let negative_cases = [
        (
            "later elif condition passing &mut local does not leak clear into earlier elif branch",
            "fn touch_opt<T>(x: &mut T?) -> bool:\n    val _ = x\n    false\nclass Holder<T>:\n    v: T?\n    me get(o: T?, flag: bool, d: T) -> T:\n        if o.? and self.v.?:\n            if flag:\n                return d\n            elif not flag:\n                return o\n            elif touch_opt(&mut o):\n                return d\n        d\n",
        ),
    ];
    for (label, src) in negative_cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }
}
