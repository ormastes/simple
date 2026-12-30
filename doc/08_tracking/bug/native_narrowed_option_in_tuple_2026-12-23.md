# Native: an Option narrowed by `.?` is not unwrapped inside a tuple

**Status:** open (compiler); worked around in `http_server/router.spl`.
**Severity:** P1, silent wrong data. **Lane:** native-build; the seed JIT is correct.

```simple
fn route() -> Result<(Loc, Dict<text, text>), text>:
    var best: Loc? = None
    for loc in self.locs: best = loc
    if best.?:
        print best.kind          # "erp" on both lanes
        return Ok((best, {}))    # native: the tuple holds the Option, not the Loc
    Err("none")

match r.route():
    Ok((l, d)): print l.kind     # seed: "erp"; native: ""
    Err(e): print e
```

Returning the plain loop variable in the same tuple, or matching `Some(found)`
first and using `found`, is correct natively. So the narrowed read is typed
`Loc` while its value is still the Option.

Impact: every request to a natively compiled `std.http_server` server got
`501 No handler registered for type:` (empty), because the router returned its
best location this way. Measured with `bin/release/aarch64-unknown-linux-gnu`.

Fix direction: emit the unwrap where a flow-narrowed Option is used as a tuple
element, or reject the use with a type error.
