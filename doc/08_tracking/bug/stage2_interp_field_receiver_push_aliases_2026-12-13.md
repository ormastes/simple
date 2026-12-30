# Stage 2 interpreter: `obj.field.push(v)` grows an array shared with a binding

**Filed:** 2026-12-13 (lane sub4-s2-alias, follow-up to
`stage2_interp_push_aliases_shared_array_2026-12-13`)
**Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)
**Area:** self-hosted backend interpreter, `eval_builtin_method` push arm
(`src/compiler/70.backend/backend/interpreter_control.spl`)

The plain-variable push fix (`eval_named_array_push`) does not cover field,
index or ref receivers. Those still grow the shared native `[Value]` handle in
place, so an array stored in a struct field and still held by a local grows
for both.

Reproducer (`~/.claude/handover/sub4-20261213/escape_probe.spl`, field case):

```
struct Box:
    items: [i64]

fn main() -> i64:
    var e = [1, 2]
    var box = Box(items: e)
    box.items.push(3)
    print "field: e={e} box={box.items}"
    0
```

Outputs (2026-12-13):

```
seed bin/local/simple:      field: e=[1, 2, 3] box=[1, 2, 3]
Stage 2 83e5326c (old):     field: e=[1, 2, 3] box=[1, 2, 3]
Stage 2 badde2e1 (fixed):   field: e=[1, 2, 3] box=[1, 2, 3]
```

Expected (arrays are values): `e=[1, 2] box=[1, 2, 3]`. The seed shares the
same way (`seed_shares_stored_arrays_value_semantics_2026-12-13`).

A copy per field push would be quadratic in loops such as
`self.items.push(x)`, so a fix needs ownership tracking for object fields,
similar to `Environment.owned_arrays` for bindings.

## 2026-12-22 verification (linux_x86_64)

Closed. interpreter_push_value_semantics_spec.spl 13/13 PASS run directly by Stage 2; interpreter_push_result_alias_direct_spec.spl 13/13 PASS run directly by Stage 2. Live probe on Stage 2: e=[1, 2] box=[1, 2, 3].

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
