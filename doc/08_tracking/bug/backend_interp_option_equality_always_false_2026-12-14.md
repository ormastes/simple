# Self-hosted backend interpreter compares two Options as never equal (`x != None` is always true)

- **Severity:** P1 (silent wrong branch; aborts the frontend run inside the interpreter)
- **Found:** 2026-12-14, lane sub4-s2-me-topup (Stage 2 gate of interpreter_mut_param_copyout_spec)
- **Component:** `src/compiler/70.backend/backend/interpreter_compare.spl` `values_equal`
- **Status:** fix-implemented (branch `work/sub4-s2-me-topup-20261213`), Stage 2 verification pending

## Reproduction

```simple
struct S:
    v: i64
fn f(k: i64) -> S?:
    if k > 0:
        return Some(S(v: k))
    None
fn main() -> i64:
    val x = f(0)
    if x != None:
        return x.unwrap().v
    0
```

On the self-hosted backend interpreter this aborts with `unwrap of None`. On Stage 2
`stage2_1401c05` (sha256 `5b50b74cc4718d55`), `interpreter_mut_param_copyout_spec`,
`interpreter_backend_index_store_owned_spec` and `interpreter_backend_walker_slice4_spec`
all stopped at `unwrap of None at src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl:2300:20`
(`if lane_stmt != None: return lane_stmt.unwrap()`).

## Mechanism

`values_equal` had no `Value.Option` arm. Every Option comparison fell through to
`case _: false`, so `None == None` was false and `None != None` was true.

## Fix

Add an Option-against-Option arm: two empty Options are equal, and two present ones
compare their payloads. A flat nil still does not equal an Option (no nil widening).
Regression: a slice4 case expecting `int:114`. Seed-hosted 11/11; a probe without the
fix shows `err:unwrap of None`.
