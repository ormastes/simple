# `value.f(args)` on a free function: compiled code runs it, `run` refuses it

Status: verification_pending (fix landed in Wave 4H f80818f650; awaiting rebuilt Stage-2/Stage-3a binary replay). Found 2026-12-23 (linux_aarch64) while checking
`receiver_copy_write_warning_gaps_2026-12-15`.

## Reproducer

`test/fixtures/repro/vpclean_l3/ufcs_free_function_call.spl`:

```simple
struct Box:
    n: i64

fn addto(b: Box, v: i64) -> i64:
    b.n + v

fn main():
    var b = Box(n: 1)
    print("r=" + b.addto(1).to_text())
```

Expected: `r=2`. The same program with `me take(b: Box, v: i64)` behaves the
same way, and so does a call on a field (`self.inner.take(v)`).

## Observed

| Route | Result |
|---|---|
| Stage 2 `run` (source `eefba6a212f`, sha256 `12300caf...`) | rc 1, `unresolved method call: addto (receiver kind Box)` |
| Stage 2 `run` (source `92c632e24ed`, sha256 `c977f89e...`, not admitted); not evidence: this binary was built by a faulty seed | rc 1, same error |
| Stage 2 `compile`, Cranelift (source `eefba6a212f`), the `me take` form on a local and on a field | rc 0, program prints `local=2` and `field=2` |
| Seed `run` (sha256 `7822808a...`, 5 Dec) | rc 70, `Function 'Box.addto' not found`; for a function named `take`, `str.take was called on a receiver that is not text` |

## What is known

The Stage 2 interpreter has an arm for this call:
`src/compiler/70.backend/backend/interpreter_expr.spl`, `case
MethodResolution.FreeFunction`. The error comes from the fallback in
`src/compiler/70.backend/backend/interpreter_control.spl` (`unresolved method
call`), so on the `run` path the call does not arrive resolved as a free
function. Why it does not was not investigated.

The seed failure is on its default route and its binary is older than the
source, which holds two later-dated seed fixes for related calls
(`seed_jit_ufcs_imported_free_fn_unresolved_2026-12-15`, closed 2026-12-21).
Whether the seed still fails when built from the tip was not tested.

## Duplicate check

- `seed_jit_ufcs_imported_free_fn_unresolved_2026-12-15` (closed): seed JIT, imported functions only.
- `seed_ufcs_free_me_receiver_write_dropped_2026-12-15` (closed): seed, the call ran but dropped the write.
- `native_primitive_to_i64_ufcs_collision_2026-07-24` (open): native lowering, wrong callee.

None describes the self-hosted `run` path.
