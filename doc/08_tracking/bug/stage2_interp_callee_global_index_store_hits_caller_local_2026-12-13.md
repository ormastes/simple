# Stage 2 interpreter: a callee's store to a global lands in the caller's local

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review)
**Status:** fixed and verified on 2026-12-13
**Severity:** P1 (silent wrong value)
**Area:** self-hosted backend interpreter, `Environment` name resolution
(`src/compiler/70.backend/backend/env.spl`, `resolve_binding`/`lookup`)

Call frames push scopes onto one shared scope stack, and names resolve
innermost-first, so a callee sees its caller's locals (dynamic scoping). When a
function reads or writes a module global `a` while some caller up the stack
has a local named `a`, the access hits that local instead. The real global is
never written.

Reproducer:

```
var a: [i64] = [1, 2, 3]

fn touch():
    a[0] = 50
    a[1] = 60

fn read_g() -> [i64]:
    a

fn caller():
    var a = [7, 8, 9]
    touch()
    print "in caller: local={a} read_g()={read_g()}"

fn main() -> i64:
    caller()
    print "after caller: global={read_g()}"
    0
```

Outputs (2026-12-13; Stage 2 run with
`systemd-run --user --scope -p MemoryMax=10G <bin> run global_store.spl`):

```
seed bin/local/simple:
in caller: local=[7, 8, 9] read_g()=[50, 60, 3]
after caller: global=[50, 60, 3]

Stage 2 83e5326c1d9ba6ca:
in caller: local=[50, 60, 9] read_g()=[50, 60, 9]
after caller: global=[1, 2, 3]
```

On Stage 2, `touch()` writes the caller's local and `read_g()` reads the
caller's local. Once the caller returns, the global still holds its initial
`[1, 2, 3]`: the stores were lost. The seed gives the expected result.

This predates the lane: old Stage 2 `23f794da` has the same resolution order.
A fix needs a frame base for lookups, so that a callee resolves only its own
scopes and then the globals.

## 2026-12-13 release/1.0.0 source fix and verification

The existing slim Stage 2 reproduced the report with the program above.
The caller observed both arrays as `[50, 60, 9]`. The global remained
`[1, 2, 3]` after the call.

Named and closure calls now save and restore an active frame base, including
on error exits. Ordinary reads, assignments and index-store resolution search
the active frame and then globals. Capture walks only the active frame.
Explicit references still use absolute scope indices, and uninitialized
bindings are tracked by slot and name to keep shadowed bindings independent.

- `test/01_unit/compiler/backend/interpreter_lexical_frame_spec.spl` exercises
  the reported global stores, default arguments, scalar writes and closures.
  The slim Stage 2 lacks the optional test command (exit 2).
- `test/fixtures/interpreter_frame_base/main.spl` exercises the environment
  directly. An isolated Stage 2 native build using the production methods
  from `scope_depth` through `define_global` and a reduced Int/Nil value
  model printed `PASS lexical call frames` and exited 0.

## Rebuilt Stage 2 result, 2026-12-13

On Linux aarch64, the admitted compiler built from
`969ce7c9190ee7e09d017c808857d218d0d7a806` includes
[the frame fix](https://github.com/ormastes/simple/pull/16559).
Its SHA-256 matched the admission record
(`58d0980499ec19e3b20d4b351d6583f852ee6a95c3a512f481e058520ff8b66e`).

From checkout `85233bf108a`, the verifier ran the original program using
`SIMPLE_LIB=src "$SIMPLE_BINARY" run test/fixtures/interpreter_global_store/main.spl`.
The process exited 0 and stdout matched both expected lines exactly.

```text
in caller: local=[7, 8, 9] read_g()=[50, 60, 3]
after caller: global=[50, 60, 3]
```

The new CLI integration spec checks the same two lines. The direct run
satisfies the original reproduction criterion. No full SSpec suite result
is claimed.
