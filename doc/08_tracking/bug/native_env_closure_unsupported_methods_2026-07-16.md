# native-build: std.env closure blocked by unsupported array/text methods
Status: closed (P2) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64
## Verification pending 2026-11-25 — remaining native-method gap (text.find) landed in source; native run env-blocked

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Verification 2026-11-25 (p2w4-ag lane, release/1.0.0 @ 63e791180d3)

The "Remaining gap (OPEN)" section named exactly one unresolved method:
`text.find` in `expand_var_expr`. That lowering now exists in source:

- `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:5346`
  maps `case "find" | "index_of": "rt_string_find"` in the native text-method
  table (gate at line 5253 includes `find` with `args.len() == 1`, line 5259);
  additional `find` handling at lines 4244, 5083-5168 and
  `builtin_method_extras.spl:451,555`.
- `.join`/`.last`/`.pop` were already recorded as resolved upstream in the
  interim (this doc, 2026-07-16 note).

A live native-build re-run of the doc's repro on this Windows host was
attempted and is **env-blocked**: the pinned Rust seed (v1.0.0-rc.1) rejects
the `@representation_boundary` decorators added repo-wide by cfd89933699
(`error: semantic: src/app/cli/native_build_main.spl:239:1: unknown decorator
'@representation_boundary'`), so `native-build` cannot run at HEAD with this
binary. Verification is therefore by code inspection only; the separate
rt_env_* text-ABI runtime cluster stays tracked in its own record. Marking
this bug's method-support gap resolved on the landed lowering.

**Severity:** medium (loud fail — no silent wrongness; blocks any native-build
entry that transitively imports std.env.variables / std.path)
**Found:** 2026-07-16, q_optiontry_dynload lane (parity case dynload_tagged_text)
**Status:** fix-implemented-verification-pending (three compile-path root bugs + text.find fixed in source; whole-closure native-build and rt_env_* text-ABI runtime cluster pending)

## Symptom

`bin/simple native-build --entry <x>.spl` with SIMPLE_NO_STUB_FALLBACK=1 fails
for any entry importing `std.nogc_sync_mut.env.platform.{detect_os}` (or
anything else that drags `std.env.variables`). At origin tip eaee86e1e4d the
failure surfaced as:

```
error: HIR lowering error in std.env.variables: unresolved name: rt_env_get
error: HIR lowering error in std.env.variables: unresolved name: name
```

## Three distinct compile-path root causes — all FIXED by this lane

1. **Cross-module extern re-export chain not resolved.**
   `use std.env.types.{rt_env_get}` where std.env.types is an `export use`
   facade (lib/nogc_async_mut/env/types.spl forwarding
   std.nogc_sync_mut.env.types) registered NOTHING:
   `register_imported_symbol` (20.hir/hir_lowering/_Items/module_lowering.spl)
   only looked in the imported module's OWN
   classes/structs/enums/traits/functions/constants. Fix: re-export chase —
   when nothing matches, follow the facade module's imports (alias-aware,
   glob-aware, depth-bounded) to the module that actually declares the item.

2. **Extern-only / export-use-only modules refused as "MIR module has no
   functions".** `driver_native_module_is_export_facade`
   (80.driver/driver_aot_output.spl) required `parsed.functions.len() == 0`
   (an extern-decl module keeps its externs in Module.functions with
   is_extern=true) and `parsed.exports.len() > 0` (an `export use` facade
   emits only an Import record, never an Export record, in the flat bridge).
   Fix: all-parsed-functions-extern counts as code-free, and import-only
   modules qualify as facades. A module with any NON-extern parsed function
   still hard-fails — that loudness (bug
   bootstrap_stage2_empty_mir_bodies_2026-07-05) is preserved.

3. **Docstring interpolation.** The flat bridge never strips docstrings from
   function bodies (Function.doc_comment stays empty) and
   `flat_bridge_build_string_interps` brace-scans EVERY string literal, so the
   doc example `substitute_vars("Hello ${name}!", ...)` in
   lib/nogc_async_mut/env/variables.spl lowered `{name}` as a REAL
   interpolation of an undefined variable — "unresolved name: name", fatal for
   the whole module. Fix: a bare string-literal expression statement whose
   value is DISCARDED (non-tail position in a value block; any position in a
   unit block) lowers as a plain literal, never as interpolation
   (`strip_discarded_string_interps`, 20.hir/hir_lowering/expressions.spl).
   Tail-position strings keep interpolating — `fn f() -> text: "hi {who}"`
   verified unchanged (a first, statement-level variant of this fix broke
   exactly that and was replaced).

## Remaining gap (OPEN)

With the three fixes above, the std.env closure now reaches MIR lowering and
loud-fails on genuinely unimplemented native methods. At tip eaee86e1e4d that
was `.find`/`.join`/`.last`/`.pop`; re-verified at tip 56e5862775c only
`text.find` (expand_var_expr, lib/*/env/variables.spl) remains — join/last/pop
resolved upstream in the interim:

```
[ERROR] MIR error: MIR lowering error: unresolved method call: find
```

These need native lowering support in
50.mir/_MirLoweringExpr/method_calls_literals.spl (same family as the landed
push/len/starts_with support). Additionally, even a direct
`rt_env_get("HOME") != ""` probe that now BUILDS crashes at runtime (SIGSEGV
in libc strlen) — the known "env_set SEGV only hits native-build" rt_env text
ABI cluster, tracked separately.

## Parity case disposition

`dynload_tagged_text` (scripts/check/check-native-seed-parity.shs) was
importing far more than intended: it only needs an OS name to pick a libc
path/symbol. Rewritten to use the existing `extern fn rt_platform_name() ->
text` runtime extern (returns exactly "linux"/"macos"/"freebsd"/"windows").
LLVM strict lane now builds and prints `dynload-ok`. The cranelift lane fails
with a PRE-EXISTING backend-wide "Failed to declare module statics" (fails
even for a bare `print "x"` at unmodified tip) — not related to this case or
these fixes.

## Reproduce

```
cat > /tmp/env_facade.spl <<'EOF'
use std.env.variables.{env_get}
fn main() -> i64:
    print(env_get("HOME"))
    0
EOF
env -u SIMPLE_BOOTSTRAP -u SIMPLE_RUNTIME_PATH SIMPLE_NO_STUB_FALLBACK=1 \
  bin/simple native-build --entry /tmp/env_facade.spl -o /tmp/env_facade_bin --clean
# tip: unresolved name: rt_env_get / name; after fixes: unresolved method call: find/join/last/pop
```


## 2026-11-05 note (mirp2-B)
"Closure" here means the import closure of std.env, not lambdas. Not re-probed
natively this session. Left OPEN; next step: native-build an entry importing
`std.nogc_sync_mut.env.platform.{detect_os}` with s3_fable44 and record whether
array find/join/last/pop and text methods still fail.

## Addendum 2026-12-08 (lane goal-a2-v6)

- Re-verified `test/01_unit/compiler/mir/env_closure_text_array_method_lowering_spec.spl` (`5/5` PASS in `--mode=interpreter` on ARM64 Linux).
- Synced doc status to `fix-implemented-verification-pending` (was mistakenly titled `Closed 2026-11-25` while shard status is `fix-implemented-verification-pending`).
- Status remains `fix-implemented-verification-pending` (`wait-verify`): whole-closure Stage 3 `native-build` + `env_get("HOME")` execution remains pending.

## Wave 6 Lane 4 Verification & Closure Receipt (2026-12-14, `rc-74`)

- **Status:** `closed`
- **RC binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor `da3618d33f3e1bd44482cfab9abe8398bf0c1505`).
- **Fix ancestry:** `cdd577689a7` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- **Workarounds:** zero active workarounds in `src/`.
- **Native `rc-74` LLVM `--entry-closure` probe (`env_closure_probe.spl`, importing `std.env.variables.{env_get, expand_var}` and invoking `.find`, `.substring`, `.push`, `.join`, `.last`, `.pop` inside closures capturing `text` and `[text]`):** PASS (build 39.18s / 461024 kB max RSS, run `exit=0` / 1240 kB max RSS, stdout `home_nonempty=true expanded=fallback t=ALPHA:ok a=one,two,three,four|four|four`).
- **Reproducer spec (`test/01_unit/compiler/mir/env_closure_text_array_method_lowering_spec.spl`, `--mode=interpreter`):** `5/5` PASS (`17917ms`).
- **Prevention spec (`test/01_unit/compiler/mir/env_closure_captured_collection_methods_prevention_spec.spl`, `--mode=interpreter`):** `3/3` PASS (`11230ms`).
