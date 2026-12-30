# rc.90: native-build crashes in a module with more than 16 functions that use calls as values

- **Id:** native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30
- **Severity:** P1: `native-build` stops with SIGSEGV on correct programs, with the default build
- **Status:** verification_pending: PR #22462 verified on `linux-x86_64` Stage-2 (`S2_V2`, 41-function reproducer 3/3 pass across intervals 16/4/1) and 20-function unit regression added; simple-os smoke passes on `linux-aarch64` with a Stage 2 of 2026-12-31 (5 of 5 builds, two of them in a fresh checkout with empty caches); awaiting a published post-#22462 RC

rc-1.0.0-rc.90 stops with SIGSEGV in the MIR stage. It was seen first in the native smoke of `ormastes/simple-os`
(`mir_in_flight=apps.archive_manager.archive_model`, a module with 23 functions), on linux-x86_64 in CI and on
linux-aarch64 here.

## Measured, linux-aarch64, 2026-12-30

| Program | Compiler | Function checkpoint | Result |
|---|---|---|---|
| simple-os smoke | rc.90 | default, every 16 functions | SIGSEGV, 4 of 4 runs |
| simple-os smoke | rc.90 | off | passes, 2 of 2 full builds |
| simple-os smoke | rc.87 | default | passes, 1 run |
| 41 functions, calls used as values | rc.90 | default, and every function | SIGSEGV, 1 run each |
| 41 functions, no calls | rc.90 | default, and every function | passes, 1 run each |

"Off" is `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=1000000`. It was used for the diagnosis only.

## Cause

While it lowers a module with more than 16 functions, the compiler closes the transient scope after every 16 functions
and opens a new one. A value that was allocated in the closed scope and is still used later must be promoted first.
Commit 5a0b92b5808, new in rc.90, shortens the module globals `_mir_value_call_keys_v1` and
`_mir_value_call_places_v1` with a slice. The slice is a new list in the transient scope, and nothing promotes it.
rc.90 also has the field `rsf_body_flags_cache`, which is filled during lowering and was not promoted either.

PR #22462 repairs both: it shortens the two lists in place and promotes the cache. The measurements show that the
checkpoint and the calls are needed for the crash. They do not show which of the two values is read after its release.

## A program that also crashes with the checkpoint off

`src/main.spl` of `ormastes/simple-engineering` (166 modules, `simple compile src/main.spl --format=native`), linux-x86_64
in CI, 2026-12-30:

| Compiler | Function checkpoint | Result |
|---|---|---|
| rc.90 | default, every 16 functions | SIGSEGV, 1 run |
| rc.90 | off | SIGSEGV, 1 run |
| rc.87 | default | passes, 2 runs, the same source on the same machines |

Both crashes come right after the first module (`main`) is reported done, before the second is. The switch covers only
the scopes inside a module. The two lists are module globals and live on when a module ends, so the end of a module's
scope could release them too. That is a guess: no stack trace was taken, and it may be another fault.

## Reproduce

A module with 40 functions `fn fN(n: i64) -> i64:` with the body `half(half(n)) + half(n)`, and a `main` that calls all
of them (`s = fN(s) + 10`):

`simple native-build --source <dir> --source src/lib --entry-closure --entry <dir>/main.spl --opt-level=aggressive -o out`

## Measured, linux-x86_64, 2026-12-30 (`S2_V2`, post-PR #22462)

Managed Stage-2 binary `e00513b80dd8029ad12a272fbe13a6461ab1ba6f5c636662993a97596d568dd8` built from `e16ed3bf7d` (containing PR #22462 `8ac64f75ae`). See `doc/08_tracking/evidence/wave5f48_flat_pool_sosix_p1_2026-12-30.md`.

| Program | Compiler | Function checkpoint | Result |
|---|---|---|---|
| 41 functions, calls used as values | `S2_V2` (post-#22462) | default, every 16 functions | passes (`SUM=40`, 0 SIGSEGV) |
| 41 functions, calls used as values | `S2_V2` (post-#22462) | `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=4` | passes (`SUM=40`, 0 SIGSEGV) |
| 41 functions, calls used as values | `S2_V2` (post-#22462) | `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=1` | passes (`SUM=40`, 0 SIGSEGV) |
| `unit_function_value_use_spec.spl` (with 20-function single-module case) | `SEED` / rebuilt seed | default | passes (19/19) |

## The workbench of simple-engineering with rc.91, 2026-12-31

`src/main.spl` of `ormastes/simple-engineering`, `simple compile src/main.spl --format=native`, default checkpoint,
linux-x86_64 in CI: rc.91 builds it in 4 of 4 runs (52830952797, 52841108943, 52846354510, 52840582922), its drawing window
in 2 of 2, and all specs pass (52840582922). rc.90 stops with exit code 139 again (1 run, 52841108943). windows-x86_64, rc.91: builds, and
all specs pass (52840582922). So the workbench has no fault of its own. The source has one line changed that rc.91 refuses for
another reason (`text_index_receiver_refused_by_char_code_at_2026-12-31`). Its pins stay at rc.87 and rc.86, because rc.91
makes it slower (`struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`).

## Open

1. Build the `ormastes/simple-os` smoke (on `linux-aarch64` and CI `linux-x86_64`) and the `ormastes/simple-engineering` workbench with the first published RC that contains PR #22462. If only the workbench still crashes, it has its own fault. Close this row when all pass, and move the compiler pins (`rc.87`) in the workflows `ci.yml` and `release.yml` of `ormastes/simple-os`.
2. Done (2026-12-30): added a 20-function single-module checkpoint-crossing case to `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl` (19/19 pass).
