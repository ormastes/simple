# rc.90: native-build crashes in a module with more than 16 functions that use calls as values

- **Id:** native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30
- **Severity:** P1: `native-build` stops with SIGSEGV on correct programs, with the default build
- **Status:** open: a repair is on release/1.0.0 (PR #22462), but no compiler that contains it has run these programs yet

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

## Reproduce

A module with 40 functions `fn fN(n: i64) -> i64:` with the body `half(half(n)) + half(n)`, and a `main` that calls all
of them (`s = fN(s) + 10`):

`simple native-build --source <dir> --source src/lib --entry-closure --entry <dir>/main.spl --opt-level=aggressive -o out`

## Open

1. Build the program above and the simple-os smoke with the first RC that contains PR #22462. Close this row when both
   pass, and move the compiler pins (rc.87) in the workflows `ci.yml` and `release.yml` of `ormastes/simple-os`.
2. The two new cases of `unit_function_value_use_spec.spl` lower small modules one after another. Add a case with more
   than 16 functions in one module, so that the checkpoint inside a module is crossed.
