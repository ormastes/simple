# `f(x)?.g()` on a Result drops the error

**Status:** fixed in source on 2026-12-29: on a `Result`, `f(x)?.g()` is `(f(x)?).g()`. The text below describes the state before.
**Date:** 2026-12-23

`?.` is safe navigation. When `f` returns a `Result`, `val s = f(x)?.trim()` does not return the `Err` to the caller, as
`f(x)?` does. The function goes on with an empty value.

## What each lane does

`test/fixtures/compiler/question_dot_result/main.spl`, linux aarch64, for an `Err`:

| lane | result |
|---|---|
| seed interpreter (21c05364c248) | silent: the value is nil, the function returns `Ok` |
| seed JIT | silent: the function returns `Ok`, and a text with the value in it prints as an empty line |
| rc.78 native (73715301) | silent: the value is an empty text, the function returns `Ok` |
| rc.78 `run` | stops with "field access on non-struct value", also when the value is `Ok` |

## Sites

All `)?.` in `src` were read (20 lines). A search for `name?.field` and `x[i]?.field` found no use outside the compiler's own messages.

| site | effect of an `Err` | state |
|---|---|---|
| `src/app/pkg/archive_output_stream.spl`, `PackageArchiveOutputStageV1.create` (`secure_temp_dir`) | see below | repaired |
| `src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`, `_osq_validate_verdict` | "invalid-offload-scale-verdict:nil" instead of the quoting error | repaired |
| `src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl`, `_bridge_parse_bool_v1` | "invalid boolean ...: nil" instead of the quoting error | repaired |
| `src/app/browser/service/persistent_agent_session.spl`: `_sdn_str`, `_sdn_bool`, `_sdn_i64`, `_sdn_str_list` and the read of `form_drafts` (lines 175, 180, 185, 190, 208) | by reading: "missing '<key>'" is lost, a type error is reported or the match fails | frozen; for the owner of the browser |

The other lines are comments, `Option` values (`svim/tui_shell.spl`), or old library code under `src/compiler_rust/lib`.

### `secure_temp_dir`: no unsafe directory was used

The next statement, `_require_private_package_output_path_v1`, accepts only `<parent>/.simple-package-output-<suffix>`, so
the empty value is never used as a directory. With the seed the program stopped there with "method `starts_with` not found
on type `nil`"; by reading, native code returns "Package temporary output is outside its parent". What was lost is the
reason, "secure temporary directory creation failed".

## Specs

Each fails before the repair and passes after it (seed interpreter):
`test/01_unit/app/pkg/archive_output_scratch_error_spec.spl`,
`test/01_unit/compiler/linker/plan_sdn_error_text_spec.spl`,
`test/01_unit/compiler/driver_build/offload_scale_verdict_error_text_spec.spl`.

Neighbours with the new code: `object_handoff_link_bridge_spec` 3/3, `archive_stream_spec` 9/9,
`archive_stream_writer_spec` 3/3, `pack_fixed_spec` 2/2, `posix_package_view_spec` 7/7. Red with the same cases before and after: `memory_qualification_receipt_spec` (calls `step` with two arguments)
and `windows_path_package_view_spec` (3 of 5).

## Repair (2026-12-29)

The owner decided on the meaning Rust gives it instead of a refusal. An `Err` returns from the function in the seed
interpreter, the seed JIT and the self-hosted compiler (HIR lowering, type inference, MIR, HIR interpreter). An optional
receiver navigates as before. A receiver of unknown type is decided by its value at run time. Specs:
`test/01_unit/language/result_member_chain_spec.spl`,
`test/01_unit/compiler/50.mir/result_member_chain_stages_spec.spl`.

The five browser reads now report "missing '<key>'" without a change to the browser. A binary built before this date
keeps the old meaning.

An unannotated local that holds the value of a link (`val r = o?.result_method()`) is nil, `Ok` or `Err`, so `r?.x`
returns the `Err`; `dict.get(k)` over `Result` values is a declared `Result<T, E>?`, so `d.get(k)?.is_err()` navigates.

Open, not part of `?.`: `val r = d.get(k)?` in a function `-> Result<T, E>?`. For an `Err` in the dictionary the seed
interpreter binds the `Err` to `r`; the seed JIT returns the `Err` from the function.
