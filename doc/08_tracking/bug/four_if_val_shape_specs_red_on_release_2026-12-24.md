# Four if-val specs that check MIR or source shape are red on release

**Status:** open (P3)

Run on release 4b64694c258 with the Rust seed, 2026-12-24. The spec files are the same at release aad42e26cbf, where they
were not run.

| Spec (test/01_unit/compiler) | Failed | Case |
|---|---|---|
| 10.frontend/stage2_parser_interpreter_control_if_val_repro_spec.spl | 1 of 3 | does not contain tuple destructuring inside if val/var headers in interpreter_control.spl |
| 50.mir/dict_get_text_if_val_reassignment_prevention_spec.spl | 2 of 4 | clears decoded_text_option_locals when reassigned from an ordinary Option<text>; resets decoded_text_option_locals per function so LocalId reuse does not leak |
| 50.mir/if_val_binder_payload_spec.spl | 1 of 3 | still lowers an annotated bool slot of a text? .? as presence |
| 50.mir/if_val_optional_text_array_spec.spl | 1 of 4 | defers rt_interp_cstr until inside then block and never calls rt_text_eq_any on nil check |

The first looks for the text `val (method, owner) = imported_pair`, which `interpreter_control.spl` no longer has (read).
The other three expect calls of `rt_interp_cstr`, `rt_is_some` or another helper in the MIR. Whether the lowering changed
on purpose, so that the specs are out of date, or lost something, is **not examined**.

Two branches with unrelated changes have the same failing cases. The rows that name these specs are closed.
