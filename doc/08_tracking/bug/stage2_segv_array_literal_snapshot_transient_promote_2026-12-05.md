# Stage 2 compiler SEGV: array-literal place snapshot breaks transient promote

Status: fixed by narrowing the snapshot (PR work/array-lit-copy-dups-only-20261205).
Introduced by seed PR #14249 (5daeb2eb9fd), `lower_array_expr`.

## Symptom

The Stage 2 compiler SEGVs with a use-after-free in `MirBuilder.begin_function`.

## Cause

#14249 snapshots every value-struct place element of an array literal. The
self-hosted compiler calls `promote_and_release_transient_owner_roots([self.builder])`
(~290 sites, e.g. `src/compiler/50.mir/_MirLowering/transient_owner.spl:24`),
which relies on the one-element literal aliasing the real struct block. With
the snapshot the copy is promoted and the real `self.builder` is freed when the
transient scope ends.

## Reproducers

`/home/yoon/dev/s2segv-work/r/t4.spl` (promote through an array literal; tip
SEGV or garbage, parent of 5daeb2eb9fd prints `a=7 n=3`) and `t3.spl`
(aliasing probe). Build: `<seed> compile --native tN.spl -o out`.

## Fix

Snapshot a place element only when a structurally equal place repeats in the
same literal; single-mention places alias; the fresh-array ownership predicate
(`array_element_owned`) treats them as not owned. Tests:
`compiler/tests/fresh_array_local_release.rs`
(`single_mention_place_element_is_never_freed_by_the_array`,
`repeated_field_place_element_is_snapshotted_and_owned`),
`driver/tests/jit_error_paths_parity.rs`
`array_literal_single_place_aliases_and_dup_copies`. See
`generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md`.
