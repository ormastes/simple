# Seed rejects a default that names a module `val` literal (`: u64 = 268435456`)

- Canonical ID: `seed_typed_val_default_not_callsite_constant_2026-12-09`
- Status: FIXED in the Rust seed (`const_literal_census`,
  `module_lowering/flatten_global_owner.rs`). The four call sites PR #15533
  changed to pass the argument explicitly keep doing so, so a seed built before
  this fix still builds the tree.
- Found on: `release/1.0.0` (`59d1d030693`, PR #15533 post-merge review).

## Symptom

```
src/app/build/scheduler/prepared_upload.spl: hir: Unsupported feature: call to
`read_only_file_view_open_v1` omits argument 5 whose default is not a call-site
constant; a cross-module/native call cannot evaluate it, pass the argument explicitly
```

Callee (`src/lib/nogc_sync_mut/io/read_only_file_view.spl`):

```
val FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1: u64 = 268435456
fn read_only_file_view_open_v1(..., address_space_budget: u64 = FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1)
```

Six call sites in `src/app/build/scheduler/` (`prepared_upload.spl`,
`parallel_retained_result_v1.spl`, `parallel_transport_child_input_v1.spl` x2,
`parallel_transport_child_run_v1.spl`, `parallel_transport_handoff_builder_v1.spl`)
omit it. They compile today only because nothing in the `main.spl`
`--entry-closure` imports them.

## Root cause

An omitted default that is a bare name is filled only when the name resolves
to a literal in the callee's scope. That literal comes from
`const_literal_census`, which had two gaps:

1. It recorded only `Node::Const`. A module `val` parses to `Node::Let`
   (immutable), so every `val` was recorded as "not a literal".
2. `scalar_literal_matches` accepts a plain integer only under `i64`/`int`.
   `: u64 = 268435456` was refused even when spelled `const`.

## Fix

- An immutable `val` with a plain identifier pattern is admitted when its
  value is a scalar literal, under the same rules as `const`. `var`, ghost,
  suspend (`~=`) and GPU-shared bindings stay excluded.
- A plain integer under `i8`/`i16`/`i32`/`u8`/`u16`/`u32`/`u64` is inlined as
  the typed literal (`268435456u64`) when it is in range, so the filled slot
  keeps the declared type. It is filled exactly like an explicit
  `268435456u64`. An out-of-range value, a negative value under an unsigned
  annotation, and `f64 = 1` stay rejected.

The census feeds local callables (`call_site_defaults`), imported free
functions and methods (`imported_call_site_defaults`), and
`pipeline/native_project/imports.rs`, so one change covers all of them.

## Evidence

- Seed unit tests (`hir/lower/tests/const_default_callsite_tests.rs`): red
  before the fix ("omits argument 2 whose default is not a call-site
  constant"), green after. `imported_default_metadata_tests.rs` used
  `val LIMIT = 3` as its "cannot be materialised" fixture, from before any
  literal global was fillable. It now uses `val LIMIT = base_limit()`.
- Seed `native-build --entry-closure` of an entry that imports the five
  scheduler modules (`--target x86_64-unknown-linux-gnu --backend cranelift
  --runtime-bundle core-c-bootstrap`, branch base `6dda367a4ec`): before,
  `compiled=193 failed=5` with the error above in each; after,
  `compiled=198 failed=0`. This is compile-phase proof. The link step was not
  completed: building the core-C runtime archive for an explicit `--target`
  fails on this host with `bits/libc-header-start.h` not found, and a hello
  entry fails the same way with the pre-fix seed.
