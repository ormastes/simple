# MIR transient owner left 43 MirLowering fields unpromoted (use-after-free at module scope end)

- **Date:** 2026-12-07
- **Severity:** real lifetime bug (use-after-free class); the one observed instance is caught by the runtime's array-handle check and is harmless
- **Status:** fix proposed (promote the missing roots); native confirmation pending a rebuilt builder
- **Area:** `src/compiler/50.mir/_MirLowering/transient_owner.spl` (`MirLowering.promote_transient_owner`)

## Symptom

Every Stage-4 P4a build (rel, p4r, rel3, rel3a) and every small `native-build`
that lowers more than one module prints this once:

```
[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch (value_bits=0x0000c9a884399fe1)
```

In `rel3.wrapper.log` it appears right before
`error: LLVM native linking failed: Stage4 runtime-native core failed: ... retained constructor/destructor sections`.
**It has nothing to do with the link.** It is printed during MIR lowering. In
the full build log it sits right after `[mir-slow] module=app.cli.main`, at
`elapsed_ms≈2.9M`. It looks adjacent to the link error only because the
native-build stderr diagnostic file
(`cache/diagnostics/native-build-stderr-*.log`) is replayed at the failure. The
earlier LANE_NOTES attribution to the Stage-4 `nm` symbol scan was wrong.

## Root cause

The emitter is `rt_core_report_invalid_array_once` (`src/runtime/runtime_native.c`),
called through `rt_array_len` from
`MirLowering.lower_function_with_gpu_metadata_scoped_v1+2632`. That call is the
caller-state save
`val caller_frame_loops: [i64] = self.returned_struct_release_frame_loops`
(`function_lowering.spl:822`), an array copy (`rt_array_len` followed by `rt_array_new`).

The gdb watchpoint trace showed this sequence:

1. Function 2 exits. Line 1711 restores
   `self.returned_struct_release_frame_loops = caller_frame_loops`, a copy
   allocated inside the current per-module MIR transient array scope.
2. Nothing writes the field again. The hardware watchpoint saw no store
   between the restore and the next entry, and no `rt_array_free` or
   `rt_core_unregister_array` call on that handle.
3. The per-module scope ends and bulk-frees its arena.
   `promote_transient_owner` did not retain this field.
4. Function 3, the first function of the next module, enters. The field
   handle is no longer registered, and its old memory now holds hex-digest
   text. `rt_array_len` refuses it and logs the message.

A second gdb run traced the scope calls in order: `restore r=2`, then
`rt_transient_array_scope_pause`, then `_end`, then `_begin`, then
`entry n=3` reading the same handle that was just restored. In that run the
one-shot report fired from a different site,
`MirLowering.maybe_register_literal_object_let_v1`. That site reads other
unpromoted array fields, `last_literal_object_owned_indices` and
`last_literal_object_owned_names`, so more than one field is hit.

`promote_transient_owner` had to list every declared `MirLowering` field. The
object/array-release family (todo 611: `returned_struct_release_frame_loops`,
`object_lend_*`, `literal_object_*`, `array_release_*`, `fresh_*_returns`,
`plain_*_factory_*`, and others) and the `generic_spec_*` carriers were added
later and were never promoted. That is 43 fields in total.
`check-mir-transient-scope-boundary.shs` already reported this as
`owner-field-inventory-drift`.

## Impact

- In this instance, the length check returns -1, the copy is empty, and the
  field is reset per function, so codegen is unaffected.
- The class is not benign. The other 42 fields are Dicts, arrays, and text that
  outlive the module scope in the same way. The diagnostic is one-shot per
  process and covers arrays only. A freed slot can be reused by a live object,
  so a later read through a stale Dict handle can return wrong data silently.

## Repro (about 1 minute with the hand-linked builder)

```bash
cd <checkout>   # source must be inside the checkout (SCV admission)
mkdir -p .scv-seed && cp <spawn_many.spl> .scv-seed/   # any program lowering >1 module
cat > /tmp/g.cmd <<'EOF'
set pagination off
break rt_core_report_invalid_array_once
run
bt 6
quit
EOF
SIMPLE_CACHE_SCOPE=probe systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 timeout 900 \
  gdb -batch -x /tmp/g.cmd --args /home/yoon/dev/p4rel-lane-20261205/handlink-rel2-p4a/simple-debug \
  native-build .scv-seed/spawn_many.spl -o .scv-seed/spawn_many
# frame #5: MirLowering.lower_function_with_gpu_metadata_scoped_v1
```

**Acceptance for a builder built with the fix:** the same run reaches the end
without hitting the breakpoint, and no `rejected invalid array handle` line
appears in a P4a log.

## Fix

Promote all 43 missing fields in `promote_transient_owner`, unguarded and
before the final `ok`. Gate result:

- Before: `FAIL — 18 invariant(s) ... owner-field-inventory-drift; reverse-abort-helper-invalid; unpaired-error-returns=9`
- After: `FAIL — 18 invariant(s) ... reverse-abort-helper-invalid; unpaired-error-returns=9`

The drift token is gone, and the gate's selftest still passes. The two
remaining tokens were already failing on the base and are out of scope here.
Native execution has not been run: rebuilding the self-hosted compiler does
not fit the 8G/900s probe budget.
