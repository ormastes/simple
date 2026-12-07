# RC76 bootstrap producer rejects dotted numeric checkout paths

Status: open; reproduced on Windows GNU LLVM 23.1.2, 2026-12-07.

## Evidence

- Source being compiled: release/1.0.0 snapshot `6e4a8c1b387`.
- Published Phase 1 producer: RC76, SHA-256
  `63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`.
- Canonical resolver Hello probe under a physical checkout directory containing
  `1.0.0` fails before Phase 2: `source declaration origin mismatches the symbol owner`.
  The reported canonical owner contains `..._1.0_phase2_...`, but the declaration
  owner contains `..._1.0.0_phase2_...`; source/defining-module paths are identical.
- A directory junction did not fix the issue: resolver uses the actual Git
  checkout root and `pwd -P`. Moving the same private worktree to a dot-free
  physical directory, keeping the exact producer/toolchain and no bypass flags,
  let the local-only resolver compile and execute its Hello probe successfully
  (`bootstrap-compiler-probe`, exit 0, sampled tree peak 1,105,068 KiB).

## Suspected owner boundary and required regression

`hir_owner_name_is_canonical` / `hir_symbol_owner_module` in the HIR owner-name
normalizer apply different rules to logical dotted owner names and absolute
external source paths. Preserve every path-derived segment in an external
entry owner, including standalone numeric components; do not disable origin
admission or weaken symbol-owner checks. Extend `hir_owner_name_spec.spl` and
`dotted_source_entry_identity_spec.spl` with a path-derived owner round-trip and
an actual native Hello from a dotted numeric checkout. The dot-free checkout
is a diagnostic environmental workaround, not a source fix or qualification of
all checkout spellings.
