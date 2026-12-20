# struct_two_traits_same_method_resolve_silently_native_2026-11-26

- Bug ID: `struct_two_traits_same_method_resolve_silently_native_2026-11-26`
- Status: closed (P2) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/struct_two_traits_same_method_resolve_silently_native_2026-11-26.sdn](db/struct_two_traits_same_method_resolve_silently_native_2026-11-26.sdn) (exact ID `struct_two_traits_same_method_resolve_silently_native_2026-11-26`).
- Source: [src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl](../../../src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl); historical source line `3170`.
- Existing cited test: [test/01_unit/compiler/50.mir/struct_two_traits_same_method_ambiguity_spec.spl](../../../test/01_unit/compiler/50.mir/struct_two_traits_same_method_ambiguity_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (native Stage-2/3 rebuild verification remains rebuild-gated).
- **Spec (`bin/local/simple --mode=interpreter`):** `test/01_unit/compiler/50.mir/struct_two_traits_same_method_ambiguity_spec.spl` timed out (`>50s`).

## Wave 6 Lane 4 Verification & Closure Receipt (2026-12-14, `rc-74`)

- **Status:** `closed`
- **RC binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor `da3618d33f3e1bd44482cfab9abe8398bf0c1505`).
- **Fix ancestry:** `f0a658cd505` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- **Workarounds:** zero active workarounds in `src/`.
- **Negative `rc-74` LLVM `--entry-closure` probe (`two_traits_ambig.spl`):** failed closed (`exit=1`, build 32.71s / 612464 kB max RSS) with `MIR lowering error: ambiguous trait method: mark on ...two_traits_ambig.P`.
- **Positive `rc-74` LLVM `--entry-closure` probe (`two_traits_disambig.spl`):** PASS (build 53.74s / 461176 kB max RSS, run `exit=0`, stdout `6 25 25`).
- **Reproducer spec (`test/01_unit/compiler/50.mir/struct_two_traits_same_method_ambiguity_spec.spl`, `--mode=interpreter`):** `9/9` PASS (`311078ms`).
- **Prevention spec (`test/01_unit/compiler/50.mir/struct_two_traits_disambiguated_dispatch_prevention_spec.spl`, `--mode=interpreter`):** `4/4` PASS (`32885ms`).
