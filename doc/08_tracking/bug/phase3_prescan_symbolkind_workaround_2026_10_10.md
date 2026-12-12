# Prescan SymbolKind unit owner diagnostic workaround

Status: FIXED (P1) on release/1.0.0

## Historical report

Actual module_lowering.spl1323 Class | Struct pattern was newly observed during the eighteen-file diagnostic continuation. Qualify only the proven SymbolKind unit alternatives. Source commit a225e10cb retains the actual imported declared owner. Related receipt: phase3_prescan_symbolkind_workaround_2026-10-10.json. Full compilation and runtime qualification remain pending; no object or native PASS is asserted.

**Revalidated 2026-11-02: still plausible because OPEN (P1); no merged fix commit with a passing regression is cited in this doc.**

## Native verification on 2026-12-13

The return-element prescan moved to
`src/compiler/50.mir/_MirLowering/declaration_providers_v1.spl`. The HIR
lowerer now recovers the enum from the resolved field declaration
(`10c697ece218`) and passes the subject type to each OR alternative
(`1c77c2bd7571`). Commit `bf688be9aca2` removed the qualification workaround
from this exact branch. The distinct class and struct cases in
`module_lowering.spl` compute different layout keys and stay separate.

On Linux x86-64, admitted pure Simple Stage 2 (`bccfa45a5d89`) built and ran
two LLVM executables from release base `0008630e83b`. The imported miniature
fixture adds conflicting variant names. The second fixture compiles the real
`SymbolTable`, `HirSymbol` and `SymbolKind` in a 150-module closure and reads
symbols through `get_symbol_raw`. Both printed `class-layout`, `struct-layout`
and four `none` lines, with empty stderr and exit code zero. The six existing
field-subject fixtures also matched their expected output. These runs cover
the reported owner loss. A full bootstrap was outside this verification.

- [Imported-owner matrix](../../06_spec/03_system/compiler/or_variant_subject_field_type_system_spec.md)
- [Production HIR symbols](../../06_spec/03_system/compiler/prescan_symbolkind_hir_native_spec.md)
