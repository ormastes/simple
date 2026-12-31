# Guarded or-pattern of tuples: bound names are undefined in MIR

```simple
struct HirType:
    kind: HirTypeKind
enum HirTypeKind:
    Unit
    Bool
    Tuple(elements: [HirType])
fn unify2(t1: HirType, t2: HirType) -> Result<(), text>:
        match (t1.kind, t2.kind):
            case (HirTypeKind.Unit, HirTypeKind.Tuple(elements)) | (HirTypeKind.Tuple(elements), HirTypeKind.Unit) if elements.len() == 0:
                Ok(())
            case _: Err("mismatch")
fn main():
    val e: [HirType] = []
    val u = HirType(kind: HirTypeKind.Unit)
    val t = HirType(kind: HirTypeKind.Tuple(e))
    print "ut={unify2(u, t).is_ok()} tu={unify2(t, u).is_ok()} ub={unify2(u, HirType(kind: HirTypeKind.Bool)).is_ok()}"
```

The file must be inside the checkout.
`simple-runtime native-build --entry <file> --backend llvm -o <out>` fails with
`MIR lowering error: undefined variable elements`.

## Resolution (Wave 5F-50, 2026-12-30, `verification_pending`)

- Updated `expand_enum_or_arms` in `src/compiler/20.hir/hir_lowering/_Expressions/match_desugaring.spl` to split guarded tuple or-patterns carrying bindings whenever the alternatives are pairwise disjoint (via private `_hir_patterns_disjoint` and `_hir_or_alts_pairwise_disjoint` helpers).
- Updated `build_if_chain` in `src/compiler/20.hir/hir_lowering/_Expressions/match_desugaring.spl` so any unsplit overlapping guarded or-pattern with bindings lowers each alternative with its own destructure prelude and routes guard failure directly to arm fallthrough without retrying later alternatives.
- Verified on `linux-x86_64` via Rust seed (sha256 `ae8696bc5409fa5d730551253f71f4cc4b757cd7944bc2d85022a0ef9e700320`):
  - `test/01_unit/compiler/20.hir/guarded_tuple_or_pattern_bindings_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/tuple_or_binding_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/50.mir/enum_match_or_binding_lowering_spec.spl`: 17/17 PASS
- Closed (Wave 6A-7, 2026-12-30, `linux-x86_64`): compiled and executed the exact in-tree `unify2` reproducer natively on fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`, `native-build --entry --backend=llvm --threads 1`): `BUILD_RC=0`, `RUN_RC=0`, stdout `ut=true tu=true ub=false`. Re-verified all three specs on `SEED` (`be92862981`): 4/4 + 2/2 + 17/17 PASS. Cleared `blk_stage2_native_rebuild`. Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.
