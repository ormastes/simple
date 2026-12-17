# Seed interpreter binds `case BlockId(x)` to a foreign enum variant

Status: OPEN (P3)

Found 2026-12-17 (closeout1-l6-native).

The code at `src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl` did:

    fn ssa_block_id_value(block: BlockId) -> i64:
        match block:
            case BlockId(raw_id): raw_id

Under the seed interpreter, with `src/compiler/10.frontend/parser_types_expr.spl`
loaded, `BlockId(raw_id)` resolved to the unrelated enum variant
`BlockId(i64)` declared there (line 656, the gpu block-id intrinsic) instead
of the MIR `BlockId` struct. The match missed and the function returned 0
for every block. The alloca transform then re-emitted the entry allocas in
every block, and the LLVM emitter's unique-SSA guard rejected the module.

The fail-closed unwind replacement branch (`work/unwind-failclosed-20261217`,
superseding PR #17951) works around the call sites with `.id` field reads
(`block.id` in `ssa_block_id_value`, and `ssa_local_carrier_absent(local)` +
`local.id` in `ssa_local_id_value`, `ssa_local_payload_valid`, and
`var_reassign_local_id_value`), pinned by
`test/01_unit/compiler/mir_opt/ssa_id_foreign_variant_spec.spl`. The resolver
defect itself remains open: a struct-destructuring pattern must resolve against
the scrutinee's type before searching globally for variants.

Needs: a seed-run spec that declares `enum E: Foo(i64)` and `struct Foo: id: i64`
in two modules, and checks that `match Foo(id: 3): case Foo(x): x` yields 3.
