# Unified per-file worker authority

Executable: `test/01_unit/app/cli/native_build_file_pool_authority_spec.spl`.

The unit fixture publishes actual bounded ledger authority, per-generation
owner and per-unit round records. It accepts only exact role, request, policy,
both queue identities, parent owner generation and combined HIR/MIR round.
Foreign queue, unissued generation, changed request and mismatched batch/round
are refused. Parse warming has a separate parent-issued queue record.

The aggregate gate fixture demonstrates refusal without both terminal
inventories, nonzero claims, no failed modules and a confirmed stopped owner
aggregate; incomplete, failed and unconfirmed states do not admit final link.
These fixture records are policy/IO tests, not a native compile PASS.

The authority records also bind the physical cache root and canonical lease registry; a foreign cache operand is refused before a one-shot role admission. Every admitted explicit parse, owner and unit has a distinct OS-held lease under that same registry.
