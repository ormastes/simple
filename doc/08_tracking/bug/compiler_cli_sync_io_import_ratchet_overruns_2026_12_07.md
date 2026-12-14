# Compiler and CLI synchronous import counts exceeded the release baseline during pre-push audit

Status: fixed (closed with reproducer + prevention evidence on `release/1.0.0` via PR #15953, merge `c4edbbde89b15b60078c97d8ede59e866d7a3b17`).
Priority: P2 — independent rubric review accepts medium maintenance impact (should fix); no higher urgency or terminal guarantee.
Parent TODO: 957 (maintenance).

Canonical shard ID: `compiler_cli_sync_io_import_ratchet_overruns_2026_12_07`. Registered via PR #15956 (`0f90b2da4b136ed28e7d146e36816096fab60368`) and resolved via PR #15953 (`c4edbbde89b15b60078c97d8ede59e866d7a3b17`).

## Resolution (2026-12-10)
PR #15953 (`c4edbbde89b15b60078c97d8ede59e866d7a3b17`) moved transient arena SFFI ownership into `std.nogc_async_mut.sffi.transient`, rewired compiler/CLI sync-IO and runtime imports across 10 audited layers (including the upstream `#15930` `src/compiler/80.driver/scv` imports) onto real `std.nogc_async_mut.*`, `std.common.fs.host_path`, `std.sffi.platform`, and `std.io_runtime` owners without relaxing `scripts/audit/compiler_sync_io_baseline.sdn`.
`sh scripts/audit/compiler-sync-io-audit.shs --check` returns `PASS — 5 pure async/Carbon core(s) clean, 12 compiler/interpreter/CLI layer(s) within sync-IO ratchet (10 improved)`.
Close evidence: reproducer=`test/01_unit/compiler/50.mir/transient_promote_struct_root_spec.spl`, prevention=`test/01_unit/compiler/hir/async_io_facade_host_helper_reexport_spec.spl`.

## Historical evidence
The historical pre-push audit at candidate `6fd5d79fc3b272a35197db07795564279e8a71e8` reported an exit-1 result. A separate fully hydrated follow-up at release `ca9f412638e90413ac76352358b7a8b319b62d78` also returned exit 1, with 10 violating metrics across 12 audited layers. The first checkout omitted one input layer; its zero reading is not comparative evidence. Results are revision-specific, not a current outcome.

Evidence SHA-256: original log `64f54aa2d93778c1ef43fdf40b871be49eee574e8368e61cb1e3b2db29a85341`; hydrated follow-up `49868cad007f022c632d9b552744f30701234ee855fb3fe41af777f536a3bd53`.

Owner route: compiler/CLI component maintainers and maintenance audit owner; no source or audit policy change proposed here.

Original audit proposal: `compiler_sync_io_overruns_45367d98.proposal.sdn` (SHA-256 `876d9cc2c27164b49bd931bd8858ecb20979c476d766aaae3df8ad26477633e6`). Historical owner-anchor pin `ca9f412638e90413ac76352358b7a8b319b62d78`; current owner anchors retain exact blobs.

No test or owner check was executed by this registration intake. Keep open pending owner implementation/verification; P2 classification is an independent registration review, not a current failure or closure claim.
