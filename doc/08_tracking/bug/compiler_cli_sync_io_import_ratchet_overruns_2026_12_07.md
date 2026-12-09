# Compiler and CLI synchronous import counts exceeded the release baseline during pre-push audit

Status: open (proposal only).
Priority: P2 — independent rubric review accepts medium maintenance impact (should fix); no higher urgency or terminal guarantee.
Parent TODO: 957 (maintenance).

Proposed record ID: `compiler_cli_sync_io_import_ratchet_overruns_2026_12_07`. Audit intake pin `92d3b9aa6b505843b3fa2bcf2241b997befdad9d`; this is an accepted registration draft, not a live canonical registration or verification receipt.

## Historical evidence
The historical pre-push audit at candidate `6fd5d79fc3b272a35197db07795564279e8a71e8` reported an exit-1 result. A separate fully hydrated follow-up at release `ca9f412638e90413ac76352358b7a8b319b62d78` also returned exit 1, with 10 violating metrics across 12 audited layers. The first checkout omitted one input layer; its zero reading is not comparative evidence. Results are revision-specific, not a current outcome.

Evidence SHA-256: original log `64f54aa2d93778c1ef43fdf40b871be49eee574e8368e61cb1e3b2db29a85341`; hydrated follow-up `49868cad007f022c632d9b552744f30701234ee855fb3fe41af777f536a3bd53`.

Owner route: compiler/CLI component maintainers and maintenance audit owner; no source or audit policy change proposed here.

Original audit proposal: `compiler_sync_io_overruns_45367d98.proposal.sdn` (SHA-256 `876d9cc2c27164b49bd931bd8858ecb20979c476d766aaae3df8ad26477633e6`). Historical owner-anchor pin `ca9f412638e90413ac76352358b7a8b319b62d78`; current owner anchors retain exact blobs.

No test or owner check was executed by this registration intake. Keep open pending owner implementation/verification; P2 classification is an independent registration review, not a current failure or closure claim.
