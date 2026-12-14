# C2 remaining Python/JS dependency disposition — release source review

Observation: `78f5a1de5dee96e7ce4535eaf2ae626c52959201`. The original
[literal reachability inventory](completion_c2_release_literal_reachability_2026-12-09.sdn)
was generated at `dae46671801b`; this separate overlay retains all 28 of its
Python/JS literal candidates and identifies their exact current Git blobs.
The [SDN disposition](completion_c2_remaining_python_dependency_disposition_2026-12-09.sdn)
SHA-256 is `3705031dab5c1c8b4980c8977c6bd63d4bee0e7585cb4b76addb304e28a83200`.

The historical eleven selected roots had 13 distinct directly referenced
Python paths and 15 source-step/path edges. At the current pin those same
13 paths have 19 direct invocation **lines** in `bootstrap-scripts-contract`
and `t32-tools-build`; path-filter mentions are excluded. The line count is
not the historical step-edge denominator. The other 15 rows are transitive
literal candidates, not an observed executed dependency graph. Dynamic
`python -m unittest` test discovery and a derived supervisor path demonstrate
why a literal-only census cannot establish closure. No Python/JS standalone
script was removed in this pass.

## Why the next standalone migration is not a safe source-only rewrite

| Direct owner family | Paths | Required next evidence |
|---|---:|---|
| Native/provider acceptance and bundle owners | 8 | Actual Phase4 tool/MIR-ledger/CMM/COFF and Windows private GDB producer, bundle and restore qualification; preserve producer identity and process receipts. |
| Independent test oracles | 3 | The Linux ladder deadline test invokes the actual Python supervisor; the COFF inventory test imports its Python parser; the trusted-base overlay test is an independent protected-source oracle. Porting only a test leaves the owner dependency or weakens a gate. |
| Approved producer artifact admission | 1 | Owner-approved equivalent for exact integer GitHub artifact/run identity, expiry, lineage, source/workflow/tool hash, and cross-platform copytree/link/metadata behavior. Do not tighten or weaken an accepted artifact contract based on guessed field ranges or regular-tree assumptions. |
| Spill retention authority | 1 | Preserve the existing pre-open `lstat` regular/non-reparse/single-link checks, normal `Path.open`, `fstat`/post-`lstat` same-object and expected-size/read-length checks, and exclusive retained output. These are not `O_NOFOLLOW` or proof of unchanged same-size content. Qualify against an actual native producer spill fixture. |

The Linux deadline supervisor `scripts/bootstrap/phase-ladder-linux-deadline.py`
is derived from the test's `__file__` and is also invoked directly by
`phase-ladder-rung.yml` outside the selected roots. Its real process-session,
deadline and detached-worker reaping behavior requires a native owner;
rewriting the test driver in SHS would not remove that Python dependency.

The COFF archive inventory is data-format logic and could eventually be
qualified independently of a Windows host on pinned raw bytes, but the
existing owner distinguishes classic COFF, BigObj and short import members
and refuses malformed headers/padding. The direct workflow invokes its
Python unittest, and the Windows backfill probe invokes the actual parser.
No stand-in parser is proposed without the owner-approved contract and
actual emitted archive fixture. RenderDoc `qrenderdoc` is a distinct external
Python API boundary, not first-party runtime logic to rename.

The last inline Python body in these eleven roots remains the Windows
symlink checkout diagnostic in `rust-bootstrap-multiplatform.yml:270`.
Faithful Windows Git mode/materialization, `lstat`, `is_symlink`, `readlink`
and raw worktree/blob evidence require actual Windows qualification. Linux
host-only parity would not prove that contract.

Next: secure the admitted native producer and the owning Windows/provider
fixtures, then migrate each bounded owner with old/new negative as well as
positive evidence. Do not exchange a safety/qualification owner for a source
scan, unvalidated SHS approximation or merely renamed test. The complete C2
process/dependency audit and installed SDK with no post-Phase-1 Python/Node
or developer PATH remain open.
