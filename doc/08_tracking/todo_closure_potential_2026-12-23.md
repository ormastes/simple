# Todo-db Closure Potential — 2026-12-23 (lane mx-e)

Metrics-lane analysis of `doc/08_tracking/todo/todo_db.sdn` at `origin/release/1.0.0`
(work branch `work/mx-e-20261223`). Question: **how much more can close, and what
does each bucket need?**

## Method

1. Parsed with the campaign parser (`parse_todo_db.py`, modes counts/open/vp/row,
   plus a full-field JSON dump). 1,322 rows parsed, 8 lines unparsed
   (multi-line quoted descriptions; inspected by hand, none change the buckets).
   Status census: **839 closed, 405 open, 66 verification_pending, 12 blocked**
   → **483 actionable rows** classified here.
2. Keyword first pass over `description + blocked + area + file + issue`
   (producer names: Stage 2/3/4, FullCLI, admitted, redeploy, candidate;
   host names: Linux/macOS/FreeBSD/QEMU/GPU/baremetal/board/physical;
   owner markers: ruling, decision package, ruleset, await owner;
   campaign markers: 919/929 family, active lane claims).
3. Second pass: **183 per-row overrides** after reading all 483 rows' full
   descriptions and blocked notes (the first pass over-matched generic words
   like "runner" and under-matched host names hidden in evidence notes).
4. Hand sample verification of 20 rows across all buckets (0, 66, 184, 325,
   441, 725, 763, 1227, 1313, 919, 507, 1575, 1244, 1288, 533, 1333, 1594,
   1579, 1583, 1215, 372) — all confirmed.

## Bucket table

| Bucket | Rows | % of 483 | Priority mix | What unblocks it |
|---|---|---|---|---|
| PRODUCER-GATED | 260 | 53.8% | P1:105 P2:95 P3:60 | Admitted self-hosted Stage 2/3/4 + Phase-4 FullCLI binary; seed redeploy |
| TRIAGE-RESIDUAL | 107 | 22.2% | P0:2 P1:10 P2:50 P3:45 | Lane work on this host (see list below) |
| HOST-GATED | 59 | 12.2% | P0:2 P1:12 P2:26 P3:19 | Linux/macOS/FreeBSD/QEMU/GPU/baremetal/board hardware execution |
| FIX-IN-FLIGHT | 41 | 8.5% | P1:15 P2:17 P3:9 | Finish active fix lanes (Windows campaign 919/929, gpu-lane, bug-lanes) |
| OWNER-DECISION | 12 | 2.5% | P1:1 P2:6 P3:5 | Human/owner ruling (see named decisions) |
| CI-RUNNER-GATED | 4 | 0.8% | P1:3 P2:1 | A green hosted workflow run / CI wedge clear |
| OTHER | 0 | 0.0% | — | — |

### Per-bucket closure conditions

**PRODUCER-GATED (260).** Dominant producer: a source-matched **admitted
Stage-4 FullCLI** (todo 725 "Rebuild and admit self-hosted release/1.0.0
compiler artifacts on native Windows and Linux" is the umbrella row; the
Windows arm is FIX-IN-FLIGHT under campaign 919/929). Named producers inside
the bucket: rebuilt Stage 2 with LLVM archive provider fix (1261), Stage 3
from admitted Stage 2 of pin e816c36e78f (880), P4 binary from
simple-p4rel-p source (882), deployed self-hosted CLI behind bin/simple
(1320), source-matched admitted FullCLI for GDB MI (763). Closure = build →
admit → re-run the row's pinned spec → record SHA-256 + receipts. ~60% of the
bucket already carries passing seed/TIP_SEED_SIMPLE evidence, so re-runs are
mechanical once the binary exists.

**HOST-GATED (59).** Cannot run on a Windows host: physical Linux Vulkan
(416, 417), macOS Metal/Aqua/Seatbelt/signing (325, 342, 868, 1103, 1330,
1337, 1347, 1382), FreeBSD jails/QEMU matrices (319, 345, 961), QEMU guests
(1159, 1162, 1190, 1215, 1243, 1246, 1367), GPU hardware (511, 518, 521,
802, 1327, 1578, 184/185 Arduino/Cosmos+, 1573/1574 probe rigs), two-node
Linux workers (359, 364, 366), Linux Podman/jail/container lanes (358, 865,
938-arm, 946, 947), network-blocked fetches (1570). Closure = run on the
named host; most need only the existing rc74-spk/TIP seed, not a new
producer.

**FIX-IN-FLIGHT (41).** Active lanes with PRs or live claims: Windows
campaign 919/929/931/862/936/948/1136/1249/1278/1505/1506 (native
P3a→P3b→P4a→P4b build + deploy + full test sweep), gpu-lane-rel100
(505, 1309, 1334, 1572, 1571), lane-jit-sandbox / lane-mir-alias /
lane-mir-escape / lane-mir-async-ci (588, 1124, 1125, 1468, 1475, 1545,
1001, 1394-watch, 1504), bug-lane-1..4 (1314, 1395, 1427, 1561), rel100
bug-verify lane (1584–1587, 1588, 1590, 1591 family), seed/stage2 fix
verification on gb10 (1520–1522, 1530–1536), tracked reopened bugs with
landed fixes (1559, 1560, 1562?, 1568). Closure = land the open PR / finish
the claimed build, then flip the db row.

**OWNER-DECISION (12).** Named decisions: div/mod-by-zero non-hosted scope
(**1244**, package at `doc/08_tracking/owner_decision_package_1244_2026-12-22.md`),
architecture-rule Perl lock primitives (**1558**,
`owner_decision_package_1558_2026-12-22.md`), serialized server-side
admission for concurrent release merges (**1288**, ruleset bypass ruling),
renderdoc trusted-runner admission + 18 retained 4K/8K fixture rejects (507),
theme catalog design review stop (1422), riscv32 hosted-scope (1203),
approved trusted registry origin/provider identity (781), 4K frame-time
budget (1436), Windows GNU Stage-2 11-extern retention question (1220),
API-surface baseline acceptance (1282), KIPRIS/USPTO trademark filing (1575).

**CI-RUNNER-GATED (4).** 1583 (PR 19414 structural gate failed after merge —
release structural CI), 1529 (phase-ladder linux runner lost-log block,
repro verified; awaits a clean green run), 463 (extended-CI dedup selfcheck
steps verification), 361 (signed local build evidence into reporting GitHub
job).

## Headline answers

**(a) One week of lane work on this Windows host: ~40–50 rows (≈8–10%).**
All from TRIAGE-RESIDUAL. 74 of its 107 rows already carry passing evidence
in their blocked note (status flips, reconciliations, re-audits); ~35 of
those are XS/S effort (see effort tags below). Add ~10 small open defect
fixes that need no foreign host (1592, 1594, 1503, 1316, 1338, 1500/1501,
1507, 1508, 1519, 1556). The remaining ~60 triage rows are real multi-day
implementations (WASM step 4, QUIC, pure-Simple linker, TieredJit/EntryCell,
JS-engine JIT bridge) — closable but not in a week.

**(b) Producer availability: ~285 rows (≈59%).** The 260 PRODUCER-GATED rows
plus the 25 FIX-IN-FLIGHT rows that complete only when the same Windows
P4/Stage-4 binary lands (919 family followers). The single highest-leverage
action in the entire db is finishing campaign 919/929: it unblocks the
umbrella row 725 and mechanically converts ~200 rows whose specs already
pass on the seed. Estimate: a successful P4 admission week converts
100–150 rows within the following week (re-run + receipts), and the rest
(~110) need additional foreign-host or design work.

**(c) Owner decisions: 12–18 rows (≈3%).** The 12 OWNER-DECISION rows plus
~6 decision-embedded blockers inside other buckets (507's 28 still-red
assertions, 1422's design stop, 1244/1558 packages awaiting signature).
Each is a same-day closure once ruled.

## TRIAGE-RESIDUAL list (107 rows a host-side lane can close/fix)

Effort: XS <1h, S <1d, M 1–3d, L >3d.

| ID | Pri | Effort | Close condition |
|---|---|---|---|
| 1 | P3 | S | Promote Unreachable MIR path to self.error_fatal in switch_operators_calls.spl:5186 |
| 48 | P3 | M | Implement lambda default parameters (parser + typecheck + spec) |
| 309 | P2 | S | Write spec asserting a successful Vulkan window present (spec-only) |
| 323 | P3 | L | Complete src/lib/cc Chromium-mirror compositor backend |
| 329 | P3 | M | Record rendering perf historical-regression baseline |
| 335 | P3 | M | Build live-capture infrastructure for E7 domain evidence profiles |
| 344 | P2 | XS | Flip blocked→closed: fresh Windows receipts 33/33 + 31/31 PASS (goal_win_lane_b) |
| 372 | P1 | S | Publish isolated distributed-build draft PR (needs gh auth + deps 364/366/367 noted) |
| 408 | P2 | S | Flip driver_hir_forbids_written_any for non-interpret builds once written-Any count is 0 |
| 522 | P2 | M | Add array release to native lane (struct field array copy leak) |
| 532 | P3 | S | Burn strict-use census 31→0 then flip default |
| 533 | P3 | M | Resume postponed CSS/HTML/browser P3 items (deferred-past-1.0.0 ruling noted) |
| 581 | P1 | M | Finish rt_jit_sandbox cross-type matrix (PRs landed; verify residual cases) |
| 583 | P1 | M | Finish step-budget exactness + deadline read every 16384 ticks (PARTIAL #13403) |
| 584 | P2 | L | JIT HIR/MIR entry + guard/deopt exit so JS engine reaches shared JIT |
| 585 | P2 | M | Port rt_jit_* externs to pure-Simple binary + non-JIT facade |
| 587 | P2 | M | Delete SimpleScriptDomVm line commands (browser_session_loading.spl:410-622) |
| 594 | P3 | L | Second-trait dispatch cost: precompute vtable chains |
| 611 | P2 | M | Seed JIT: free short-lived class instances (borrow/factory/temp/static) |
| 661 | P2 | L | TieredJitManager exec_contract registration + ProfileKey counters |
| 662 | P2 | L | EntryCell on joinpoint_slots/hot_swap_pin with versioned retirement |
| 665 | P2 | L | JIR phase B linear memory bounds-checked load/store |
| 666 | P2 | M | Converge tiered_jit.spl and JS JitCompiler profiling onto shared route |
| 700 | P3 | S | Seed JIT bare-return raw-value codegen failure (lambda) |
| 709 | P2 | M | ReactDOM/Preact render support in Simple browser |
| 710 | P3 | S | Chart.js new Chart(canvas) bar render |
| 713 | P2 | M | GUI-effects inventory vs Chrome (transitions/hover/focus) |
| 715 | P2 | M | Layout readback for scripts (getComputedStyle/getBoundingClientRect/offset*) |
| 716 | P1 | L | WASM step 4: wasm→Simple MIR→Cranelift native compile |
| 743 | P1 | M | jit-loader race-safe generation leases + concurrent publication retirement |
| 747 | P2 | S | Delete old bootstrap scripts after 7-phase bootstrap lands |
| 793 | P2 | L | Optional central incident report server + credential-isolated GitHub worker |
| 804 | P2 | L | Pure-Simple linker for bootstrap phase 7 relink comparison |
| 878 | P2 | M | Seed JIT array leaks residual after 9 PRs (donor/closure paths) |
| 893 | P3 | S | Rust seed :? format parsing follow-up of PR #14492 |
| 895 | P2 | S | Drive sffi_hir_call_rows over full resolved tree; integrate authority census |
| 910 | P2 | S | SFFI contract-inventory remaining divergent externs |
| 911 | P2 | M | Torch dynamic facade remaining after registration-parity gate |
| 912 | P2 | S | Distinguish forced-timeout (137) cleanup from hard failures |
| 938 | P2 | M | B8-03 host agent v7 acceptance (Windows + Podman exec quality) |
| 952 | P0 | M | Finish tracking-doc-registration reconciliation (924 findings → triage classes) |
| 953 | P0 | M | Burn release P0/P1 bug priority batches with evidence |
| 954 | P1 | M | Burn remaining release bug/TODO debt in owner batches |
| 957 | P2 | M | Build/packaging docs/perf/architecture debt bundle |
| 963 | P1 | M | Audit release maintenance completion + evidence across phases |
| 973 | P3 | M | Secure host identity storage qualification (software impl) |
| 975 | P3 | S | Python oracle piped-process gaps (PeekNamedPipe landed; verify) |
| 976 | P3 | S | Restore retired backend runtime ABI specs after reland |
| 977 | P3 | S | Restore retired HIR lowering spec after reland |
| 978 | P3 | S | Restore retired module surface streaming specs after reland |
| 983 | P3 | XS | Cross-reference upstream SQLCipher fixture provenance vs TODO 447 |
| 986 | P1 | S | Restore WSL ubuntu-p2 filesystem health; qualify writable env |
| 990 | P3 | M | RB-LOAD-02 hot-swap ABI migration hook + pin/reclaim stress spec |
| 1090 | P2 | M | Torch facade 32 rt_torch_* registration gaps |
| 1106 | P2 | S | Wire Wave 5 robust-boundary/SFFI/library-unit checks into bootstrap.shs --verify |
| 1129 | P2 | XS | Close stage2 matrix pinned rerun (evidence PASS; retain receipt) |
| 1138 | P3 | M | Body-less @extern(runtime, rt_x) alias remaining pure-Simple gaps |
| 1139 | P2 | M | Seed JIT array capture by-handle vs interpreter by-value unification |
| 1191 | P3 | M | KernelLaunch grammar stream-slot frontend feature + spec |
| 1213 | P2 | M | SMF interpret-cache row writer live wiring (watcher_daemon) |
| 1217 | P2 | M | Owner-decision-3 mut-parameter migration (spelling out self fields) |
| 1221 | P1 | M | C runtime struct-only marker (codegen + 23/23 unit specs already PASS) |
| 1234 | P2 | S | Dotless/spaced list openers + bare selective-import rejection (specs PASS) |
| 1247 | P3 | S | Reconcile raw SFFI declarations with owners post-x86-cleanup |
| 1260 | P3 | S | Resolve 9 missing import sets (CUDA layout fields, file-backed block) |
| 1263 | P2 | S | Supply canonical identity/rank from compiler staging; enforce op map |
| 1264 | P3 | M | Review 59 remaining V0 candidates for real missing assertions |
| 1265 | P3 | M | Review 451 constant-assertion files from V0 sweep |
| 1277 | P2 | S | Scan census zero-exceptions follow-up (oneAPI/ROCm pins) |
| 1285 | P3 | S | Wire remaining orphaned parser/AST/binary checks |
| 1286 | P3 | M | Resolve 219 forbidden-extension findings; retire 29 fingerprints |
| 1299 | P3 | M | Declaration-side arity census (trace wiped symbols) |
| 1313 | P3 | S | Close CU-015 counter-test pair; confirm Windows 8t --lib clean |
| 1316 | P2 | S | bcrypt key_derivation array-length dispatch failure + 137 profiling |
| 1318 | P3 | M | Public symbol collisions from Stage 3 bootstrap; disambiguate by owner |
| 1333 | P2 | M | Triage 5847 assertion patterns; re-audit guard_wiring opt-outs (555+549) |
| 1338 | P2 | M | Text shadow mask retention after shutdown; Pair.key HIR fallback |
| 1340 | P3 | M | Persist Draw IR render-oracle verdict per HTML/CSS feature |
| 1361 | P3 | S | Bound pure-Simple driver worker cost; run trailing-default-param check |
| 1371 | P3 | S | Reconcile remaining private import pairs (1312 minus 2 SCV exports) |
| 1377 | P3 | L | QUIC provider + HTTP/3 transport integration |
| 1381 | P3 | M | Resolve HirExpr type-population ownership before method resolution |
| 1400 | P3 | M | Replace SPIPE005 assertion-free/setup-only examples with real assertions |
| 1416 | P3 | S | Reconcile rewound paths/held tests/truncated sources |
| 1417 | P3 | M | Reassess 148-spec live cluster against current owners |
| 1419 | P3 | S | Migrate malformed literal braces; measure W-STR-BRACE-001 residuals |
| 1444 | P3 | M | Resolve 30 dangling-reference census findings by owner |
| 1451 | P2 | M | fn-self ruling: migrate 40 discarded mutator calls in plain struct fns |
| 1452 | P3 | M | fn-self ruling: legacy std tree 247 self stores (47 in compiler_rust) |
| 1453 | P2 | S | fn-self ruling: flip lenient exemption in check_self_mutation_in_fn_method |
| 1456 | P3 | M | fn-self ruling (classes): enforce fn-is-non-mutating on class fn stores |
| 1458 | P2 | M | fn-self ruling: migrate 97 plain-fn self stores in src/lib + src/os |
| 1460 | P2 | M | Enforce struct fn receiver isolation in frontend; compare seed/Stage2/native |
| 1467 | P2 | M | Resolve integration-path audit findings; launcher + Rust/RISC-V artifacts |
| 1500 | P3 | S | Fix W_RECEIVER_COPY_WRITE gaps (mut params/method receivers) |
| 1501 | P2 | M | Self-hosted plain-fn receiver value-copy parity bug |
| 1503 | P1 | XS | Run config/mcp/install.shs (Codex + Kimi MCP); record evidence |
| 1507 | P3 | M | Stage 2 e1 mut-param fill regression 8.4-8.8s vs 7.5-7.9s; profile |
| 1508 | P3 | M | seed_by_value_param relink residual JIT divergence |
| 1519 | P2 | M | seed_push_tail_and_byval_aliases fix (reopened) |
| 1556 | P2 | M | native_text_rc3 char_from_code loop 6x slower (linked bug) |
| 1562 | P2 | S | Close tracked reopened theme-package bug (VP in bug db; verify + flip) |
| 1564 | P3 | XS | Close scv_reclamation native-heap-registry row (bug closed 2026-12-20) |
| 1577 | P2 | M | SPipe native MC/DC: streaming worker route rejects instrumentation |
| 1579 | P2 | M | Produce native Windows execution evidence for app/rendering qualification |
| 1592 | P2 | S | Security: judge loopback by parsed host in four sibling checks |
| 1594 | P2 | M | Land ui_web_ws session layer (ui_web_ws_admit/handle_client_frame; spec 0/7) |

### Top-10 highest-value triage rows (9 annotated in todo_db.sdn; 1594 has an
empty note field, so no in-quote annotation was possible)

1. **952 (P0)** — release-maintenance identity reconciliation; checks mostly PASS,
   924 registration findings left to class. Biggest P0 closeable host-side.
2. **953 (P0)** — release P0/P1 bug priority batches; pure burn-down with evidence.
3. **954 (P1)** — release bug/TODO debt batches; same shape as 953.
4. **963 (P1)** — release-maintenance completion audit; pairs with 952.
5. **1221 (P1)** — C runtime struct-only marker; unit specs already 23/23 PASS.
6. **1503 (P1)** — one-command MCP registration + evidence; cheapest P1 in the db.
7. **344 (P2, blocked)** — Windows container qualification; receipts already 33/33 + 31/31 PASS, needs status flip with retained evidence.
8. **1594 (P2)** — ui_web_ws admission spec fails 0/7; missing session layer is concrete and in-repo.
9. **1592 (P2)** — security loopback parsing in four checks; small, high-severity-class fix.
10. **1333 (P2)** — 5847-assertion-pattern triage + 555 opt-out / 549 unwired-orphan re-audit; the verify-gate hygiene sweep.

Fast-follows: 1564, 1129, 983 (XS status flips), 1264/1265 (V0 assertion review).

## Caveats

- 8 db lines failed the strict row regex (multi-line quoted descriptions, ids
  417, 1479, 1480, 1481, 1510 among them); read by hand — all are open
  compiler/bug rows consistent with their neighbors' buckets (host or
  fix-in-flight), so counts are unaffected at bucket granularity.
- Bucket assignment is by *primary* gate; ~30 rows carry a secondary gate
  (e.g. HOST-GATED rows that will also want the admitted binary for final
  re-verification). The headline ranges above absorb this overlap.
