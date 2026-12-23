# Release 1.0 language reference and acceptance completion

Baseline reviewed on 2026-12-20 from `release/1.0.0` at
`99e7b732f6bde98b6508dd1b02065fd1b1fd89c5`. Scope includes the
[quick reference](../../07_guide/quick_reference/syntax_quick_reference.md),
[language syntax guide](../../07_guide/language/syntax.md),
[type system guide](../../07_guide/language/type_system.md),
[specification index](../../06_spec/README.md), and the claims in the draft
*I Built Simple, an Extremely Typed Language for LLMs*.

## Findings and priorities

| Priority | Finding | Change or completion condition |
| --- | --- | --- |
| P0 | Whole Markdown and source-comment lanes could report `pass` after an exit-zero run with no examples. | Require a single consistent lane summary with positive passing coverage. Pin the child to the executable that owns the receipt. Mutation fixtures exercise zero, missing, duplicate, skipped-only, accepted failures, errors, and inconsistent totals. |
| P0 | Structural trace CI used PR range variables. The merge-queue route exercised only the gate self-test. A target renamed or deleted could leave references in untouched files. | Check the combined candidate against its supplied base. Resolve paths from that snapshot and add a synthetic two-PR merge that fails until its dangling reference is repaired. |
| P0 | The specification landing page displayed one generated Math DSL feature and called missing files residual. | Keep stable navigation in `README.md`. Mark generated `INDEX.md` as invocation-scoped documentation, and propagate index write failure to the command exit. |
| P1 | The guide called `:=` a `val` synonym even though the quick reference has no token-level acceptance. The quick reference included runnable-looking ownership and import fragments with no result oracle. | Use `val` in public guidance, retain `:=` as pending, and distinguish runnable transcripts from syntax excerpts. Add output checks for bindings, function return, interpolation, ranges, pipes, and named and positional construction. |
| P1 | The draft calls `configure_queue(7_qid, 64_qdepth)` and says the compiler rejects a swapped call. The historical Linux rc.77 Phase 1 rejects the suffix spelling early. The same interpreter accepts the swapped constructor call far enough to reach its body. | Publish an explicit constructor example with a behavior check. Qualify registered suffixes and rejection of swapped arguments through the current `check` and AOT paths before extending the claim. |
| P1 | The draft accurately describes several partial implementations, but the evidence has different scopes and dates. | Attach the exact artifact and target for each execution claim. Use the evidence table below to decide which claims can be strengthened. |

## 1. Executable Markdown and compiler support

1. **Inventory the public surface.** Use the grammar registry and the curated spec index to inventory syntax from variables through traits, ownership, macros and AOP. Record the guide heading, owning source, supported modes, Markdown example, SSpec scenario, and prerequisite support profile. Prioritize missing nominal type, optional access, container, checked literal, alias, method and resource examples. Keep unfinished or project-dependent fragments in `text` fences with a link to the controlling design or example.
2. **Exercise the real behavior.** Use prompted `sdoctest` fences for output or a complete `simple` fence with assertions for side effects. Keep each public example copyable. Cover a correct program and the wrong behavior for every critical claim. An interpreter transcript covers the shown interpreter behavior. Compiler rejections belong in a `check` or native SSpec that checks the diagnostic and source span. A timeout, parse failure in setup, or missing executable cannot satisfy a semantic rejection.
3. **Qualify the queue pilot.** Put a public queue operation and its nominal types at the actual API boundary. Test distinct IDs and depths with matching payloads, types nested in an exported record, invalid range, queue empty, visible completion, and past-end access. Compile the swapped arguments independently with the intended diagnostic at the call site and verify that no body-entry marker is written. Add same-suffix across independent modules, explicit import/re-export, raw integer rejection, and generic container/callback cases. Reuse the scoped unit registry and semantic type identity, including under incremental compilation. Test public API lint at every reachable leaf of the exported graph with the existing ABI exemption and ratchet policy.
4. **Establish compact syntax parity.** Reuse `test/01_unit/language/placeholder_lambda_fn_param_value_spec.spl` and the tracked callback issue. Compare `_1 + 1`, an explicit lambda, and a named function through the same user-defined callback. Exercise typed and dynamic call paths separately, including arity and interpolation. Similarly test `.?`, `?.`, `??`, text indexing, lazy import first-use behavior, and trait dispatch against the intended interpreter, LLVM, and Cranelift paths. Keep `:=` pending until its actual token passes parse, diagnostics, and execution tests. For ownership, run the exact positive and moved-use fixtures in `test/02_integration/compiler/ownership/hir_ownership_preflight_spec.spl` and retain ambiguity as an explicit diagnostic.
5. **Remove measured overhead.** Profile candidates before changing defaults. On Markdown runs measure files discovered and read, fences extracted/executed, repeated imports and preamble bytes, subprocess count, wall time, and peak RSS. The runner currently extracts runnable documents during discovery and extracts them again when executing or listing. Compare streaming one extraction per file against caching parsed files and report the memory trade-off. Preserve the existing per-example isolation, reusable definitions, and source locations. For hot loops, measure placeholder/explicit/named callback equivalence and allocations before sharing their lowering. Keep the established LLVM and Cranelift routes unless the new route passes parity and improves the target metric.

The `config/sdoctest.sdn` defaults exclude `doc/06_spec/**`. Run authored guide examples explicitly. Regenerate generated manuals from the owning SSpec with `--no-index` for incremental work, and check generated links and scenario IDs against source. Run the full index generation separately and record its discovery scope.

Run both typed-queue matrices through the managed native lane with its admitted
CLI, producer receipt and matching worker inputs. [Typed-queue command](../../../test/fixtures/unit_native/typed_queue.md#managed-native-qualification)

```sh
SIMPLE_BINARY="$candidate" SIMPLE_TEST_BINARY="$candidate" "$candidate" test --sdoctest doc/07_guide/quick_reference/syntax_quick_reference.md --mode=interpreter --no-db
SIMPLE_BINARY="$candidate" SIMPLE_TEST_BINARY="$candidate" "$candidate" test --sdoctest doc/07_guide/language/syntax.md --mode=interpreter --no-db
SIMPLE_BINARY="$candidate" SIMPLE_TEST_BINARY="$candidate" "$candidate" test --sdoctest doc/07_guide/language/type_system.md --mode=interpreter --no-db
```

For a native example use an explicit `--native-backend=llvm` or `--native-backend=cranelift` on the supported example set, with `SIMPLE_NO_STUB_FALLBACK=1`. Record the backend, toolchain, and child completion receipt. For expected compile failure invoke the checker separately. The current whole-lane `--mode=native` label alone does not identify an AOT Markdown child.

### Windows P4a producer failure

The Windows x64 MSVC LLVM file-to-object trial used source
`b0a7ac27232c56dcddbbae3ddc1d62e347115314` (tree
`51bcac60c499883256fc9ec4d3fcb84d4da8eba4`). Its Stage 3 bootstrap-only
RC.75 producer came from `c6a67125d50e955a2d8b9a46ebb64eaf06b487c9`.
The producer binary matched the launch receipt SHA-256
`7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a`.
The P4a debug CLI build reported `E-BACKEND-LLVM-CONST-TYPE` in
`CompilerDriver.parse_full_frontend_unscoped_selected_v1` at
`src/compiler/80.driver/driver_source_parse_selected.spl:369:22`.
The error named `Const 0:i64` and void destination `_69` at the untyped
`if`/`match` join. See `p4-cli-debug-xray.log` lines 178582–178592. The
retained per-module diagnostic has SHA-256
`7960e3f506bd2cfdb8a6accaebd27fe4346353b4ebf090e92b60f8c2f9070888`.
Other work continued after the module failure, and the launcher had no terminal
result when inspected. No full CLI or test execution was qualified.

The affected driver blob matches protected `6a0bc5e6f800d14b2f6dfa4060d4e25ba28982f5`.
The RC.75 producer source predates the F1 MIR join fix, which is present in
the protected sources. The failure matches the [tracked F1 defect](../../08_tracking/bug/native_const_type_void_untyped_if_match_value_join_2026-12-03.md).
The [MIR fix](https://github.com/ormastes/simple/pull/16734) and the [native F1 oracle](../../../test/01_unit/compiler/native/native_untyped_if_match_value_join_spec.spl)
cover the value-producing join. The current evidence does not identify a new
regression in the fixed producer.

The [December 14 report](../../09_report/release/rel100_carbon_p3_p4_build_2026-12-14.md)
records that Phase 3b producer `cf92ec19c9376b85675f75550cb3b7c9f70298caebfc4430ea7087ec802f4965`
(SHA-256, source `20ef59ee27b4c08dfa79aba9b0d585eb603a12b1`) compiled all
1,742 modules in strict P4a without this diagnostic. That strict attempt did
not link the CLI. The separate linked historical Gen4 CLI passed the native
F1 fixture. Its interpreter failed a `std.spec` field read and timed out on
a compiler-importing spec. Reuse of the historical producer requires the
exact retained bytes, provenance, and admission. Its current availability
has not been verified.

With an admitted full CLI produced by a Phase 3 or later compiler containing
the fix, run the focused MIR checks in the current candidate checkout.

```sh
export SIMPLE_TOOL_DIR="$admitted_tool_dir" WHOLE_TEST_RUNNER_SHA256="$test_runner_sha256"
export SIMPLE_BINARY="$candidate" SIMPLE_TEST_BINARY="$candidate" SIMPLE_NO_STUB_FALLBACK=1
"$candidate" test test/01_unit/compiler/50.mir/untyped_if_match_value_join_slot_spec.spl --mode=interpreter --no-db
"$candidate" test test/03_system/compiler/mir/untyped_if_match_value_join_acceptance_spec.spl --mode=interpreter --no-db
```

Retain the fresh results and use the [focused Markdown receipt command](#markdown-extraction-measurement)
and [managed native queue commands](../../../test/fixtures/unit_native/typed_queue.md#managed-native-qualification)
for their separate acceptance claims.

## 2. Traceability acceptance and lint/CI rollout

Extend the existing [Caret traceability acceptance plan](../sys_test/caret_traceability_enforce_and_view.md) and [extreme typing design](../../05_design/extreme_typing_traceability.md). Start with one real queue requirement and its public symbol. Reuse allocated IDs and stable anchors in both directions. The path is requirement → acceptance criterion → public or internal API → scenario → observed evidence. A configured proof obligation additionally links to its formal evidence and the concrete covered writers. Research/design ancestry stays separately queryable. The denominator is applicable acceptance criteria per subject, profile, and backend. A file, URL, generated manual, or linked but unexecuted scenario contributes zero passing credit.

| Acceptance | Run and mutation |
| --- | --- |
| J01/J02, allocation | Run two independent `spipe artifact ensure` clients with the same request key, then another with a conflicting path. Assert one owner across retries and a deterministic diagnostic for the conflict. Re-read the ledger after interruption and restart. |
| J03, candidate topology | Replay the combined merge fixture now added to the structural gate. Execute the hosted `pull_request` and `merge_group` routes and the SCV typed gate on the same Git fixture, including a rename and an untouched consumer. Check the named reference and source location, then repair the reference and require green. |
| J04, generated manuals | Generate a manual from a source scenario. Resolve the heading, acceptance ID, source path and evidence attachment in both directions. Delete a scenario or edit a spec while retaining old evidence and require invalidation. |
| J05–J08, coverage | Change one backend's obligations, run with instrumentation disabled, reuse one canonical module across two features, and vary a VHDL state × command table. Check Caret's TUI/GUI and CLI/MCP projections against the same typed snapshot. Keep behavior verdicts and instrumentation coverage independent. |
| J09, formal writer | Compile the guarded queue read and a reset writer that bypasses the invariant. Require the formal trace gate to identify the mutated writer even if the happy path passes. Bind the model and every covered writer to the exact admitted source. |
| J10/J11, lifecycle | Deliver a stale evidence run after switching agents or revisions and reopen a fixed bug through a real counterexample. Check isolation of selections and artifact history, and preserve the bug's prior fix revision. |
| J12, index integrity | Corrupt or remove an index, interrupt publication, and create a new commit with stale evidence. Check partial/stale UI states and CI exit `2` whenever mandatory inputs are missing. Compare normalized node/edge sets for incremental and full rebuilds. |
| J13, fast path | Measure cold, warm unrelated, warm related, and queue-merge cases on the real compiler and SCV paths. Warm unrelated builds should introduce zero trace subprocesses and zero Markdown reads. Report SCV capture separately from compilation and linking. |

The paths-only SCV `trace-gate` reports incomplete evidence and exits `2` in
preview and `--freeze` when it has no verified registry. The dispatcher,
adapter, and integration spec from [Caret suite PR #59](https://github.com/ormastes/simple-caret-suite/pull/59)
(merge `0d8bb32d022a`) were backported to Simple in `dc16d8827ec9`. The
[hosted check](https://github.com/ormastes/simple-caret-suite/actions/runs/50762610541/job/156645472105)
for Caret head `ae502c9feb86` failed to find an attested Linux x86-64 RC
`.spk`. Its compile, native probe, and test step was skipped.
Run both SCV dispatch and typed evaluator specs with the admitted full SDK.
Corruption and interrupted-publication tests still require a registry publisher
whose output is bound to the candidate revision.

The Linux S1/S2 interpreter artifact has a data-only intake check. From a
trusted tools checkout, `node scripts/check/fetch-queue-pilot-intake.cjs --repository ormastes/simple --run "$run" --attempt 1 --workflow-sha "$protected_sha" --candidate-sha "$protected_sha" --output "$fresh_intake_root"`
authenticates the original successful protected Actions run and exports six
files and `intake.sdn` under `$fresh_intake_root/ready`. The current acquire
command requires the same protected revision for workflow and candidate.
With repository credentials absent, run
`node scripts/check/verify-queue-pilot-intake.cjs --repo "$candidate_checkout" --candidate-sha "$event_sha" --intake "$trusted_intake" --evidence-dir "$receipt_files"`
from a trusted tools checkout. Use `ready/intake.sdn` and the `ready` directory
for these inputs. The verifier checks the six file digests, exact candidate,
managed attempt and production receipt verdicts. The required PR and
merge-group workflow runs the offline controls for changes to the receipt
path. These exercise missing, stale, zero-execution and duplicate receipts.
The [deliberate zero-execution PR](https://github.com/ormastes/simple/pull/18990)
changed only the verifier's count minima after adding a coherent zero-execution
fixture. Its [hosted required check](https://github.com/ormastes/simple/actions/runs/50691356245)
passed structural trace enforcement, then exited `1` with 27 passing controls
and one failing zero-execution refusal. The correct verifier passed all 28
controls with the same fixture. The deliberate PR closed without merging.
The [rename-only J03 control](https://github.com/ormastes/simple/pull/19004)
kept the queue trace declaration unchanged and moved one governed architecture
document without changing its bytes. The [hosted required check](https://github.com/ormastes/simple/actions/runs/50699830825)
at `9ea791aa8e0f02bd8651dc927824310d32d38b45` exited `1` with `TRACE-REF`
and `R-DANGLING-REF`, naming the old path and the existing declaration. The
draft closed unmerged. The [release fix](https://github.com/ormastes/simple/pull/19003)
passed its separate healthy run on the same base.

The following standard `pull_request` jobs verified refusals on the GitHub
synthetic merge candidates. All four fixtures closed unmerged.

| Mutation | PR head | Event base | Synthetic merge | Required traceability result |
| --- | --- | --- | --- | --- |
| The queue manual section `S2 reset pending` names `AC-QUEUE-99` in place of `AC-QUEUE-02`. | `985979f28c070e275a79d9df3460e48fe8cb5dcc` | `58d6f32cf1b6932710d995ee6119f68efd977016` | `750e51f262164402cc230c8e26fbad46957fdf21` | Exit `1`, `TRACE-REF` rule `R-QUEUE-MANUAL-BINDING-S2`. [Hosted job](https://github.com/ormastes/simple/actions/runs/50932162613/job/157226983402) |
| A synthetic SSpec receipt names an earlier commit with the same tree, and its fixture checksum is recomputed. | `3a6aa8ef80783320590dd1ad8f428a9cdc22abf5` | `4fba817cca6f0374e390763dd50942b5326ad86a` | `2edf39b74fdeb02838c39eec1be22cd7dd7a4952` | Structural replay passed. The selected Node suite passed 56 of 57 cases and exited `1` on `SSpec field source_commit mismatch`. [Hosted job](https://github.com/ormastes/simple/actions/runs/50765984931/job/156656703742) |
| The verifier permits zero broad SSpec executions. | `e3445dc7636af1c10c6e47039b552142f0e7d12b` | `6fbca4a888a93b79805c754958d3d62c3ad2e28d` | `3055ff77f54028b1f48fe8011de814f2bb5f9324` | The selected Node suite passed 59 of 60 cases and exited `1` because `zero broad or pilot tally is refused` reported `Missing expected exception`. The missing-receipt control passed. [Hosted job](https://github.com/ormastes/simple/actions/runs/50940153034/job/157253960537) |
| Synthetic queue worker events name the Phase 3 producer digest in place of the selected full CLI digest, and the event file checksum is recomputed. | `ebe682c3ead107e05794bd1bf0052ae2051954cb` | `abd2358f92493397ef5d36781836b437a8f6664b` | `6ab93ce79ee06872305a90d9b064f3022218d5cc` | The selected Node suite passed 59 of 60 cases and exited `1` on `queue events do not bind the managed attempt and compiler`. The zero-execution and missing-receipt controls passed. [Hosted job](https://github.com/ormastes/simple/actions/runs/50941165320/job/157257353176) |

In a scratch clone, fetch the queue manual candidate and replay the trace gate.
The expected result is exit `1` with the same `TRACE-REF` rule.

```sh
git fetch origin 750e51f262164402cc230c8e26fbad46957fdf21
git switch --detach 750e51f262164402cc230c8e26fbad46957fdf21
sh scripts/check/trace-enforce-gate.shs --range \
  58d6f32cf1b6932710d995ee6119f68efd977016..750e51f262164402cc230c8e26fbad46957fdf21
```

For the zero-execution and stale-worker controls, fetch and check out the
corresponding synthetic merge in the table (one at a time). Then use the same
Node command as the required PR step. Each candidate has one intended failing
test and exits `1`.

```sh
node --test scripts/check/tests/queue-pilot-intake-test.cjs \
  scripts/check/tests/whole-test-actions-handoff-test.cjs \
  scripts/check/tests/pack-release-pr-source-test.cjs
```

The receipt results cover synthetic evidence validation. Qualified interpreter
execution and hosted `merge_group` validation remain pending.

`ormastes/simple` is public and owned by a user account. GitHub requires
organization ownership for a public repository to use its native merge queue.
At this review, the effective `release/1.0.0` rules had no `merge_queue` rule,
and the Actions API reported zero `merge_group` runs. The combined
`merge_group` candidate still has offline fixture coverage. [GitHub merge queue availability](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/configuring-pull-request-merges/managing-a-merge-queue)

The source-only broker packs the official `refs/pull/<number>/merge` ref.
The SPipe self-review broker resolves the live PR head and publishes
`SPipe Self Review Admission` against that SHA. Before production rollout,
protected group admission must authenticate complete group membership,
validate each live PR admission, and bind the required check to the exact
merge-group SHA.
The [integration required check](https://github.com/ormastes/simple/actions/runs/50690451139)
passed all 28 controls at `de1d9a9cc3c8`. Its final freshness check refused the
candidate because the release base advanced during validation. The separate
[offline workflow](https://github.com/ormastes/simple/actions/runs/50687036783)
passed all 11 intake controls at `fa480e5b57aa`.
Two later hosted release PRs each passed traceability, the full seal step,
evidence-digest checks and all 120 fast-gate rows. The final freshness step
exited `1` because the release tip had advanced past the first parent of each
checked merge. The exact candidates, landed trees, log digests and replay
commands are recorded with the [hosted stale-base evidence](../../08_tracking/evidence/langref_hosted_stale_base_2026-12-21.md).
Native typed API acceptance requires its own evidence. Qualifying a distinct
PR or merge-group revision still requires a protected control workflow and
candidate execution without repository credentials.

The bare source observer in [PR #19320](https://github.com/ormastes/simple/pull/19320)
reads an exact candidate or protected base from the privately held,
unchanged output of the source materializer. It requires independent
workspace receipt and Git reader digests and reports the source blob and
literal path spans. At `aca4cfc01b423a1880c057fb32c8cdb51988ece7`,
the retained [PR #18997](https://github.com/ormastes/simple/pull/18997)
candidate and base each produced six verified path spans. Linux Git
2.43.0 under WSL2 reproduced the Git Bash candidate output byte-for-byte,
with SHA-256
`d42061efb5f0743d38e160c15274f8501dd636709df7575f2220a08851e33e2d`.

Run the stock fixture with Git, Node.js and a POSIX shell. It constructs a
pack, invokes the production materializer, and checks both roles and
refusal of a wrong receipt pin with zero output.

```sh
node --test --test-name-pattern='materializes exact shallow bare Git data' \
  scripts/check/tests/whole-test-actions-handoff-test.cjs
```

The Git Bash run passed both selected tests with zero skips. The retained TAP
SHA-256 is `be9eccb4d5eb9c7dfe8fb70e99dd565677ffa0587c872703fce6e85ed710da74`.
The observation covers selected source paths. J03 still requires the typed
registry, same-ID path reconciliation and hosted merge-group verdict.

For a direct release PR, the trusted control checkout can sample the official
GitHub.com merge ref with the identity-only checker. It requires an open,
mergeable PR and checks the official commit's ordered parents against the
current protected release tip and exact PR head. The control revision check
establishes protected ancestry. Workflow bytes, the execution run and current
ref freshness still need checking when credit is assigned.

```sh
node scripts/check/snapshot-release-pr-candidate.cjs --repository ormastes/simple \
  --repository-id 1175797696 --pr "$pr" --control-workflow-sha "$control_sha" \
  --candidate-sha "$official_merge_sha"
```

1. **Fast structural gate.** Extend the current required job with changed guide link and fence checks. Cover CRLF, nested Markdown, comments and opaque examples. Ratchet new broken anchors and new hidden or skipped coverage, using reason, owner and expiry for an exception. Keep Git tree reads limited by path triage. Test additions, removals, renames and staged/dirty isolation.
2. **Focused executable gate.** Use the existing SDoctest and SSpec owners. In a PR lane, select affected authored pages and their stable example/scenario IDs from a reviewed inventory, then run those exact cases. Check affected accepted IDs, counts and actual execution receipts. Fail on missing/zero execution, exceptions that increase, a missing tool, timeouts or mismatched candidate identity. Run a positive control before each negative route. Begin as reported evidence, then promote after the clean baseline and failure mutations are observed on PR and queue events. Offline inventory integrity and diff-driven example selection (`scripts/check/select-language-reference-examples.shs`, [#20047](https://github.com/ormastes/simple/pull/20047)) now run in `required-gates.yml`; live execution stays gated on an admitted Phase 4 CLI.
3. **Release-level execution.** Keep the four existing whole-test lanes on release pushes or dispatch. Produce a full CLI from an admitted Phase 3+ compiler, and use the same admitted full CLI and runtime capsule for the dedicated smoke and its workers. Record checkout commit, compiler source commit, producer phase, host/ABI, artifact identity, test selection, counts, elapsed time, and linkable logs. Reject assumed phase stamps or reused receipts that do not identify the actual compiler source. Use clean-host install, `simple --version`, Hello, and one known-positive and known-negative test to confirm package routing.
4. **Typed publication gate.** Turn on touched-policy errors in the SCV adapter when its graph agrees with a cold rebuild. Start at the queue pilot, then apply by declared profile. The required merge gate needs exact typed read/write ownership, a coverage denominator, and source-bound formal evidence where selected policy requires it. Links from the structural gate remain a fast independent check.

## 3. Evidence needed to strengthen the article

| Claim | Current evidence and completion condition |
| --- | --- |
| Extremely typed APIs and strictness | The public API lint has an export graph and exemptions. Strictness profiles and GC modes are separate configuration axes. Admit the queue compile/diagnostic matrix for the documented SDK. Publish a tier/engine matrix from observed results. Reuse the [strict no-GC ownership guide](../../07_guide/compiler/strict_nogc_ownership_gate.md) for the admitted route. |
| Verified queue behavior | `Queue.lean` in the NVMe emulator models a guarded cursor over appended entries. The model and guard mutation were replayed on Windows. Generate or formally connect the model from the actual guarded Simple function with `@verify`, bind the lowering and runtime assertion coverage, and replay against the shipped artifact. Use the [Lean workflow](../../07_guide/compiler/lean_verification_workflow.md) evidence levels. The old recursion issue was repaired and the bounded worker still needs a successful qualified run. |
| MDSOC visibility | CLI/MCP/LSP expose requester-relative visibility, with tests of the projections. Exercise the same-layer and outside-feature views through real entry points, with and without a requester and after an export mutation. The claim about end-to-end trace enforcement follows Section 2. |
| Loader, macros, AOP and Spy | Qualify hot-swap against interface, ABI and policy mutants, then race replacement with a live pinned caller and confirm rollback and reclamation. Run matching hygiene and advice scenarios through actual backend entry points. Replay complete, lost and truncated Spy event streams through the shipped decoder and check incomplete profile labeling. |
| JIT and native performance | The December Windows results are historical observations for the tested cases. Repeat on an admitted candidate with checked outputs, matched workload and host, and separate startup from warmed throughput. Publish raw samples, median, p95 and peak RSS. Prioritize the array/map gaps and check cold/warm compilation before optimizing. |
| Firmware, SimpleOS, JTAG and RTL | The host NVMe path, RV32 GHDL SimpleOS boot, and RV64 Linux handoff demonstrate different targets. Qualify the no-allocation firmware on an admitted image, measure IRQ and storage operations, and record QEMU, generated RTL simulation and board runs independently. The remote JIT upload/run and the proposed target-memory interpreter need distinct receipts. |
| SIMD, GPU and distributed execution | Check each advertised CPU/SIMD/GPU device with CPU-reference output, no fallback for required acceleration, and end-to-end time including transfer. GPU parsing stays a CPU-fallback/required-diagnostic claim until a backend passes token/AST/error parity and a crossover benchmark. For orchestrator acceptance replay Windows to Linux ARM64 with container PTY and writer lease transfer, then run the actual provider through the same route. |

### Guarded cursor model replay

At checkout `ebc1ee9ce07f62e14c8b23a931622b953ea076c7`, the model blob `2e23312ad76c378e2d12ce55350cd5aa027ad225` passed on `x86_64-w64-windows-gnu` using Lean 4.33.0, toolchain commit `d8b18978322de05a8f3dba51ef03cf5461676c17`.

```sh
elan run leanprover/lean4:v4.33.0 lean examples/09_embedded/simpleos_nvme_fw/emu/proofs/Queue.lean
```

In a temporary copy, changing `guarded_reap_in_bounds` to admit `head ≤ count` while retaining the strict postcondition made `omega` reject the proof at `head = count`.

The completion-queue proof at `0dd7b89673ce67b5fd41b3e7b50875011847a6cf` covers initialization, all three column appends, and the guarded read and advance. The [emulator README](../../../examples/09_embedded/simpleos_nvme_fw/emu/README.md) maps the handwritten model to `nvme_device.spl` blob `d40fc4b5519e289a8b31be8cc97bcdff826048a0`. Lean 4.33.0 at the toolchain commit above accepted proof blob `0ee1795edcf80d5939dd8bd70171ab6ebb4c609e` on x86-64 Windows using this command from the emulator directory.

```powershell
lean +leanprover/lean4:v4.33.0 -T 100000 proofs/Queue.lean
```

Both mutations returned exit 1. Changing `q.infoLen + 1` to `q.infoLen` failed `CQ.post_valid`. Changing `q.head ≥ q.cidLen` to `q.head > q.cidLen` failed `CQ.reap_safe`. The model assumes sequential successful appends without integer overflow. Compiler lowering, production `@verify` and shipped runtime execution still require separate evidence.

The signed cursor lemma `cq_signed_head_increment` proves that a ready
`head < count` keeps the increment representable as an i64 and at most the
count. This discharges the cursor's overflow assumption. Append correctness
still assumes successful pushes with representable lengths. Replacing the
strict premise with `head ≤ count` makes Lean reject the theorem. At the
signed maximum, the weakened premise allows a wrap to the signed minimum.

For the production scalar guard, run the source model harness from the clean
candidate checkout with the revision and digest from its qualified CLI receipt.

```sh
CQ_SOURCE_COMMIT="$source_commit" SIMPLE_BIN="$candidate_cli" \
  SIMPLE_BIN_SHA256="$candidate_cli_sha256" \
  sh examples/09_embedded/simpleos_nvme_fw/emu/proofs/check-cq-source-model.shs
```

Retain the harness SDN receipt and SHA-256 manifests with the raw MIR-derived
Lean export, checked Lean input and tool output. Start from an isolated checkout
with verified imports. `--preflight` checks Git-reported changes, five exact
Git blobs, and the CLI digest without executing the CLI. The full run checks the
exported guard and its signed cursor corollary in Lean. J09 still requires connecting the typed writer inventory
to the formal gate and running the clean and uncovered reset on the qualified
CLI.

[PR #19523](https://github.com/ormastes/simple/pull/19523) (`841bc1524b968612010a09a2415d949a307e69ff`) added `--handwritten-proofs` source-bound custody checking (`scope: "handwritten_models_only"`, `grants_acceptance_credit: false`) to `check-cq-source-model.shs`. Local verification with Lean 4.33.0 (`lean_sha256: dd86e9b24990b1da425ea4af910f016e4db8f9a25c9ddad27bc6bee3690e677f`, `proofs_manifest_sha256: d22ec38c79c77915c222998cdc6246b2a7312010430236a8c1809b6996fed1b0`) passed 4/4 handwritten proofs with 0 trust bypasses and rejected both dirty `Queue.lean` and committed `sorry` negative controls. [PR #19533](https://github.com/ormastes/simple/pull/19533) (`49db65efea9fcd24e63f2f737c6f4fcda0cc8c5b`) retained J09 unbound `Runtime`-origin direct call-site diagnostics without granting proof credit (`NOT_CHECKED`). MIR-derived Lean export and J09 runtime SSpec execution remain pending an admitted Phase 3+/4 CLI.

### RV32 NVMe BRAM RTL analysis

The J08 reduced-domain projection uses the real RV32 GHDL waveform. From the
exact source checkout, run `node scripts/fpga/check-rv32-nvme-opcode-wave.cjs
--output build/j08-wave --ghdl <ghdl> --ghwdump <ghwdump>` using programs from
the same GHDL installation and a fresh output directory. The receipt pins the
Git inputs, waveform hashes, CSV, and generated `caret_rv32_wave_spec.spl`.
The declared domain contains opcodes `0x06` and `0x02` and three mailbox and
completion states. A single repeated opcode exercises three of six pairs.
Varying the opcode exercises six of six. These counts describe modeled firmware
and the named states.

Retain the producer's receipt digest with the GHDL run evidence before moving
the artifacts. From the same candidate checkout, verify the retained output
before and after running the generated SSpec with the admitted full CLI.

```sh
sh scripts/fpga/run-rv32-nvme-wave-spec.shs build/j08-wave \
  "$retained_receipt_sha256" "$candidate_cli" "$candidate_cli_sha256"
```

Use the absolute CLI path and SHA-256 from its existing admission receipt.
The gate checks the clean tracked source revision, waveform receipt, generated
SSpec and CLI before and after interpreter execution. It requires one passing
scenario from the generated fixture and publishes its bound result at
`build/j08-wave/caret-run/receipt.sdn`. Keep that receipt with the original
GHDL receipt and `caret-run/sspec.log`. Failed attempts retain the SSpec and
gate logs in the same directory. Use a fresh waveform output for a new attempt.

The host-driven H1 AXI endpoint simulation passed at candidate
`da431d63a0f55a23d6566067047b505b379c905a` on Windows x86-64 using GHDL
5.1.1 mcode. The RTL tree was `75184a17608ca96effd0bb2d8b736a19b8748ce4`.

```sh
sh scripts/fpga/ghdl_rv32_nvme_host_axi_mmio.shs
```

The testbench passed two command fetch and completion DMA sequences,
interrupt assertion and clearing, and rejection of an invalid controller
configuration. It emitted `RV32_NVME_HOST_AXI_PASS` at 1,895 ns. The simulation
log SHA-256 was `74fbf2c6ca4593719e2abb5efedcf8bcaba27312c3932d1585e0089bbdf605d3`.
The testbench supplies the firmware responses. The separate BRAM boot test
still requires the generated RV32 firmware ELF.

The GHDL CI entry point previously skipped all input files and attempted to elaborate the absent `rv32i_core`. The updated `REQUIRE_TOOLS=1 sh scripts/rtl/check-ghdl-analysis.shs` analyzed and elaborated `tb_rv32_nvme_bram_soc` on the Windows GHDL 5.1.1 mcode release (package SHA-256 `6010047f5341d0e3d66b63166157004a75a49c1ed9a0b6c58725e1f913363b7c`). The RTL tree was `75184a17608ca96effd0bb2d8b736a19b8748ce4`. A missing-source fixture returned exit 1. The elaboration used zero-word memory fixtures. Running `sh scripts/fpga/ghdl_rv32_nvme_bram_soc.shs` still requires `build/ghdl/rv32_nvme_fw/nvme_fw_rv32_bram.elf` or an independently admitted `FW_ELF`.

At checkout `3d199a7f89575c46978acdd8cb378e0a79688ffa`, `NVME_RV32_SIMPLE_BIN="$producer" SIMPLE_NO_STUB_FALLBACK=1 sh scripts/check/check-nvme-rv32-minimal-live.shs` stopped at the default 90-second build limit with exit 124. The producer was Windows rc.75 Phase 3 (SHA-256 `7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a`). The file workers were still in SCV loading and no `build/test-artifacts/nvme_fw_rv32_minimal.o` was emitted.

The 600-second full-tree retry exposed an LLVM target mismatch. The versioned Clang picked from LLVM-MinGW refused `riscv32-unknown-none-elf`, while the official Windows LLVM 23.1.2 Clang emitted an `EM_RISCV` ELF32 object from the same saved worker IR. The full-tree retry with `SIMPLE_LLVM_BIN` pinned to official LLVM still timed out. An isolated Git checkout containing the 191 generated inputs (tree `51393f22713f2ee01fdd50ccf044673c8a75fc29`) also hit its 240-second limit in native file workers. Git Bash `timeout` left a replacement worker running after the parent exited. The remaining isolated tree was terminated and no linked firmware artifact was available for GHDL.

Run `sh scripts/check/check-nvme-rv32-minimal-live.shs` with an admitted full
CLI and SHA-256 in `NVME_RV32_SIMPLE_BIN` and `NVME_RV32_SIMPLE_SHA256`. Use
the canonical same-workspace BuildRunner, writer and template under
`NVME_RV32_RUNNER`, `NVME_RV32_WRITER` and `NVME_RV32_TEMPLATE` with their
`_SHA256` pins. Supply the matching
`SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_PATH` and its `_SHA256` pin,
`SIMPLE_MANAGED_RUNTIME_AUTHORITY_PATH`, and
`SIMPLE_MANAGED_RUNTIME_SNAPSHOT_PATH` and its `_SHA256` pin. Use regular
binaries for `NVME_RV32_AR` and `NVME_RV32_LD` with their `_SHA256` pins, an
RV32 assembler and `qemu-system-riscv32`. Select the approved worker memory
and build time with `NVME_RV32_MEMORY_BYTES` and `NVME_RV32_BUILD_TIMEOUT_SECS`.
The managed worker requests file workers with `--emit-archive` and uses
GNU-mode LLD to combine their archive into an RV32 relocatable ELF. Retained
RV32 objects passed this archive and relink check. Minimal firmware credit
requires the verified linked ELF and the QEMU serial verdict from the managed
invocation.

WSL `ubuntu-p2` provides QEMU RV32 8.2.2 and the RV32-capable LLVM 18.1.3 tools
under `/usr/lib/llvm-18/bin`. The generic Linux worker currently acquires its
parent directly under `/sys/fs/cgroup`. The WSL user cannot create that parent.
The user-manager delegation is insufficient for this command because the
generic worker accepts only the mount-root capacity receipt. Run on an admitted
host with the required mount-root admission until the generic worker and
transport accept a receipt bound to an explicit delegated parent. WSL now has
portable Linux Node 20.20.2 and Ubuntu ZIP and unzip tools in isolated evidence
directories. A local archive round trip verified the tools without system-wide
installation.

The native delegated parent and process owner passed on integration revision
`ca6e7a5a700b167f9466a6412be38188b44d36cb` with Clang 18.1.3 on WSL
Linux 6.18.58.1 and systemd 255. The original service stopped before admission
on an escaped entry for an unrelated 9p mount. The revised mapper keeps the
selected cgroup2 paths strict while treating unrelated filesystem super-options
as opaque. The `v2-service` fixture acquired and released one parent. In a
separate delegated service, `v2-process` launched `/usr/bin/true` via `clone3`,
observed exit zero, reaped the process, and released the parent. Both service
cgroups were removed. This qualifies the native owner component. The matching
Simple manager, worker, and firmware still require a managed run.

Build the fixture and use separate, fresh user service names matching
`simple-linux-parent-v2-*.service`. Retain the binary, source archive and service
logs. Use a writable private `TMPDIR` and a fresh private process evidence
directory.

```sh
TMPDIR="$private_tmp" clang-18 -D_GNU_SOURCE -std=c11 -O1 -Wall -Wextra \
  -I src/runtime test/fixtures/bootstrap_builder/linux_capacity_owner.c -lcrypto -o "$fixture"
systemd-run --user --unit="$service_unit" --collect --wait --pipe \
  -p Delegate=yes -p DelegateSubgroup=supervisor --setenv="TMPDIR=$private_tmp" \
  "$fixture" v2-service "$service_unit"
systemd-run --user --unit="$process_unit" --collect --wait --pipe \
  -p Delegate=yes -p DelegateSubgroup=supervisor --setenv="TMPDIR=$private_tmp" \
  "$fixture" v2-process "$process_unit" "$process_evidence"
```

The verified fixture executable SHA-256 was
`817e4c56cdfc35668d0b51ec495d96077f8e733a409e9a98aca8a2f1f2561994`.

Supply the source-matched boot image for each standalone GHDL gate.

```sh
FW_ELF="$admitted_smoke_elf" sh scripts/fpga/ghdl_rv32_nvme_fw.shs
FW_ELF="$admitted_nand_elf" sh scripts/fpga/ghdl_rv32_nvme_bram_soc.shs
```

The smoke ELF must expose `_rv32_direct_entry` at `0x80000000` and keep
`_stack_top` at or below `0x80010000`. The BRAM gate requires the NAND firmware
and its transcript. Retain the ELF digest, simulator version, exact
`sim.status` and raw log for each run. The simulator must exit zero and supply
consistent acceptance markers.

### Live QEMU and GDB read and detach on an RV32 fixture

The [QEMU probe fix](https://github.com/ormastes/simple/pull/19322)
checks the full GDB batch status, exact address and word, and ordered
detach marker before accepting a read. Its 15 offline controls include a
valid-looking result followed by GDB exit 37. Replay them on Linux with a
fresh directory.

```sh
sh scripts/check/tests/rv32-nvme-fw-in-loop-receipt-test.shs \
  --qemu-probes "$fresh_absolute_evidence_dir"
```

A separate live run at source `441691619e8d03fffd4b5fdcc644e70437c5d3c2`
used the landed shell helper and its unedited GDB command function on
Ubuntu WSL2 Linux x86-64. QEMU 8.2.2 loaded an ELF32 RV32IMA ILP32 assembly
fixture built by LLVM 18.1.3. GNU GDB multiarch 15.1 read
`0x13579bdf` at `0x80100050 <fixture_word>` and explicitly detached from
the target. The GDB batch, shell probe and QEMU teardown all returned
zero. There were zero listeners before and after the run in its private
network namespace. The isolated read and teardown took 0.72 s and peaked at
50,368 KiB RSS. Preparation used private writable scratch under `/dev/shm`.

The retained replay, fixture, tool fingerprints and transcripts are under
`C:/dev/wt/langref-probes/astra-qemu-gdb-live-44169161`. Start with its
`REPLAY.md`, which pins the source archive and available private GDB
launcher. The fixture ELF SHA-256 is
`bdb1e7f57571bb3e5c95656c70578dbb02a5f755b75f366ad0fa1cfdf5f65a07`.
The manifest SHA-256 is
`63099cc53f02f41aaa1fdab284b521ab0290737186cbddb60fc5600d33ea8bb4`.

This accepts the GDB transport and transcript for the assembly fixture.
For actual NVMe commands, run the landed firmware gate with a separately
source-admitted QEMU-host ELF and the matching pinned GNU GDB launcher.

```sh
FW_ELF="$admitted_qemu_host_elf" NM=/usr/lib/llvm-18/bin/llvm-nm \
  GDB="$admitted_gdb" sh scripts/qemu/qemu_rv32_nvme_fw_in_loop.shs
```

### Linux RV32 NVMe host AXI fault and reset simulation

At release source `313a25ede67b75781995b9f66cf900d0af60995a`, the stock RV32
NVMe host AXI/MMIO VHDL-2008 fault test passed on Ubuntu WSL2 Linux 6.18.58.1
x86_64 with GHDL 5.1.1 mcode and GNAT 13.3.0. The testbench passed read
`SLVERR` at 1585 ns, then read without `RLAST` at 3105 ns, then write `SLVERR`
at 5175 ns. It emitted `RV32_NVME_AXI_FAULTS_PASS cases=3` and
stopped at 5175 ns. The wrapper exited zero after 2.42 s with peak RSS of
188,976 KiB, covering compilation, elaboration and simulation.

Each case asserted that `CSTS.CFS` stayed set before reset and checked the DMA
transaction counts for the aborted operation. After reset, the testbench
checked full DMA activity, all four completion queue words, IRQ assertion,
IRQ deassertion on CQ-head acknowledgement without reassertion, and clean
controller ready status. This receipt covers the RTL endpoint with a
testbench-modeled firmware response. Full SimpleOS or NAND firmware, board
execution and physical latency require separate evidence.

Copy the retained `replay.sh` to a fresh writable evidence directory and run
it there. It extracts the exact release inputs, validates the GHDL binary and
library inventory, and invokes the stock wrapper in the extracted source.

```sh
NVME_AXI_FAULTS=1 sh scripts/fpga/ghdl_rv32_nvme_host_axi_mmio.shs
```

The local evidence directory `C:/dev/wt/langref-probes/rv32-host-axi-faults-313a25ed`
retains `receipt.sdn`, `replay.sh`, `inputs.txt`, `outputs.sha256`, `wrapper.log`,
`run.time`, and the `sim.log` and `sim.ghw` under
`source/build/ghdl/rv32_nvme_host_axi_mmio_axi_faults`. Independent review
verified the three archived source blobs, the GHDL binary and 95 library
files, and the output hashes.

| Artifact | SHA-256 |
| --- | --- |
| Source archive | `743a86ff8da6058b0b316b3c78c019e148833e102c176d42c2bc319fa76f817d` |
| GHDL binary | `64424554ed3736fb81ff5cebfb33971ca3689d9706450f93c7401048c45f2921` |
| GHDL library inventory | `09dc1b280b21252e65b4fa679d7c50905873db7f68c81587e4b1aae9b96871e0` |
| Simulation log | `e700c1a5cb010a9eb64f707ee2f1de281590a7f4d6075297cc6ba58b431058e6` |
| Waveform, 2,110,811 bytes | `3b791caaa4f97d6504dca4b201dd77b83d07979c9d0cba5d3bdf842ca2c18f24` |
| Output manifest | `673d59910a746486376017ae61670895f013c90ace40d542688bbf70d31be4e8` |
| Replay script | `64aec37b2b7de0e60d400c2f823295bec6f4c33e70b9ea2557fcb059154577a0` |
| Receipt | `b59634e4c19c1542f13bc862bd8c4d607b44528ec1e4842e2445ae2437456342` |

### Linux RV32 NVMe host AXI opcode transport simulation

At release source `b7532dfca73e9edc6208d749bccfdba41c97de0b`, the stock RV32
NVMe host AXI/MMIO VHDL-2008 testbench passed all 256 opcode values in order
on Ubuntu WSL2 Linux 6.18.58.1 x86_64 with GHDL 5.1.1 mcode and GNAT 13.3.0.
Each iteration asserted that the firmware mailbox received the exact SQE
command word `((0x5000 + opcode) << 16) | opcode`, preserving the CID and the
opcode. It checked 16 DMA reads, four DMA writes, all four completion queue
words including SQ head, SQ ID, CID and phase, and IRQ assertion and
acknowledgement. It checked that the queue-configuration selector was inactive
for each command.

Opcode 0 (`DW0=0x50000000`) passed at 1015 ns and opcode 255
(`DW0=0x50FF00FF`) at 194815 ns. The simulator emitted
`RV32_NVME_OPCODE_SWEEP_PASS cases=256` and stopped at 194815 ns. The wrapper
exited zero after 6.61 s wall time and used 190,324 KiB peak RSS for
compilation, elaboration and simulation. The testbench models firmware and
treats command values as opaque transport data. Real command semantics,
firmware, board execution and physical latency require separate evidence.
The J08 reduced-domain coverage projection has its own evidence.

Copy the retained `replay.sh` to a fresh writable evidence directory and run
it there. It extracts the exact release inputs, checks the GHDL binary and
library inventory, and invokes the stock wrapper in that source directory.

```sh
NVME_OPCODE_SWEEP=1 sh scripts/fpga/ghdl_rv32_nvme_host_axi_mmio.shs
```

The local evidence directory `C:/dev/wt/langref-probes/rv32-host-axi-opcodes-b7532dfc`
retains `receipt.sdn`, `replay.sh`, `inputs.txt`, `outputs.sha256`, `wrapper.log`,
`run.time`, and the `sim.log` and `sim.ghw` under
`source/build/ghdl/rv32_nvme_host_axi_mmio_opcode_sweep`. Independent review
verified the three source blobs, GHDL binary and 95 library files, output
hashes, and all 256 transport rows and their terminal marker.

| Artifact | SHA-256 |
| --- | --- |
| Source archive | `ba3003039218f266cb4c84de0cb993830a380bfc3fe1aa6f4fb27883db5ed10e` |
| GHDL binary | `64424554ed3736fb81ff5cebfb33971ca3689d9706450f93c7401048c45f2921` |
| GHDL library inventory | `09dc1b280b21252e65b4fa679d7c50905873db7f68c81587e4b1aae9b96871e0` |
| Simulation log | `2af3f69d8c0408d2cff0bf74933e9c9649981bf0d608bd9ef6b6d65428c3dbd4` |
| Waveform, 2,848,082 bytes | `3e17353955ebcb09dbe5e63e3b75bbf8a2655f56df810097f85f7b68c43f306c` |
| Output manifest | `4594d4ee46ef0d9895c62c51bfcea981832391e429bae0cba6d47bdeeea1258b` |
| Replay script | `b8e3d7a5c84b20ae7efb40d2130c03fb1648cbb60eedd941d10520e89f91580c` |
| Receipt | `324a3773d35449fd1bea6ce892370bc50d0b885f6c7849dfde54db4cd1d1c397` |

### Windows RV32 NVMe I/O queue and masked IRQ simulation

Stock GHDL 5.1.1 mcode (g91725e47f) on Windows x86-64 ran the same directed
bench and wrapper against the released endpoint and the fix. The released
endpoint came from `a467eb5f3dc111b195eba32dbba55d11845f65b1`. With the new
bench and wrapper, that endpoint failed at 3,195 ns with simulator and wrapper
exit 1 because acknowledging the unchanged admin CQ head cleared a pending
I/O completion IRQ. The fixed endpoint used measured source commit
`e84de64de642ab90406c180b2731471dd8cc3e2d`. Run from a fresh checkout with
GHDL on PATH.

```sh
NVME_IO_IRQ=1 sh scripts/fpga/ghdl_rv32_nvme_host_axi_mmio.shs
```

The uncreated I/O queue latched CFS without DMA, mailbox activity or IRQ.
After reset, the bench created the I/O CQ and SQ with two admin commands,
then verified the queue 1 mailbox and the exact I/O CQE. INTMS held the IRQ
low through completion, INTMC revealed it, the unchanged admin head preserved
it, and acknowledging the I/O CQ head cleared it without reassertion. The
fixed simulator and wrapper both exited zero at 3,575 ns with 48 accepted
AR/R and 12 accepted AW/W/B handshakes per respective channel, exact accepted
SQ/CQ addresses, and the expected completion SQID, SQHD, CID and phase.

The retained source, raw traces and results are under
`C:/dev/wt/langref-probes/astra-qid1-irq-a467eb5`.
Receipt SHA-256 is `2d107b08fbdd0987b9298249278424ae5e948b8bc5e7e06d2a9077bb74fb9a4d`
and manifest SHA-256 is `913f144c201ff84ec0a60389d8116b55faaae4b6c07259db9838fed3b543b4b9`.
Only the endpoint and host bench pins changed. The preceding release host bench
already differed from its historical pin. The host model supplied mailbox
completions. Service firmware, NAND media, PS interrupt delivery and board
execution require separate evidence.

### RV32 NVMe simultaneous completion interrupts

Both acknowledgement orders passed at candidate
`8119f1d6a8c792cd6310b42e71f842af55f1409f`, based on release
`5c6ab84bb060a8c62112b706e33e3ab91d85abdb`. The stock wrapper used GHDL 5.1.1
mcode with GNAT 13.3.0 on Ubuntu x86-64 under WSL2.

```sh
NVME_BOTH_CQ_IRQ=1 sh scripts/fpga/ghdl_rv32_nvme_host_axi_mmio.shs
```

Each order verified the two admin setup commands, the I/O mailbox and its
completion, and 48 accepted AR/R and 12 accepted AW/W/B handshakes per
respective channel. The first CQ acknowledgement preserved the external
IRQ. The final acknowledgement cleared it without reassertion. Both
simulators ended at 3,545 ns and exited zero. The wrapper took 3.94 s with
peak RSS of 190,200 KiB for analysis, elaboration, and both simulations.

The retained GHW files also establish the individual `admin_irq_pending_q`
and `io_irq_pending_q` values and their matching CQ head advances. The
waveform verifier uses `ghwdump` to resolve the exact DUT signal names, then
checks the bit transitions and external `irq_o` against the acknowledgement
marker in each simulation log.

| Time (ns) | I/O first, admin / I/O pending | Admin first, admin / I/O pending | External IRQ |
| ---: | --- | --- | ---: |
| 3,085 | `1 / 1` | `1 / 1` | 0, masked |
| 3,125 | `1 / 1` | `1 / 1` | 1 |
| 3,155 | `1 / 0` | `0 / 1` | 1 |
| 3,185 | `0 / 0` | `0 / 0` | 0 |

An isolated DUT mutation cleared both pending bits on the I/O CQ head write.
The I/O-first case rejected it with exit 1 at 3,165 ns and reported
`I/O acknowledgement cleared pending admin IRQ`. The production RTL remained
unchanged. These results cover the RTL endpoint with modeled firmware.
Service firmware, interrupt delivery on the board and physical timing remain
separate acceptance claims.

`C:/dev/wt/langref-probes/rv32-both-cq-8119` retains exact source, replay and
mutation scripts, both logs and waveforms, and `verify-pending-wave.py` for
offline waveform verification. The `pending-transitions.csv` SHA-256 is
`4c479d9a4c19d7a27958064271282e3af301affc1f075e609861eeb536204246`.
The receipt SHA-256 is
`ec7524bde8db0094b9384772730aa1e13c6c713e11601d1d5d06fe0ac2999fed`.

### Linux RV32 GHDL analysis and conflicting-marker control

At release `f828c1b5db36e990b141d4c958571e755148852c`, GHDL 5.1.1
with the mcode backend and GNAT 13.3.0 on Linux x86_64 under WSL2
analyzed and elaborated the stock `tb_rv32_nvme_bram_soc`. That check
stopped after elaboration.

A separate control used Clang and LLD 18.1.3 (Ubuntu) to build
`contradictory-markers.S` for RV32IMAC ILP32. The assembly fixture drove
the UART of the simulated core. The stock smoke testbench recorded
`RV32_NVME_FW_FAIL_MARKER` at 3345 ns and `RV32_NVME_FW_PASS` at 31765 ns.
GHDL saved exit 0 in `sim.status`. The released
`scripts/fpga/ghdl_rv32_nvme_fw.shs` rejected the conflicting markers with
exit 1 and emitted no wrapper PASS verdict. This evidence covers the Linux
simulator prerequisite and the smoke wrapper's refusal path. Production
firmware, NAND behavior, and a physical FPGA remain outside this run.

Place the retained archives, assembly fixture, and replay script in a fresh
Linux evidence directory. From that directory, use the extracted GHDL
distribution and Ubuntu LLVM 18 at `/usr/lib/llvm-18/bin`.

```sh
mkdir rtl-source negative-source
tar -xf rtl-source.tar -C rtl-source
tar -xf negative-source.tar -C negative-source
tar -xzf ghdl-mcode-5.1.1-ubuntu24.04-x86_64.tar.gz
PATH="$PWD/ghdl-mcode-5.1.1-ubuntu24.04-x86_64/bin:$PATH" \
  GHDL_WORK_DIR="$PWD/work" sh rtl-source/scripts/rtl/check-ghdl-analysis.shs
sh ./verify-contradictory.sh
```

The replay builds the fixture, invokes the stock wrapper, and verifies the
simulator and wrapper exit codes and the two marker lines. The retained
`receipt.sdn` and artifacts have the following SHA-256 digests.

| Artifact | SHA-256 |
| --- | --- |
| `receipt.sdn` | `eec3dc90d464b650851f6ebc7aa1788b58060e3abdd83b71fb765968f109750e` |
| `ghdl-mcode-5.1.1-ubuntu24.04-x86_64.tar.gz` | `1e388cd763d3f83015ac326d41b161ec290fa19628a81ebd92f2f8b688544cfe` |
| `bin/ghdl` | `64424554ed3736fb81ff5cebfb33971ca3689d9706450f93c7401048c45f2921` |
| `rtl-source.tar` | `173999bb2c0ea30da346887da60cca9d06cf22b3413d5a1eb5fff70a40fb89a9` |
| `rtl-elaboration.log` | `37718c50b5131b575533fc693ea055e3001b135c7264bca41de1a5a685bbc4f5` |
| `negative-source.tar` | `e27bb90d15d5b67dad4701dd7db2fb4dbdc076727ca99e1704e97a16bd5ee5a0` |
| `contradictory-markers.S` | `bb69194c798531d9eeec081647c49a37dee3314b6a6700e4fd6c921a6c425d91` |
| `contradictory-markers.elf` | `532f354a2c0f76b47df09a279a66b56c3dcd1df265fc9b77e1182762ca628116` |
| `verify-contradictory.sh` | `b0bdb1814937507a715d828eacec4f30950cdab4754a4724dfde7744c30616d7` |
| `sim.log` | `16c7d313c72091f28ab06c99c4131736863c5268f494e3d3d2d1e893d7438843` |
| `contradictory-gate.log` | `a5a30fc912eed1002b0810efb01540ecb8f68a8010b3556cd2ff491412f8d325` |
| `contradictory-control.log` | `781f354f4a8aaa74325561d291f1996c602041fa60f868ec71778aa67e1b34a0` |

### Linux RV32 integrated JTAG RTL simulation

At release source `eb480a5d77b472746e518b5df7bddd7bf840646d`, the stock
`tb_soc_jtag_debug` simulation passed on Linux x86_64 under WSL2
6.18.58.1 with GHDL 5.1.1, the mcode backend, and GNAT 13.3.0. The raw TAP
reported IDCODE `0x15350067` and DTMCS version 1 with 7 address bits. Through
DTM/DMI, the test halted the RV32 hart, read its full-width debug PC
`0x80000000`, and read reset registers `x10=0` and `x1=0`.

The deterministic ROM payload begins with `addi x10,x0,42` and `addi x1,x0,7`.
Two single steps advanced the PC by four bytes each and set the respective
registers to 42 and 7. Resume advanced the PC again, and a second halt request
halted the hart at `0x80000478`. The simulator emitted
`SOC JTAG DEBUG: ALL PASS` and finished at 332455 ns. The wrapper returned zero
after 5.43 s wall time with peak RSS of 464,804 KiB. This receipt covers the
integrated RTL simulation. Board, firmware, remote JIT upload/run and the
target-memory interpreter require separate evidence.

The retained `replay.sh` archives 11 stock inputs and verifies the simulator
and its library inventory before invoking the stock wrapper. Copy the replay
script to a fresh writable evidence directory to run it. Its simulator
invocation uses the extracted source and a new run directory. The initial
preflight stopped at a library inventory formatting mismatch, before starting
the simulator. The corrected replay ran the stock simulation once.

```sh
JTAG_DEBUG_RUN_DIR="$run" sh "$source/scripts/fpga/ghdl_validate_jtag_debug.shs"
```

The evidence directory `C:/dev/wt/langref-probes/rv32-jtag-rtl-eb480a5d` retains
`inputs.txt`, `source-blobs.txt`, `outputs.sha256`, `wrapper.log`, `run.time`,
and `jtag-run/tb_soc_jtag_debug.log`. Independent review verified 11 source
blobs and 95 GHDL library files. The output manifest covers the raw log,
both memory images, wrapper log and timing record. Its SHA-256 is
`73b0d4fcf7d56e5d7c6a543e09e3a9f0cb9bf097346b38dd5329579af860cf7b`.
The source archive SHA-256 is
`f810c855cf329498c3d20f866878e676c1836e6c3044b5399be0e2cffc22a841`.
The GHDL binary and library-manifest SHA-256 values are
`64424554ed3736fb81ff5cebfb33971ca3689d9706450f93c7401048c45f2921` and
`09dc1b280b21252e65b4fa679d7c50905873db7f68c81587e4b1aae9b96871e0`.
The raw simulator log SHA-256 is
`11b18d2a4711ab7109ec37664a5205abfbf8cc0e1af8756991990860d921d88b`.
The replay script and `receipt.sdn` SHA-256 values are
`e8e55440be89d90b937c41143c3bd928d69c6e62cba1bc6fddecc3db1fea3e46` and
`317ea978d9c00d8d229fef8f027afb3ee8c69a6ec731046af1177a8c098d83e0`.

### Linux RV32 BSCANE2 tunnel RTL simulation

The stock VHDL-08 test at release source
`6d38d5c2f1835695f4c2a88571928c8a16939172` drove a simulated BSCANE2
USER port through the production tunnel bridge and inner JTAG TAP.
Its 32-bit IDCODE comparison passed with `0x15350067`, and GHDL
finished at simulated 23,820 ns. The stock analyze, elaborate and
simulate command took 4.63 s and 464,708 KiB peak RSS.

The simulated primitive supplies the transport input. This run
checks the RTL tunnel's IDCODE round trip. OpenOCD/Vivado interop,
board JTAG, hart debug over this tunnel and firmware remain separate
qualification gates.

[BSCANE2 replay and recorded outputs](../../08_tracking/evidence/langref_bscane2_rtl_2026-12-21.md)

### Linux GDB hardware-step replay through OpenOCD and GHDL

Real GDB and OpenOCD drove the stock debug path to a simulated
RV32 execution core at candidate
`bed0e10466f8fe3d64e126720ac1da1b9facb82f`. The working runner
uses an explicit loopback address. The hardware step advanced
the PC from `0x80000004` to `0x80000008`, and the real
register path returned x10 = 42 and x1 = 7. The stock command
exited zero in 22.23 s with 464,048 KiB peak RSS.

The stricter evidence wrapper returned 1 because GDB reported
an initial attach PC of zero. GDB also returned 1 when its native
RSP single-step could not insert a breakpoint, and the clean
scripted detach marker was absent. The evidence covers the two
hardware-monitor steps and register path in this simulation.
General debugger-session behavior, physical boards and firmware
require separate qualification.

[GDB/OpenOCD command and both attempt receipts](../../08_tracking/evidence/langref_gdb_openocd_hart_2026-12-21.md)

### RV64 OpenSBI firmware handover in QEMU

At release source `564364b0f376f21a9ef49783076782b1ef36bc0c`, the stock RV64
C boot probe passed on Ubuntu WSL2 x86_64 with QEMU 8.2.2 `virt`, Clang and
LLD 18.1.3, GNU Make 4.3 and dtc 1.7.0. The guest used the production
`crt0.S`, `linker.ld` and common RISC-V linker layout. The probe was linked as
an ELF64 little-endian RISC-V executable with entry `0x80200000`. OpenSBI v1.4
at upstream `a2b255b88918715173942f2c5e1f97ac9e90c877` embedded the 8,208-byte
probe image at offset `0x200000` in `fw_payload.bin`. QEMU loaded the firmware
through `-bios` alone, and OpenSBI handed execution to the payload in S mode.

The retained serial log recorded eight markers in order. The OpenSBI v1.4
banner preceded `rv64 c-start`, `bss-zeroed`, `data-ok`, `rodata-ok`, `dtb-ok`,
`sbi-ok`, and `SIMPLEOS-RV64-REALFW-BOOT-OK`. The C probe observed zero BSS at
entry, verified initialized data and read-only data, checked the firmware FDT
handover, and completed a live SBI ecall. After the checks, the startup
assembly parked. The raw timeout command exited 124 under the configured
eight-second limit, and the stock wrapper exited zero. The full wrapper took
71.50 s and 115,540 KiB peak RSS, including the build and guest run. This
receipt covers firmware handover to the stock boot probe. A complete SimpleOS
boot, physical board execution and UEFI or Limine handover require separate
evidence.

Copy the retained `replay.sh` into a fresh writable evidence directory and
run it there. It archives the exact release inputs, binds the simulator and
toolchain, and invokes the stock wrapper with `RV64_GUEST_TIMEOUT=8`.

```sh
sh scripts/check/check-simpleos-riscv64-opensbi-guest-boot.shs
```

`C:/dev/wt/langref-probes/rv64-opensbi-guest-564364b0` retains `receipt.sdn`,
`replay.sh`, `inputs.txt`, `outputs.sha256`, `wrapper.log`, `run/serial.log`,
and `raw-qemu.status`. Independent review verified the five archived source
files, 12 input hashes, retained outputs and the embedded payload bytes.

| Artifact | SHA-256 |
| --- | --- |
| Source archive | `46903c1467ac793a67a2b2614561712422eac35db18ba1b30661db343beed1e0` |
| Input manifest | `dfb86388d317601dc27cbade88c6254ef3970ceae5ac3120035ea628c3d710dd` |
| Firmware payload | `82ed3b5403902ce94ee007b115086f1a1c9f12b46ab81a29b700a9b0d33ba380` |
| Guest ELF | `b01105e9f9a1d24f6fd89a0e0a2d4c7f1abe6a517c09f25ae7c058e76ba7fffb` |
| Guest image | `41b57fd4bf58e1985a09681bbcb5f408fe82fa80e6e6289889bbb43abf0b84f6` |
| Serial log | `674af3e80a560b91fd517ce395ec445d77696eb4f2c652e364f20be2a279c3bd` |
| Output manifest | `0b803b5973936fc74ed16b571340d1c688aca5db64d7ea7761de622a6a5db106` |
| Replay script | `79b0b7676168454c0fb6d0b74b3f585c35aed60c76a3e365d9bf72a9f1c04ef3` |
| Receipt | `df12153e865429958298617eff3fe622a625edaf33abbdb0987e35213e74728a` |

### ARM64 EL0 fsync QEMU evidence

The ARM64 C and assembly probe passed on source revision
`d498ff6f1130b02b6d120ad222e805bca38c7867` with Clang and LLD 18.1.3 and
QEMU 8.2.2. It exited zero, reported all three fsync service calls, and kept
the disk SHA-256 unchanged. The generated ELF digest was
`cd24d026c2c3dd3862e55243f7513ac8886133a939968fe998019bf3b92e634a`.
Use a fresh result directory and retain the serial log, disk hashes and ELF.
[Host-ratchet and QEMU evidence PR](https://github.com/ormastes/simple/pull/18995)

```sh
OUT_DIR="$arm_evidence" TMPDIR="$private_tmp" CLANG=/usr/bin/clang \
  QEMU_SYSTEM_AARCH64=/usr/bin/qemu-system-aarch64 \
  sh scripts/check/check-simpleos-arm64-el0-fsync.shs
```

### ARM64 EL0 RAM descriptor QEMU evidence

The standalone C and assembly fixture at release commit
`1ef7109b0e80b2cafacd72ecbf7f16cf506f6941` passed with Clang and LLD 18.1.3
and QEMU 8.2.2 on the AArch64 `virt` Cortex-A57 target. It checked read,
write, and truncate visibility across open descriptors, descriptor bounds,
unlink and recreation with the original descriptor pinned, and close.
The guest emitted `EL0_RAM_FD_OK` and the gate exited 0. This covers the
RAM descriptor lifetime contract under QEMU. Media durability, Simple-built
firmware, and physical board runs require separate evidence.

```sh
PATH=/usr/lib/llvm-18/bin:/usr/bin:/bin OUT_DIR="$arm_evidence" TMPDIR="$private_tmp" \
  CLANG=/usr/bin/clang QEMU_SYSTEM_AARCH64=/usr/bin/qemu-system-aarch64 \
  sh scripts/check/check-simpleos-arm64-ram-fd.shs
```

The ELF SHA-256 was
`91cd0b9445b162b0f5329e7ef620da733194ad262241d9a720ac4d91161018d8`.
The serial log SHA-256 was
`6f03b07ccfa8776b9ab0a114ef27356b0c8a7a590a472d462767790fed4be828`.
The `arm64-ram-fd-1ef7/receipt.sdn` SHA-256
`279e6699073fcea2e0628dc0e1ed0f0a27ffb3d589e2769314b6d82371a5e5f5`
binds the source archive, toolchain, ELF, serial log, and exit status.

### ARM64 EL0 mapping exhaustion QEMU evidence

The stock C and assembly fixture at release commit
`f1b0aa8e16fa23995841a4e31bf532fc81039c9a` passed on the AArch64 `virt`
Cortex-A57 target with Clang and LLD 18.1.3 and QEMU 8.2.2. It issued four
EL0 `mmap` calls. The two-page allocation returned `-ENOMEM` and preserved
allocation state under both pool and page-table exhaustion. The immediately
following one-page request succeeded in each case. The guest emitted
`ARM64_MMAP_POOL_EXHAUSTION_OK` and `ARM64_MMAP_TABLE_EXHAUSTION_OK`, and the
gate exited 0. This covers the standalone QEMU fixture.

```sh
PATH=/usr/lib/llvm-18/bin:/usr/bin:/bin OUT_DIR="$arm_evidence" TMPDIR="$private_tmp" \
  CLANG=/usr/bin/clang QEMU_SYSTEM_AARCH64=/usr/bin/qemu-system-aarch64 \
  sh scripts/check/check-simpleos-arm64-mmap-exhaustion.shs
```

The ELF SHA-256 was
`61c4fd5d965943b7830b53f704697657767a6a5ee3b50a21f38c4a9b7dbaf369`.
The serial log SHA-256 was
`4535b3328130657ab8f9d477053d3ef5422f12e600d9eba650b815892682337e`.
The `arm64-mmap-f1b0/receipt.sdn` SHA-256
`e70bedfc464a4db41478f7bc0afadf0f3a8455e2ba055446001e65024cef14f7`
binds the source archive, toolchain, ELF, serial log, and result.

### ARM64 FAT32 preopen flush and reboot evidence

The stock C and assembly fixture at release commit
`c68536a8526286945065e5e9cf9265f9ba68a66f` passed on AArch64 QEMU `virt`
with a VirtIO block device. It used Clang and LLD 18.1.3, QEMU 8.2.2,
dosfstools 4.2, and GNU mtools 4.0.43. The injected flush failure made the
first file sync return `-EIO`, and the sync retry returned zero. The
read-only reboot verified the write. Both guests exited cleanly with
`EL0_PREOPEN_FLUSH_RETRY_OK` and `READ_ONLY_REBOOT_OK`, and the complete
64 MiB disk matched the expected image. This is the standalone guest
loaded through QEMU `-kernel`. UEFI and physical storage qualification
remain pending.

```sh
PATH=/usr/lib/llvm-18/bin:/usr/sbin:/usr/bin:/bin OUT_DIR="$arm_evidence" TMPDIR="$private_tmp" \
  CLANG=/usr/bin/clang QEMU_SYSTEM_AARCH64=/usr/bin/qemu-system-aarch64 \
  sh scripts/check/check-simpleos-arm64-fat32-preopen.shs
```

The ELF SHA-256 was
`1524bb25fd8ae5c852d076cb07b3bcc1bedc86d029632772b43c00c323af2706`.
The disk SHA-256 was
`c1fe4b955a7666b0b3b22edf3d28246f7a0597e6d105547c3846135860e7a629`.
The `arm64-fat32-preopen-c685/receipt.sdn` SHA-256
`309c444ba49a1da2494be86123b28fb7d9779f06d831c5d40718770256fca6c9`
binds the source archive, toolchain, fault injection, binary, disk and both
serial logs.

### ARM64 VirtIO FAT32 write-admission refusal

At release commit `67516bae4e4c8aa66fe37677790e504cda200499`, the stock
ARM64 C and assembly fixture ran the production FAT32 preopen path
against six VirtIO block storage cases in QEMU. A dirty secondary FAT, a
secondary FAT hard-error flag, a directory alias and an oversized BPB
each returned `EINVAL`. The read-only device returned `EROFS`, and the
device without flush support returned `EOPNOTSUPP`. Each rejection
preserved the next available descriptor slot and every byte of the
64 MiB disk image.

The stock compile and six QEMU boots completed in 16.30 s with
912,764 KiB peak RSS. The ELF used the production ARM64 C owner and a
C/CRT fixture loaded with QEMU `-kernel`. Shipped Simple execution, NVMe
board firmware and physical storage require separate qualification.

[ARM64 FAT32 rejection commands and recorded outputs](../../08_tracking/evidence/langref_arm64_fat32_reject_2026-12-21.md)

### ARM64 VirtIO FAT32 raw-sector persistence and flush retry

At release source `8ca80b5c2c62107e0bd5d9266f948afbd7e273fa`, both stock raw-sector
checks passed on Ubuntu WSL2 x86_64 with Clang and LLD 18.1.3, QEMU 8.2.2,
dosfstools 4.2 and mtools 4.0.43. The freestanding C probe used the real
SimpleOS ARM64 boot C implementation and raw-sector API on QEMU `virt` with
a Cortex-A57 and VirtIO MMIO block. QEMU loaded the probe ELF directly.

The persistence wrapper ran four guests. A flushed sector update persisted
across reboot, a read-only image rejected the write and retained its original
bytes, and a flush I/O error surfaced to the probe. The one-flush retry
wrapper ran two guests. The first reported `FAT32_FIRST_FLUSH_EIO` before
`FAT32_FLUSH_RETRY_OK`, and the second reported `FAT32_RETRY_REBOOT_OK`.
Every guest emitted `FAT32_SYNC_OWNER_OK` and `FAT32_SMALL_QUEUE_REJECTED`.
Both wrappers and all six raw QEMU invocations exited zero. The stock host
`mcopy` and `cmp` checks verified the persisted update, unchanged read-only
data and data recovered after the retry.

| Stock wrapper | Wall time | Peak RSS |
| --- | ---: | ---: |
| Persistence | 13.48 s | 172,984 KiB |
| One-flush retry | 14.82 s | 172,380 KiB |

This receipt covers raw-sector behavior on fresh FAT32 images in emulation.
The EL0 file-API check above covers the preopened-file route. Full firmware
boot, board execution and physical storage timing require separate evidence.

Copy the retained `replay.sh` into a fresh writable evidence directory. It
extracts the pinned source, records raw guest exits and invokes both stock
checks in the extracted source.

```sh
sh scripts/check/check-simpleos-arm64-virtio-fat32-persistence.shs
sh scripts/check/check-simpleos-arm64-virtio-fat32-persistence.shs --flush-retry-only
```

`C:/dev/wt/langref-probes/arm64-virtio-fat32-persistence-8ca80b5c` retains
`receipt.sdn`, `replay.sh`, `inputs.txt`, `artifacts.sha256`, `persistence.log`,
`flush-retry.log`, `qemu-exit.tsv`, and per-guest logs and images. Independent
review verified 68 archived source files against the tracked inputs and
verified the tool and artifact hashes. It also read the retained FAT32
images to confirm the three host readback outcomes.

| Artifact | SHA-256 |
| --- | --- |
| Source archive | `134f0e0f5c6abc3d165e8983c5d2b15a12a2045031bb5f26fbbca3834e6e0dc7` |
| Input manifest | `02569c33f3e0dcfcf48b4aa0ba52be8e2367ded11f189af559f19c4419231b4b` |
| Output manifest | `846aa3debaaceed5ff5770340486dbf03accaa612bb500ea22e471d0af3c99fa` |
| Artifact manifest | `649025dca25bd76fec1dc6a1e521e66dd6faac27b0367e23798fbd58a99d1640` |
| Raw exit log | `9ba5e842ccb7cef83b8b397d87cd5ed60b0272ef47859733168117bf42692429` |
| Replay script | `859757f16292dddfd20571298430648d120cd205883cc01eb0e95184793bbe7d` |
| Receipt | `3ca607b144a21bcf9cd0d1259dfc426ee2737ad6377cb7e9e11bf3e42c502d6a` |

### Windows bootstrap bridge module evidence

At `04c6e267497d4f4f3032bb963ea9e6bbb0b69a19`, the Windows bootstrap worker
reported `E-BACKEND-LLVM-CONST-TYPE` in `native_mir_fork_exit_v1` at
`src/compiler/80.driver/driver_build/native_mir_fork_v1.spl:429:57`. The bridge
in `9978afe300a101f4e7608ec8cc23d88ced92a460` passes a typed local text value to
the snapshot finalizer. The same Windows RC.75 Phase 3 compiler issued both
attempts as a bootstrap-only producer. Its SHA-256 was
`7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a`.

The retained `p4-bootstrap-bridge-0c85/launch.cmd` records a file-to-object
Phase 4 build with LLVM for `x86_64-pc-windows-msvc` and
`SIMPLE_NO_STUB_FALLBACK=1`. The `native_mir_fork_v1` module recorded `PASS`
and `CACHE_STORED` and emitted a 124,861-byte x86-64 COFF object with SHA-256
`0d4c37d1893dfb0b0270bda52e102a04465d486b7b3f6f49edef0447a07d8446`.
The `astra-p4-void-9978-pass-evidence/evidence.sdn` SHA-256
`5aa564a7e80f42945bb42732549a32669e261b5546cfd3831535103cfce9005a`
binds the failed control, module source, terminal record, receipt and object.

This result qualifies object emission for that module. The full Phase 4 CLI
link and the generic interpreter and native execution checks remain pending.

### Windows compact callback measurement (v2)

On a quiet Windows host, open a fresh PowerShell session for each admitted Phase 4 full CLI. Check the CLI digest against its admission record before running the harness.

```powershell
$cli = (Resolve-Path -LiteralPath 'bin/release/x86_64-pc-windows-msvc/simple.exe').Path
$env:SIMPLE_BINARY = $cli
$env:SIMPLE_TEST_BINARY = $cli
$env:SIMPLE_NO_BOOTSTRAP_DELEGATE = '1'
powershell.exe -NoProfile -File scripts/check/measure-compact-callbacks.ps1 -SimpleBinary $cli -Samples 3
```

Keep the printed `results.sdn` path, adjacent stdout and stderr logs, and the harness exit status. A qualifying run requires exit code zero and 36 passing rows in `simple-compact-callback-measurement-v2`. The harness publishes the receipt only after warmups, samples, and input checks pass. For historical v2 receipts, check the original harness exit status because the measured rows omit warmups.

Pair rows by case and iteration. Each of six cases uses the same callback and accumulator bodies for both runs. The zero-call control starts at index 128 and must print `0`. The workload starts at index 0, calls the callback 128 times and must print `8256`. Both assert their sums. The script warms all 12 programs, rotates pairs, and reverses each pair's order on successive passes. The LF-normalized fixture tree is `9b3736a0048870a096f33669c34d19844bbc3198`.

Report raw wall times alongside any paired differences. The control estimates startup and compilation overhead. Different source constants and cache state can affect compilation, so the difference cannot establish isolated per-call cost. The peak is the Windows lifetime working-set high-water mark for the CLI process alone, read through its retained handle after exit. Missing or zero readings become `unavailable` and fail the run. This metric excludes descendants and does not measure allocations.

To compare two qualifying runs, retain each receipt SHA-256 at collection time and each CLI SHA-256 from its independent admission record. Use the host and toolchain label recorded for each run.

```powershell
powershell.exe -NoProfile -File scripts/check/compare-compact-callbacks.ps1 `
  -Before $before_results -BeforeReceiptSha256 $before_receipt_sha256 `
  -BeforeCliSha256 $before_cli_sha256 -BeforeHost $before_host_label `
  -After $after_results -AfterReceiptSha256 $after_receipt_sha256 `
  -AfterCliSha256 $after_cli_sha256 -AfterHost $after_host_label |
    Set-Content -LiteralPath compact-callback-comparison.sdn -Encoding ascii
```

The report preserves both runs' raw rows and reports medians for each call count and wall-time differences within each pair. A qualifying comparison uses the same fixture, backend, host label, measurement scope, and number of complete passing iterations in both runs. Keep the original run logs and the operator's record of host load with the report.

### Windows compact callback measurement with runtime counts (v3)

Add `-SameSourceRuntimeCount` to the measurement command on both admitted CLIs to run each pair from the same source file and with the same CLI arguments. The harness sets `SIMPLE_COMPACT_CALLBACK_CALLS` for the child process. The program accepts only `0` and `128` and checks its sum before printing the corresponding `0` or `8256` marker. Six source files make up fixture tree `33734e708cfc7ccab9b9cd7e8fcfa6920fe198bb`. Run both members of each pair through the same interpreter entry without script arguments, so the count control does not change how the interpreter selects its source or cache route.

Keep the same exit status, stdout, stderr, and receipt evidence. The harness publishes `results.sdn` after every warmup and sample passes and it rechecks the fixture bytes and CLI digest. The final receipt ends with `complete: true`. The same comparison command accepts two complete `simple-compact-callback-measurement-v3` receipts and produces `simple-compact-callback-comparison-v2`. Compare receipts within one measurement version. Each sample still starts a fresh CLI process. The paired wall-time difference includes the accumulator and runtime count selection alongside callback work, and cache state may vary between processes. Report both raw observations and the paired differences.

### Historical Windows compact callback baseline (v1)

The v1 script recorded the CLI digest, source tree, wall time, sampled peak process working set, and verdict. Each timed process checked and printed `8256` after 128 calls. The script warmed the inventory once and rotated the order for later samples. It had no zero-call controls and could miss peaks for children exiting before the first poll.

These samples used the Windows x64 rc.71 interpreter (CLI SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`, fixture tree `85bbce56cf653d320848f805e4a6e2598753cfd3`). All 18 measured cases passed. Wall time includes process startup and compiling the program. A Phase 4 build was active on the same host, so the timing spread does not establish relative lowering cost. The measured run did not change the compiler and provides neither an optimization comparison nor a current-release verdict.

| Callback | Wall time samples (ms) | Sampled peak working set (bytes) |
| --- | --- | --- |
| Typed placeholder | 618, 622, 545 | 40726528, 40513536, 35753984 |
| Typed explicit lambda | 629, 798, 627 | 40628224, 39178240, 34783232 |
| Typed named function | 582, 625, 573 | 24653824, 37711872, 31977472 |
| Untyped placeholder | 629, 685, 764 | 39022592, 39002112, 39706624 |
| Untyped explicit lambda | 743, 611, 703 | 40488960, 39145472, 33468416 |
| Untyped named function | 615, 725, 1210 | 37134336, 37695488, 35213312 |

### Markdown extraction measurement

Use the three-guide `--language-reference` interpreter lane from each clean candidate checkout. The lane enables `SIMPLE_SDOCTEST_PROFILE=1` and verifies the exact reviewed example IDs. Supply the candidate's admitted full CLI and resolver values shown below. On the same quiet Linux host, use an unused absolute `sample_root` outside the checkout for each measurement. Use separate before and after directories, and record the same host and toolchain label for both runs.

Set `admitted_tool_dir` to the verified runtime bundle's `bin` directory or the local admitted producer's tool directory. Take `test_runner_sha256` from that verified bundle or the matching frozen bootstrap command-owner receipt. The focused Markdown and SSpec lanes check this runner identity before invoking `simple test`.

```sh
(
  set -eu
  export LC_ALL=C SIMPLE_NO_BOOTSTRAP_DELEGATE=1
  export SIMPLE_TOOL_DIR="$admitted_tool_dir" WHOLE_TEST_RUNNER_SHA256="$test_runner_sha256"
  source_commit=$(git rev-parse --verify HEAD)
  test "$source_commit" = "$compiler_source_commit"
  case "$sample_root" in /*) ;; *) exit 2 ;; esac
  test -n "$host_label"
  test -x /usr/bin/time
  mkdir "$sample_root"
  /usr/bin/time --version >"$sample_root/time-version.txt"
  grep -q 'GNU Time' "$sample_root/time-version.txt"
  set -- \
    doc/07_guide/quick_reference/syntax_quick_reference.md \
    doc/07_guide/language/syntax.md doc/07_guide/language/type_system.md
  sha256sum /usr/bin/time "$@" \
    config/traceability/language-reference-examples.sdn >"$sample_root/input-sha256.txt"
  printf '%s\n' "$host_label" >"$sample_root/host.txt"
  uname -srm >>"$sample_root/host.txt"

  status=0
  /usr/bin/time -f 'wall_seconds: %e\npeak_rss_kib: %M' -o "$sample_root/lane-time.sdn" -- \
    sh scripts/check/run-whole-test-lanes.shs --language-reference --lane md --mode interpreter \
      --root "$PWD" --results-dir "$sample_root/receipts" --compiler "$candidate_cli" \
      --cli-digest "$cli_digest" --source-commit "$source_commit" \
      --compiler-source-commit "$compiler_source_commit" --producer-phase "$producer_phase" \
      --producer-digest "$producer_digest" --producer-source-commit "$producer_source_commit" \
      >"$sample_root/lane.log" 2>&1 || status=$?
  printf '%s\n' "$status" >"$sample_root/lane-exit.txt"
  test "$status" -eq 0
  awk '
    NR == 1 && /^wall_seconds: [0-9]+\.[0-9]+$/ && $2 > 0 { wall = 1 }
    NR == 2 && /^peak_rss_kib: [0-9]+$/ && $2 > 0 { peak = 1 }
    END { exit !(NR == 2 && wall && peak) }
  ' "$sample_root/lane-time.sdn"

  {
    printf '%s\n' 'extractions |path, input_bytes, fences_per_call, register_calls, execute_calls, register_ns, execute_ns|'
    for page do
      name=${page##*/}
      bytes=$(wc -c <"$page")
      awk -F ', ' -v page="$page" -v bytes="$bytes" '
        /^sdoctest_extract:/ {
          sub(/\r$/, "")
          register = ($1 == "sdoctest_extract: [\"register\"")
          execute = ($1 == "sdoctest_extract: [\"execute\"")
          if (NF != 5 || (!register && !execute) || $2 !~ /^[0-9]+$/ ||
              $2 + 0 != bytes + 0 || $3 !~ /^[1-9][0-9]*$/ ||
              $4 !~ /^[0-9]+$/ || $5 != "\"" page "\"]" ||
              (records && $3 != fences)) {
            rejected = 1
            next
          }
          fences = $3
          records++
          if (register) { registrations++; registration_ns += $4 }
          else { executions++; execution_ns += $4 }
        }
        END {
          if (rejected || !records) {
            print "missing or invalid extraction records for " page > "/dev/stderr"
            exit 1
          }
          printf "  \"%s\", %d, %d, %d, %d, %.0f, %.0f\n", page, bytes, fences,
                 registrations, executions, registration_ns, execution_ns
        }
      ' "$sample_root/receipts/md-${name%.md}.log"
    done
  } >"$sample_root/extractions.sdn.pending"
  mv "$sample_root/extractions.sdn.pending" "$sample_root/extractions.sdn"
)
```

Keep the three per-page logs and SDN receipts, `md-language-reference-summary.sdn`, and the admission record with the timing files. Compare successful lanes with matching page and inventory hashes and identical executed IDs. GNU Time reports elapsed wall seconds and maximum resident set in KiB for the measured command. This whole-lane measurement includes resolver validation and receipt work. It does not sum concurrent process memory or give per-page elapsed times.

Keep `extractions.sdn` with the raw logs. The post-run check requires at least one valid extraction record per page and counts every `register` and `execute` event, including repeated events with identical values. Either phase can supply the only extraction after a change. A successful test verdict can coexist with missing profile records and does not establish a measurement by itself. The report's logical input bytes are the file size, and the fence count includes blocks before ignore filtering. Extraction times use the runner's monotonic clock and exclude later test execution. A `list` event belongs to the separate listing route. Use the separate trace observer run for file-open or subprocess counts, and keep tracing outside the timed run. Measure the qualified baseline before changing extraction behavior.

### Loader alias fixture on Windows

`sh scripts/check/check-loader-unit-identity.shs --selftest` passed all seven controls under Git Bash once its fixture created a real directory symlink. The previous MSYS default produced a copy, causing the alias control to report zero matches. This verifies the trace analyzer and its fixtures. The qualified loader trace and hot-swap execution are still pending.

### Native LLVM XRay producer evidence

The stock XRay adapter gate at release commit
`4ed80f204282eb0abd8456daf97f22fdc2dec616` passed 69 checks with Ubuntu Clang,
LLD and compiler-rt 18.1.3. The `x86_64-unknown-linux-gnu` runtime passed
40 legacy and 26 resident checks. The saturated ring recorded 256 events,
reported exactly 144 lost events, and left the inexact count at zero.
Resident events matched canonical function and site IDs and per-context
order. The AArch64 path supplied object-level checks. This run qualifies
the native producer and transport. Complete, lost, and truncated streams
still need replay through the shipped Spy decoder on the qualified CLI.

```sh
PATH=/usr/lib/llvm-18/bin:/usr/bin:/bin TMPDIR="$xray_evidence" \
  CLANG=/usr/lib/llvm-18/bin/clang LLVM_OBJDUMP=/usr/lib/llvm-18/bin/llvm-objdump \
  LLVM_READELF=/usr/lib/llvm-18/bin/llvm-readelf LLVM_NM=/usr/lib/llvm-18/bin/llvm-nm \
  sh scripts/check/check-xray-llvm-adapter-e2e.shs --keep
```

The runtime executable SHA-256 was
`f89ec268805518da501aedacddb6bca32a8f5ed7b61398d56379c6489df5eb27`.
The `xray-adapter-4ed8/receipt.sdn` SHA-256
`e5c9398303c08693f6de92b8b8d3ea593c477ae3a23f17400cc40a64c62134e9`
binds the release sources, executable, compiler-rt archive, AArch64 object,
and raw logs.

The Spy profile command rejects unreadable trace input and directories with
exit 1. A readable zero-byte trace remains a complete empty profile. Run the
public command controls and the retained resident-ring capture from the exact
candidate using its admitted CLI. The ordinary-file read-denial control needs
a non-root Linux process and a filesystem that enforces mode-zero reads.

```sh
SIMPLE_BINARY="$candidate_cli" SIMPLE_TEST_BINARY="$candidate_cli" \
  "$candidate_cli" test test/03_system/app/spy/spy_profile_command_spec.spl \
  --mode=interpreter --no-db
"$candidate_cli" spy profile "$resident_trace"
```

The native `astra-spy-gap-2fdef324/resident-gap.trace` capture is 384 bytes
with sequence `16,18,19,20` and SHA-256
`297491aeb4bf6db00c3f3bc1bf3adad923d41f4732e294250b1e711faf41a265`.
Verify its digest before replay. Retain the CLI digest, source revision, exit
status and raw output. The resident sequence gap must produce an incomplete
profile. The focused SSpec also covers complete and truncated streams.

### Native C provider rejection and recovery

On exact fixture revision `4e802a74c06494563b16a30c21eb028d4a259db9`,
Clang 18.1.3 on WSL `ubuntu-p2` (`x86_64-pc-linux-gnu`) passed the normal
and ASan/UBSan runs of the native C loader fixture. Retirement waited for a
live pinned caller. The ABI-99 successor was rejected and closed once, and the
registry then reported no active provider, path or generation. An explicit
clear allowed the previous URI to reopen with a newer generation. The valid
successor advanced the generation again. This exercises explicit recovery of
the C provider registry. Atomic rollback of a Simple module still needs the
qualified CLI.

Run the fixture in a checkout containing the same runtime owners and fixture
sources. Choose a new evidence directory to retain toolchain, source and
binary hashes, harnesses, shared libraries and raw logs. The run tested an
evidence path containing a space and rejected paths containing line breaks
before creating output.

The full phase-2 GPU loader ABI fixture also passed on integration revision
`35898081b0ea58f67a5124bf7ba122197d422f25` with Ubuntu Clang 18.1.3 on WSL
`x86_64-pc-linux-gnu`. Run `CC=clang sh scripts/check/check-phase2-gpu-loader-abi.shs "$fresh_evidence_dir"`
with a writable `TMPDIR`. The fixture linked the C runtime owners and verified
CUDA and Vulkan provider forwarding and unavailable-provider behavior. The
`loader-check` SHA-256 was
`c0da16b59d6dda90ba1b3d26bd24e6d1c7cdfb5ce742a3bdfae65f31977f6939`.
The log SHA-256 was `e36bc056da5e1982805240b05d6ccfec0b0e5c475d1690b192f45d0794b80844`.
The providers were fixture libraries. Live GPU execution and Simple hot-swap
qualification remain pending.

```sh
CC=clang-18 TMPDIR=/dev/shm sh scripts/check/check-gpu-provider-unload-load-race.shs "$new_evidence_dir"
```

The verified source archive SHA-256 was
`bd70330744e6129d000f573a7fb1e47f4305cf032ee5c5b6dfae163097e298f0`.
The artifact manifest SHA-256 was
`9e0ac3832ee1a022c934d3d47afba6e50d6526a903ecd0d3f0fbdd486454c84d`.

### Linux C provider ABI lifetime and retained unload

On release `210dc37137aad42fc4350efa57ee74f8224718b2`, all 12
cases in the stock C provider lifetime gate passed on Linux x86-64.
The production registry refused unload while the Vulkan fixture had
a session with outstanding submission resources and while either CUDA
fixture mapping lease was held. It allowed unload after release and
reported a newer generation with stale leases refused. The gate also
checked exact-once completion, context scope restoration and
retention when the underlying context outcome was uncertain.

The stock compile and test command took 3.64 s wall time with
117,044 KiB peak RSS. The runtime owners loaded fixture DSOs. This
receipt covers C registry lifetime and ordered retirement. Atomic
Simple module hot-swap, successful generic snapshot descriptor
reclamation, and physical GPU execution require separate evidence.

[Provider ABI lifetime command and recorded outcomes](../../08_tracking/evidence/langref_gpu_provider_abi_lifetime_2026-12-21.md)

### Windows RV32 debug-module and hart glue simulation

The direct debug-module and hart-glue gate passed on Windows x86-64 with GHDL
5.1.1 mcode (g91725e47f). The measured source was
`7d336e2da36ab2dffe007ca62d7fa42b3a4ace12`, tree
`764ef4371995c557546828231b3f04c832a68fcf`, before this documentation
update. Run from that checkout with GHDL on PATH and a writable evidence root.

```sh
run_root=$(mktemp -d "$evidence_dir/hart.XXXXXX")
HART_E2E_RUN_DIR="$run_root/ghdl" sh src/lib/hardware/debug/run_hart_e2e.shs
```

GHDL returned zero and reached the terminal marker at 6,215 ns. The six
ordered checkpoints verified SBA write/readback in fixture memory, a real
instruction step, resume and re-halt, x10 and x1 readback, full x0–x31
abstract-command readback, and a second exact instruction step. One startup
metavalue warning remains in the log. A mocked replay of the passing transcript
with simulator exit 37 preserved that status and received no PASS credit.
Zero-exit logs with a missing checkpoint, duplicate terminal marker, or failure
diagnostic were refused.

The retained evidence under `C:/dev/wt/langref-probes/astra-hart-e2e-2fd4fd92`
includes the source archive, tool digest and mocked controls. The real log
SHA-256 is `157702040a8b4f511c15d49496071aa58c2950ea4b62e9864c1645ff00534e45`,
receipt SHA-256 is `76315866185035c24987c8f6de847521734d2a71e08e03f6563613ed4c0c4e29`,
and manifest SHA-256 is `2c60b7ea03095dbfbfae2c0c7929dbaa118a6e45973b56a6ac4aa8dc2e00d735`.
This is direct debug-module and RV32 hart RTL simulation with a deterministic
instruction fixture. The integrated raw TAP, debugger clients, board, and
firmware each have separate qualification scope.

### Linux RISC-V debug System Bus Access RTL simulation

The stock `tb_sba` fixture at
`941f11bc56697938409922001af1bf1b3ae734ab` drove the production
DMI bus and debug-module RTL against a System Bus Access memory
model. It verified 64-bit reads, isolated 32-bit writes, address
increments, read-on-data, and sticky errors with write-one-to-clear
recovery. A write attempted during a busy read was dropped, and
the fixture verified that the read and memory were unchanged.

All six SBA checkpoints passed. GHDL finished at simulated
2,675 ns with exit 0. Analysis, elaboration and simulation took
1.88 s wall time and 12,308 KiB peak RSS. Serial TAP framing,
debugger clients, physical boards and firmware require separate
qualification.

[Stage 5 SBA replay and raw outputs](../../08_tracking/evidence/langref_riscv_sba_rtl_2026-12-21.md)

### Windows tiny RV32 BRAM and ramdisk simulation

The tiny BRAM SoC gate ran on Windows x86-64 with GHDL 5.1.1 mcode
(g91725e47f) and LLVM 23.1.2. The measured source was
`1c91ac5899b6b751d6bdb44be992cbbe7638b854`, tree
`fbe151515fb4e9edfd5e160efe33352b999768ba`. Run from that checkout with
the tools on PATH and `evidence_dir` set to an existing absolute directory.

```sh
(
  set -eu
  run=$(mktemp -d "$evidence_dir/tiny-bram.XXXXXX")
  fixture=test/fixtures/hardware/rv32_tiny_bram
  clang --target=riscv32 -march=rv32ima -mabi=ilp32 \
    -c "$fixture/bram-control.S" -o "$run/control.o"
  ld.lld -m elf32lriscv --no-relax -T "$fixture/bram-control.ld" \
    -o "$run/control.elf" "$run/control.o"
  printf '\357\276\255\336' > "$run/good.img"
  printf '\356\276\255\336' > "$run/changed.img"
  run_tiny() {
    KERNEL_ELF="$run/control.elf" FAT32_IMG="$run/$1.img" WORK_DIR="$run/$1" \
      OBJCOPY=llvm-objcopy RAM_WORDS=4096 RDISK_WORDS=16 STOP_TIME=5ms \
      GARBAGE_FILL=0 sh scripts/fpga/ghdl_rv32_tiny_bram_soc.shs
  }
  run_tiny good
  test "$(cat "$run/good/sim.status")" -eq 0
  rc=0
  run_tiny changed || rc=$?
  test "$rc" -eq 1
  test "$(cat "$run/changed/sim.status")" -eq 0
  grep -F 'RV32_BRAMSOC_BOOT_DONE reached=TEST_FAILED' "$run/changed/sim.log"
  grep -F "RV32_BRAMSOC_OBS_STATUS pass='0' fail='1' count=12" "$run/changed/sim.log"
)
```

The RV32IMA ILP32 assembly fixture verified a BRAM word write/read and tested
one word in the mapped ramdisk. Both simulator processes returned zero and
stopped at 15,495 ns. The good image passed boot, observation magic and status,
and exact UART readback (12 bytes). With one ramdisk byte changed and the ELF
held constant, the SoC reported failed boot and the runner returned 1. A
separate parser control replayed the genuine successful transcript with exit
37, which the runner preserved and refused.

The retained directory `C:/dev/wt/langref-probes/astra-tiny-bram-7f279521/final`
includes input bytes, source archive, tool hashes and raw execution records.
The reproducible ELF SHA-256 is
`78daae51c1172f584e97d4515349280c1c89be3cc0f4e728b1bf496689678a3c`,
receipt SHA-256 is `4eba1079592b03081c432a7f8e2a53c2334b44fd1f7c3cb6ceef78a5ef194ae9`,
and manifest SHA-256 is `5ee04c0b5dcc308bab303f54171f84d2f77d19df2c11e014bbb584debaa56b8c`.
The tiny bitstream recipe opts into the smoke markers. The NAND recipe uses the
shared SoC defaults. Vivado, board, and Simple-produced firmware qualification
remain pending.


### Linux sealed loader snapshot evidence

The stock private snapshot self-check at release commit
`032955ae829bec1c2588e0299ae5a28fdde65f4a` passed with Clang 18.1.3 on
`x86_64-pc-linux-gnu` under WSL. The shared Linux helper copied 70,000 bytes
into a `memfd`. The fixture verified byte equality, a rewound offset, all
four required seals and write refusal. It also checked directory, missing
path and symlink refusal and descriptor cleanup. This run covers the private
snapshot helper. Actual loading, rollback, and reclamation require their
own execution results.

```sh
/usr/bin/clang -O1 -I src/runtime src/runtime/test/rt_dynload_snapshot_private_selfcheck.c \
  -o "$loader_evidence/snapshot-selfcheck"
"$loader_evidence/snapshot-selfcheck"
```

The executable SHA-256 was
`d67933f48e352cdbc76aa99aec39ee293ef589f31998a83e9b193c9ae7f6993f`.
The retained `loader-memfd-032955/receipt.sdn` SHA-256 is
`f6370dd0db08dadb5dc80fb4c93a24c96be9ea2bfc61afc85700f7807912d5be`.
The retained `source.tar` SHA-256 is
`12781cf03e78653cdcd78a223e7663fe32a8fd7a211ba9db0cc726804a5276c0`.
The archive identifies release commit `032955ae829bec1c2588e0299ae5a28fdde65f4a`,
and both the private snapshot header and the C self-check match that
commit's Git blobs. The receipt also binds the blob inventory, launcher,
toolchain log, executable and passing test output.

At `5dd1835221a1d2ec9109cf658e9b3724664aaed3`, a deterministic
size-mismatch fixture checked descriptor reuse on the refusal path. The
fixture failed on the old helper and passed with the corrected cleanup in
both normal and ASan/UBSan builds. The
`loader-memfd-fix-5dd1/receipt.sdn` SHA-256
`142653ef61e1761b03196729448008a4fbe382644b7e111700736d5532bb2d13`
binds the baseline, fixed helper, fixture, build and test logs.

The stock production C exact-admission gate passed 23 checks with zero
failures at `5f0fd92cccbc5a62919f82be4f364d8434cb4205` on WSL2
`x86_64-pc-linux-gnu` with Ubuntu Clang 18.1.3 and GNU ld 2.42.

```sh
CLANG=/usr/lib/llvm-18/bin/clang TMPDIR=/dev/shm \
  sh scripts/check/check-dynload-exact-selfcheck.shs \
  5f0fd92cccbc5a62919f82be4f364d8434cb4205 "$fresh_evidence_dir"
```

The gate compiled the production C loader from the archived source and
checked exact admission, continued execution of an admitted fixture after
pathname replacement, rejection of the replacement against the old digest,
and descriptor counts on refusal. The source archive SHA-256 was
`d033621decb2fb59deef1e584b103e23a441d1200a09d55df3e8f0c61cf5f362`.
The executable SHA-256 was
`5c9ce136b61286118de8447b0a86755252e2a7d06932e07cfbe2ad296d048287`,
and stdout SHA-256 was
`a19c1f14ade454707d7ec52b929a464bce3663491faa31bcf7671a50c7fd9d2e`.
The `loader-production-5f0fd92/evidence/evidence.sha256` manifest hash was
`ced901b316b303640c1ff8482a3bd5efb9bfde91a53df8a21d62928ed036aa68`.

### Linux checked admission while the original provider stays open

On Linux x86_64 at `d877759dc40895a77da1643a3c0dba05abdb7c8d`, a C caller
kept provider A open and replaced its path with provider B. Given A's digest,
`spl_dynlib_admit_exact_checked_v1` returned status 4 and cleared the output
handle. B's constructor marker remained absent. Given B's own digest, the
loader admitted B. The caller observed the exact marker bytes before looking
up B's query symbol. A returned 42 before replacement, after refusal and
after B's admission. Both closes succeeded.

The [receipt](../../08_tracking/evidence/langref_linux_checked_loader_preopen/receipt.sdn)
records one native execution and its [output](../../08_tracking/evidence/langref_linux_checked_loader_preopen/run.stdout).
The [C observer](../../08_tracking/evidence/langref_linux_checked_loader_preopen/observe.c)
uses the stock selfcheck's C string adapter. It does not exercise Simple value
conversion or provider policy. The marker records occurrence only.

Run the [replay](../../08_tracking/evidence/langref_linux_checked_loader_preopen/replay.shs)
from a Linux checkout containing the recorded commit, with Ubuntu Clang 18,
GNU ld and executable shared memory. The replay archives the pinned runtime
and fixtures and writes fresh manifests alongside its results.

```sh
evidence=doc/08_tracking/evidence/langref_linux_checked_loader_preopen
run_root=$(mktemp -d /dev/shm/checked-loader.XXXXXXXX)
sh "$evidence/replay.shs" "$PWD" "$run_root/run"
cmp "$evidence/run.stdout" "$run_root/run/run.stdout"
```

The standalone Simple pre-open constructor test still requires a source-bound
native `APP_BIN`. Live Simple rebinding, transactional rollback and
reclamation of successful snapshots still require their own execution
evidence.

### Linux generic C exact-loader snapshot lifecycle

At release source `288c36f27da0866e351ef42d711643362a5900bc`, the
production `runtime_dynload.c` exact admission API passed a C lifecycle
control on Ubuntu WSL2 Linux x86_64 with Clang 18.1.3 and GNU ld 2.42. Two
generic C exact admissions coexisted. A thread entered the known-good
fixture A and waited in its callback while the main thread admitted fixture
B and called it. B returned 17, then A resumed and returned 42. Both
`spl_dlclose` calls returned zero after the calls completed.

The process counted its own tagged exact snapshot descriptors at five
points. It observed 0 before admission, 1 after admitting A, 2 after
admitting B, 2 after closing B and 2 after closing A. The result matches the
production policy that retains successful exact snapshots for process
lifetime. The child exited zero with empty stderr. The timed run took 0.02 s
and reached 1,344 KiB peak RSS. This receipt covers
coexisting generic C mappings and the successful snapshot retention
boundary. Transactional Simple hot-swap, concurrent close, and successful
in-process snapshot reclamation require separate evidence.

The original fixture bytes are in commit
`d36cc5bcd21371ca5c75b7ec0e55f62793a543aa`. Use a checkout at that fixture
revision to replay the original five-point observation. Pass the tested
production source revision and a new output directory.

```sh
sh scripts/check/replay-dynload-exact-lifecycle.shs \
    288c36f27da0866e351ef42d711643362a5900bc "$fresh_evidence_dir"
```

The replay selects the production source by commit and records the revision
of its committed fixture inputs. The retained evidence in
`C:/dev/wt/langref-probes/dynload-lifecycle-288c36f2` includes the original
`replay.sh`, both fixture sources, the 16-input source archive, executable,
provider DSOs, raw logs, and manifests. Its `receipt.sdn` SHA-256 is
`da6ed0d84fa230a145683a12dbb5e6854dfa57b7e5670e443ec06029aee967ef`.
The source archive SHA-256 is
`15a27a70853f81a71a93a24c8e613e47113cce522a058a97e1a108e060f5f715`.
The output manifest SHA-256 is
`b231731072aff01783efd951aafa78035d0bd3963b276b956af808c6aec7dd56`.
The recorded executable SHA-256 is
`ed77753ead5d11277673fc69a853ae175a2094a26c70bb1a5a9a958988e6937d`.

The [failed-admission replay](https://github.com/ormastes/simple/pull/19319)
used production source `b37c3faef0b0953315df6420f0b37a7c98f025ee` and
fixture revision `d5a929b4ed45f4c7ef2a4f5896c0695420eb262f` on Ubuntu
WSL2 Linux x86-64 with Clang 18.1.3 and GNU ld 2.42. With A's call held
inside its callback, a digest-matched provider source file reached the
loader, returned status 5 and cleared the output handle. The failed
attempt left the tagged snapshot count at 1. B then returned 17 and A
resumed and returned 42. The six observed descriptor counts were
`0,1,1,2,2,2`. The native child exited zero with empty stderr, reaching
1,344 KiB peak RSS. The auxiliary launcher status file contains only a
newline. Its retained PASS text was emitted after the replay assertions.

From the revised fixture checkout, replay against the pinned production
source.

```sh
sh scripts/check/replay-dynload-exact-lifecycle.shs \
  b37c3faef0b0953315df6420f0b37a7c98f025ee "$fresh_evidence_dir"
```

The retained output manifest SHA-256 is
`37b1f7bf8a0587608b967c46a88da68d8187027d13f52e825cd294c28ab6fca5`.
This control covers failed-admission cleanup and recovery during a live
generic C call. Transactional Simple hot-swap, concurrent close and
successful in-process reclamation retain their separate execution gates.

### Windows engine2d SIMD and device admission

The Windows levelled vector provider was tested at candidate
`dddad08490ec6223667b68ffd568a05b983aebf5`, provider tree
`1c7bf95632071fce7d7c2d258c47ed529295cb73`, with LLVM-MinGW Clang 23.1.2
targeting `x86_64-w64-windows-gnu` on an Intel Xeon E5-2673 v4.

```sh
sh scripts/check/check-vector-provider-levels.shs "$out" run
sh scripts/bootstrap/build-vector-provider.shs "$deploy_out" x86_64-w64-windows-gnu
```

The uncapped DLL admitted level 3, matching the independent CPUID result.
`cpu-missing:avx512f` explains the level 4 refusal. At level 3, 1,223,212
provider parity cases passed across bitmap, HTTP and span checks, as did
2,154,075 text parity checks. The scalar cap passed its refusal and parity
controls.

The combined gate returned 1 because the isolated source archive omitted the
deployment builder. After adding that script from the same commit, the
builder returned 0 and produced the exact gated DLL SHA-256,
`01f3ca44c60a4974832806d234f01696b23bae86d8976e035eeb135806a81bf6`.
The focused C text-route gate then passed all 21 checks using the same five
provider DLLs and the restored builder.

```sh
sh scripts/check/check-text-provider-route.shs "$route_out" x86_64-w64-windows-gnu 3
```

The route gate covered baseline instruction boundaries, admitted and refused
provider cases, and the baked deployment path. The route executable SHA-256
was `8f869c6eca44dd6fa2bec38da3f381013ebb9635331aa3ce17988cf7d6d29f41`.
Production Simple call sites and AVX-512 execution remain open for this provider.

At `6a75b81738ea64691d81a2a6422c965e74d62a4f`, the standalone engine2d row-kernel test ran on an Intel Xeon E5-2673 v4 using LLVM-MinGW Clang 23.1.2 targeting `x86_64-w64-windows-gnu`. It reported `x86_64 AVX2 path active` and passed the independent scalar comparisons. The runtime source blob is `f1ba7e0d94269f1cc2825342c654a703782e0c06` and the executable SHA-256 is `b9eee69188340897e0a1822762d28c8f62f3fe7db0a7be1ceca87787f5b155aa`.

```sh
clang -O2 -DSIMPLE_SIMD_ENGINE2D_FREESTANDING -Isrc/runtime \
    -ffunction-sections -fdata-sections -Wl,--gc-sections \
    test/09_baselines/engine2d_simd/engine2d_simd_c_test.c -o row-test.exe
./row-test.exe
```

This run covered the private fill, copy, and blend kernels. At that revision,
the full Windows C SIMD gate stopped at unresolved runtime array and allocator
symbols while linking its first fixture. The earlier
`SCILIB_REQUIRE_CUDA=1 sh scripts/check/check-scilib-accelerator-gates.shs`
run also stopped because it could not find the required CUDA runtime.

The full C harness later passed on Windows x64 with LLVM-MinGW Clang 23.1.2
for `x86_64-w64-windows-gnu`. Both runs used runtime tree
`b637c7bb92aab4f073a81508cbfd8dfaffdacfad` and passed the row-scheduling check.
The AVX2 run at `8b30f7330e83cbfccfd0db215ff6cb080b3a6cf3` compared 3,163,392
blur, 17,219,451 row and 3,559,424 span pixels with zero differences. Its
`engine2d-cgate-windows-x64-8b30f7330e83.sdn` receipt has SHA-256
`36d400cd05177542d9ec5c5cf4b70190ef0699c7534710c949a0ad5f437bdd5a`.
The compiled SSE2 run at `8cb2eaa45e5b1162f4aec9e9c0b60c757d5a1acd`
compared 2,372,544 blur pixels and the same row and span counts with zero
differences. The AVX2 run included one additional blur dispatch pass. The SSE2
receipt `engine2d-cgate-windows-x64-8cb2eaa45e5b-compiled-baseline.sdn` has
SHA-256 `cd0238ea71cb965db04be13ffbec0f7e044b32cae1e7d43f6c4e20c91fb6ed15`.

```sh
CC=clang sh scripts/check/check-engine2d-simd-c-kernels.shs
ENGINE2D_SIMD_C_KERNELS_CFLAGS=-DSIMPLE_RUNTIME_DISABLE_AVX2 \
    CC=clang sh scripts/check/check-engine2d-simd-c-kernels.shs
```

The paired C span measurement used `8cb2eaa45e5b1162f4aec9e9c0b60c757d5a1acd`
and fixture blob `f78ce46595065ec5bd21f1c9e06cc63608be5264`. Two warmups and
six alternating pairs each compared 3,559,424 pixels with identical output.
Median process wall time was 200.0182 ms for AVX2 and 122.44365 ms for SSE2.
The median paired difference (AVX2 minus SSE2) was −1.1904 ms, with three pairs
favoring each build. Wall time includes launch, setup and parity checks. The
variation under concurrent host load does not support a speedup claim. Peak RSS
was unavailable. `engine2d-span-paired-8cb2eaa` contains `reproduce.ps1`, raw
samples and `receipt.sdn` with SHA-256
`d4be057e5922ac73858fd212badf7b74a9d861efab5d5f293a8674cea954666c`.
Qualified Markdown extraction and compact-syntax measurements remain separate.

On 2026-12-21 the physical Windows D3D11 probe admitted an NVIDIA GeForce
GT 705 (`0x10de:0x104c`, driver `23.21.13.9135`) at feature level 11_0.
At `60a75d34c94a727fe80941d418690da2bf099301`, the headless C replay using
`src/runtime/runtime_directx_core.c` and
`src/runtime/test/directx_core_replay_selfcheck.c` checked clear, rectangle and
image pixels in a 4×4 frame via staging `CopyResource` and `Map`, and rejected a
malformed stream. `gpu-api-prereq-20261221` contains `reproduce-d3d11-replay.ps1`
and `receipt.sdn` with SHA-256
`c37a43344b20b255f652c635fc77c56b6e64f5eb4e3410b2b0d8f6eb00b4ec8a`.

The expanded C fixture from [#18925](https://github.com/ormastes/simple/pull/18925)
passed on the same adapter at tested tree `a9915738d722eacf7f4e692544eb75dbaeb004f8`.
LLVM-MinGW Clang 23.1.2 for `x86_64-w64-windows-gnu` compiled the runtime and
fixture to separate objects before linking. Runtime blob
`9fecd0d151c25bc4ddddf31dc41fbab06fba6ddc` and fixture blob
`8dea8b489e376d5b2757985a3190631e5d64fc81` produced executable SHA-256
`a91675e0a7cfe25f76bb37ed3543e9ac846708f17e0d09539fdeba684bdf532a`.
The run exited 0 after checking all 43 packed ARGB pixels across 4×4, 7×3 and
3×2 frames and verifying that malformed input and a short output buffer left
sentinels intact. `directx-gt705-frame-matrix-60a75d3` contains
`reproduce-frame-matrix.ps1` and `receipt.sdn` with SHA-256
`32d74b012e1ec78509743018fddcfb2c8520294aefae323b5f30874795866c42`.
These runs qualify the stated hardware C D3D11 replay and readback. Full Simple
GPU paths and device throughput remain open.

The unmodified `sh scripts/build/build_spl_directx.shs --msvc` self-test passed
on release `45b8a6a4792d7aaf3cad079659b1ef96be98e6ab`. It used Clang-cl
23.1.2, MSVC tools 14.44.35207, and Windows SDK 10.0.26100.0 on the physical
GT 705 above. Three 3840×2160 clear and checksum cycles, fence handling,
shared-device 3D render and readback, and the native provider round trip
passed. The timestamp query returned `disjoint=1` and zero elapsed time.
The self-test executable SHA-256 is
`afd6986b1cd516b70042c5d1b0db88d8e6fbf3f5a9071a646059edf591375875`.
`directx-sibling-45b8/receipt.sdn` binds the source, toolchain, adapter, and
artifacts with SHA-256
`a9f55052e8f19afa20cfd3def18468a99b193ab5696336da0e7549702fb23be1`.

The Windows D3D12 native C sibling also passed on the physical GT 705. From
release commit `3b4e4a1b0f263305fbacb79ddc9302675ebfb0a4`, run
`sh scripts/build/build_spl_d3d12.shs --msvc` in an x64 Visual Studio developer
environment with LLVM clang-cl 23.1.2, VC 14.44.35207, and SDK 10.0.26100.0.
On Windows 11 with NVIDIA driver `23.21.13.9135`, the self-test exited 0 after
verifying buffer upload, copy, download and checksum, native fence operations,
submission retirement, and compute PSO readback with zero mismatches. The
timestamp query returned a frequency of 1 GHz and one interval of 858,112 ns.
This run covers the standalone C sibling on the reported adapter. The Simple
D3D12 CLI and performance qualification remain pending.

The executable SHA-256 was
`94b944b37ce16f00efbe67f2659201dba4ee5aebcb174a14c78559974d6521bc`.
The execution log SHA-256 was
`abd825928e8585d2d6d6a52faabbc738d9e2a8bf3aed9aa5ab310bb6ed8c4c44`.
The retained `directx-d3d12-3b4e/receipt.sdn` binds the source archive,
toolchain, native DLL, adapter, and result with SHA-256
`c5f962b91b559b8b636ba38c128cccc3886fa08e704ceb987182d7fe49355894`.

The Windows OpenCL C source lane at release commit
`f557eff7d8d13de85b9f7ed9c075b69b8a820a4b` matched all 256 pixels across fill,
copy, alpha, and scroll on the GT 705 with driver 391.35 and OpenCL C 1.1.
Run `sh scripts/check/check-opencl-generated-2d-readback.shs --windows-source /c/temp/opencl-source-run`
with a fresh absolute output directory and an x64 clang 23.1.2 Visual Studio
environment. The same executable reported one mismatched pixel and exited 4
after flipping bit 0 of fill output pixel 0. A missing C compiler exited 2
before writing execution evidence. Font, SPIR-V, and the Simple CLI remain
outside this run.

The `opencl-gt705-f557/receipt.sdn` SHA-256
`528be1478ef837745dbb8e86bbb602b33ae530364c09cdb1e9ab2977cfeca563`
binds exact release inputs, device, toolchain, executable, and pixel artifacts.
The executable SHA-256 was
`d2765c6d588ceeb6ce79ccab761c0f6461002f5485b546483795c243bb2f15ab`.

Windows `vulkaninfo --summary` still returned `ERROR_INITIALIZATION_FAILED`
from `vkEnumeratePhysicalDevices`. The WSL probe enumerated only the CPU
llvmpipe device. The Windows CUDA driver API (`9010`) enumerated the GT 705
with compute capability 2.1. WSL could not load `libcuda.so.1`.

The later Windows direct-driver self-check at
`4928c9f7664da7510ed04f403131f0a67e92351c` used the same GT 705 and ran
`src/runtime/test/cuda_driver_load_selfcheck.c` (blob
`ca743813cea42e9a9bfe8eec50847a3ffd388c59`). LLVM-MinGW Clang 23.1.2 for
`x86_64-w64-windows-gnu` had compiler SHA-256
`20ba1856942744291a6aaaf9f2c94f6d0cd7cac5aa9557fce96471dc7ef25d6f`.
The test opened `nvcuda.dll`, created a real CUDA context, launched its embedded
PTX kernel and matched all 300 returned words with CPU results. It exited 0
with empty stderr. `cuda-gt705-windows-4928c9f` contains `preflight-build.log`
and `preflight.stdout` (SHA-256
`dc1c49eedddcfaab96a8b7435b4bcc119551b1a66cc1c4193e34b18aafc7ba64`). The
executable SHA-256 was
`02f01717173cfb9b0c6a182e7a3e39b131ef7ea63127383df18c9d7ab3000eba`.

```sh
clang -std=c11 -O1 -Wall -Wextra -Werror -pthread -Isrc/runtime \
    -c src/runtime/test/cuda_driver_load_selfcheck.c -o driver-load-check.o
clang -pthread driver-load-check.o -o driver-load-check.exe
./driver-load-check.exe
```

At that revision the full authenticated Windows C provider fixture failed to
link against the runtime with the two C objects used by the Linux gate.
`cuda-gt705-windows-4928c9f/full-link-probe.log` records the undefined runtime
owners.

The follow-up at `f2f11eddf7a9630a959bcc95b369e94e60b986e6` linked the Windows
fixture against all 39 canonical C runtime units. The build used the core list
from `src/compiler/70.backend/backend/runtime_compiler.spl` with the minimal
console exclusions, font fallback, Windows platform list, and dynload enabled.
LLVM-MinGW Clang 23.1.2 UCRT compiled one object per source and linked the
fixture for `x86_64-w64-windows-gnu`. The compiler SHA-256 above also applies to
this run. The runtime owner source SHA-256 was
`f7fa786b04309c32318debd7f92a9d9aede447f9c214648989beaa98427a9d1a`.

The provider DLL SHA-256 was
`343a4aaf5c72373fc7456b21e613a2340e415e33004e05cd8a10d5e7ef5589f8`.
The fixture executable SHA-256 was
`467d3d8e47f220e4afeadaacbd36665914cf894319de03011979e4c8fe196885`.
With an all-zero digest the fixture exited 0 and printed
`cuda_provider_bad_digest=pass driver_unloaded=true`. With the exact DLL digest
it exited 1 at `rt_gpu_provider_loaded(1)` before opening the CUDA driver. The
shipped `simple_gpu_open_with_authentication_v1` in
`src/runtime/runtime_dynload.c` returns `NULL` on Windows when given an expected
digest. The generic provider ABI requires an immutable mapped snapshot, and the
Windows branch lacks that capability.

The local evidence bundle `cuda-provider-f2f11e-auth-run1` contains both exact
invocations and the input inventory, compile and link arguments, and raw
verdicts. Its `admission-boundary.sdn` SHA-256 is
`54a8f43ddeb4799a9e400943f34666c19c044bdd34c9f3347f62d39b22f75f13`.
Reproduce from a clean Windows checkout of the source revision above with the
pinned LLVM-MinGW toolchain, the retained evidence bundle, and a fresh absolute
output directory. Set `$evidence` to the bundle directory, `$toolchainBin` to the
toolchain's `bin` directory, and `$outputDir` to the new output directory.

```powershell
git apply "$evidence/windows-fixture.patch"
& "$evidence/rebuild-auth-probe.ps1" -out $outputDir -cc "$toolchainBin/clang.exe"
& "$evidence/repro-admission.ps1" -OutputDir $outputDir -ToolchainBin $toolchainBin
```

These results establish the Windows admission boundary. The authenticated GPU
launches, maximum-size case, and CUDA throughput remain unverified.

### Linux NVIDIA GB10 detached CUDA provider lifecycle

The review of fixture revision `3a48104480f24b1ea3a9a6f1168348a17b7d64bf`
records a physical NVIDIA GB10 pass with device identity
`772183992204279858` and provider generation `1`. The probe authenticated
an opt-in image with the bitmap ABI v1 table and detached CUDA exports through
the core-C loader, retained the mapping, created a detached context, and
required `SIMPLE_GPU_STATUS_BUSY`
when releasing the active mapping. Scope entry and exit, confirmed context
destruction, and final mapping release all succeeded.
[Reviewed hardware result](https://github.com/ormastes/simple/pull/19490#pullrequestreview-6452663981)
and [merged fixture](https://github.com/ormastes/simple/pull/19490).

The fixture checks a separately supplied SHA-256 for the CUDA-enabled static
runtime archive before linking. It checks the image's exported symbols and
rejects a shared Simple runtime dependency. The probe supplies the generated
image's digest to the loader. From the reviewed fixture revision on a Linux
CUDA hardware host, use the trusted archive, its independently supplied digest,
and a fresh absolute output path.

```sh
sh tools/check/cuda-detached/check.sh \
  "$CUDA_RUNTIME_ARCHIVE" "$CUDA_RUNTIME_SHA256" "$fresh_evidence_dir"
```

Retain the archive's build revision and digest, compiler and driver versions,
image and probe digests, and raw `lifecycle.log` with the fixture receipts.
The public review does not include those run-specific artifacts. The reported
result covers the detached C provider lifecycle. CUDA kernel submission,
codec readback, uncertain retirement recovery, and a qualified Simple caller
still require execution evidence.
[Pinned fixture and output contract](https://github.com/ormastes/simple/tree/3a48104480f24b1ea3a9a6f1168348a17b7d64bf/tools/check/cuda-detached).

### Windows hardware Direct3D 11 C submission lifecycle

At release source `24d2a1d9bbc115300ca326ddf849a59466e5aae7`, the stock C ABI
lifecycle harness passed on Windows 11 Pro 10.0.26100 x64 with the
hardware-only Direct3D 11 device path and `D3D11_QUERY_EVENT`. Windows CIM
reported one host display controller, an NVIDIA GeForce GT 705
(`10DE:104C`, driver `23.21.13.9135`). The harness obtained its test verdict
from the runtime ABI. The controller identity came from host inventory.

The harness submitted a valid 1×1 clear workload, rejected invalid input,
and accepted either submitted or ready on its first poll. It checked for
ready before reading back `0xff102030`, then checked completion
state 3 and retirement state 4. The wrapper reported three checks passed,
and both the wrapper and harness exited zero. The wrapper took 12.54 s,
including `vcvars64`, compilation, linking and execution. The receipt covers
one hardware C lifecycle run. GPU performance, the production Simple caller
and other graphics backends require separate evidence.

The `x86_64-pc-windows-msvc` build used official LLVM portable release asset
550474890, `clang+llvm-23.1.1-x86_64-pc-windows-msvc.tar.zst`. It used
`clang-cl` 23.1.1 at `6dfe1677ab8dffbc6ec13d53a1e0215d75147689`,
MSVC 14.44.35207 and Windows SDK 10.0.26100.0. The stock wrapper compiled
the runtime and harness with `/std:c11 /W4 /WX` and linked `d3d11.lib` and
`dxgi.lib`. To replay, extract the pinned source and toolchain into a fresh
evidence directory and use the retained `run-stock.cmd`. It sets up the x64
SDK and invokes the stock script from the extracted source.

```sh
sh scripts/check/check-windows-directx-d3d11-lifecycle.shs
```

`C:/dev/wt/langref-probes/d3d11-lifecycle-24d2a1d9` retains `receipt.sdn`,
`source-blobs.txt`, `bindings.sha256`, `wrapper.log`,
`stock-run/toolchain-receipt.txt`, `run-stock.cmd`, and `host.txt`.
Independent review verified the four exact tracked inputs and the pinned
toolchain and output artifacts.

| Artifact | SHA-256 |
| --- | --- |
| Source archive | `fbfaf4ee07406ea51eb15a0e1e6ab493e0f0471fc0f6daae0768d3b2056f6990` |
| Portable LLVM archive | `c8a12d754b5050c5668b56a5425c806792d46c70f7244b1216046164aa4b6462` |
| `clang-cl.exe` | `d43b7fa07b5b77b716e60600ad2792cfb2eeb370aecb6144bf6c698f2c6d7467` |
| Bindings inventory | `962cce764199e8c24140c9c70dd1378afe61404aa136894309522af574694e22` |
| Harness executable | `3d675d167e35156564bc665d79d71eb705c7bfa432eeed46c188288d8a8085e0` |
| Wrapper log | `004f799b3d2d4a8aadbe13bf9f4716d90bf353fdb6d4327887992d316aa8d5c3` |
| Toolchain receipt | `255d53797fb715bf0933cc0ff2307aa41bfc145e5cda6fb8b38e8f179f14d4e2` |
| Replay script | `04e36ef9e90cedfb682bf94c015405d9daec04c2d3a3a1f97a08c5af65218f50` |
| Receipt | `1198a96f08fa7a331a55ade0d4b527f74b08681fd7f16a240eda1f17d0cbe92a` |

The opt-in C latency mode ran at candidate `6b65ec6413aa38b730f24f1be98e96a5264c3dcf`
with source tree `d99b3d649e7cc4619f427ac98b1ad474dd410e9a` on the same
GT 705 and driver `23.21.13.9135`. It used the x64 MSVC and SDK environment
and pinned `clang-cl` 23.1.1 above. The retained `run-latency.cmd` initializes
`vcvars64.bat 10.0.26100.0` and starts Git Bash in the evidence working
directory. To replay in that Git Bash session, set `$candidate_checkout` to
the exact source checkout, `$clang_cl` to the absolute compiler executable,
and `$output_dir` to a fresh absolute output path. Use a working directory
outside the source checkout for the compiler's intermediate objects.

```sh
unset HOST_SHS_LOADED CL _CL_ LINK _LINK_
export MSYS2_ARG_CONV_EXCL='*' MSYS_NO_PATHCONV=1
checkout=$(cygpath -am "$candidate_checkout")
ROOT_DIR="$checkout" \
  DIRECTX_CLANG_CL="$(cygpath -am "$clang_cl")" \
  DIRECTX_D3D11_LIFECYCLE_EVIDENCE="$(cygpath -am "$output_dir")" \
  sh "$checkout/scripts/check/check-windows-directx-d3d11-lifecycle.shs" --latency
```

The wrapper runs the hardware-only C ABI harness with `--latency-csv`. At
each size it excluded three warmups and verified 30 measured clears with
varying colors. The host `QueryPerformanceCounter` interval covers the same
lifecycle at every size, including device creation, render and staging
allocation, clear, full staging copy, event polling, first-pixel readback,
completion and retirement.

| Size | Samples | p50 (ms) | p95 (ms) |
| --- | ---: | ---: | ---: |
| 64×64 | 30 | 86.30 | 96.31 |
| 1920×1080 | 30 | 90.69 | 95.06 |
| 3840×2160 | 30 | 102.98 | 110.47 |

The percentiles use nearest rank. `d3d11-latency-1ccd` retains the replay
script, driver and toolchain hashes, all raw samples, and the receipt. The
`stock-run/latency.csv` SHA-256 is
`6335272454f4a1434add560af75ec149690ffa79160ad7f971880d5ee75f945b`.
The `receipt.sdn` SHA-256 is
`29d986e4dd890fee8bf0b5138ef575aa0229dabb189df799fe2ba0d2c048caf`.
GPU timer throughput, full-image rendering parity and the production Simple
caller still require separate evidence.

### Windows hardware OpenCL MiB-scale readback

The stock Windows OpenCL source-kernel gate at release source
`2cd2b6e42cb40838c09c3ac776aad3c6f26915f8` used a physical NVIDIA
GeForce GT 705 with driver 391.35. Each of the fill, copy, alpha and
scroll kernels returned 262,144 32-bit words via a blocking device
readback. The four reads transferred 4 MiB in total. All 1,048,576
returned words matched an independent scalar reference.

The single stock command took 6.569 s, including C compilation and
linking, OpenCL device/context and program setup, uploads, dispatch,
readback, verification and output. The Windows path did not run the
font case. This run checks physical OpenCL C kernel readback. The
shipped Simple caller and comparative accelerator performance still
need their own evidence.

[OpenCL replay and recorded outputs](../../08_tracking/evidence/langref_windows_opencl_mib_2026-12-21.md)

### Linux x64 native UTF-8 and vector provider evidence

At release source `68d7a1f3a6cc2125dd34667206ae029ef4adb07f`, the stock C runtime
and vector provider checks ran on Ubuntu 24.04 under WSL2 Linux 6.18.58.1 on an
Intel Xeon E5-2673 v4. The `x86_64-linux-gnu` lane used Ubuntu Clang 18.1.3
(`1ubuntu1`) and the LLVM 18 linker and inspection tools. All 47 stock checks
passed with zero skips. The text-route gate within that set passed all 21 checks.
The uncapped provider selected level 3, matching the CPU decode. The level 4 request
also selected level 3 and reported `cpu-missing:avx512f`. Level 3 passed 1,223,212
vector parity cases and 2,154,075 text parity checks. The text-route gate checked
baseline instructions in the UTF-8, case and search objects and exercised the
runtime route with an admitted digest, a refused digest and missing artifacts.

The separate UTF-8 C executable used seven samples of 64 iterations on a 1 MiB
input. Both processes returned checksum 896 and reported zero allocations.

| Process | Selected level | Selected p50 | Selected p95 | Process peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Scalar only | 0 | 3.714 ms | 3.768 ms | 1,328 KiB |
| Digest-pinned provider | 3 | 2.684 ms | 2.730 ms | 1,984 KiB |

Within the level 3 process, its scalar reference measured 3.654 ms p50 and
3.694 ms p95. The stock provider gate as a whole took 48.70 s wall time and
117,144 KiB peak RSS, including compilation and its fixtures. These measurements
cover the Linux C runtime and provider DSO. Simple caller execution and AVX-512
execution remain open.

The replay archives the tested inputs from the exact release commit, selects
LLVM 18, sets `$out` to its provider output directory and runs the following
stock entrypoints in the extracted source. Copy the retained `replay.sh` to a
fresh writable evidence directory and run it there.

```sh
sh scripts/check/check-vector-provider-levels.shs "$out" run
sh scripts/check/check-runtime-simd-utf8-native.shs
provider_name=simple_vector_provider_levelled.so
provider="$out/x86_64-linux-gnu/$provider_name"
mkdir -p build/providers
cp "$provider" "build/providers/$provider_name"
pin=$(sha256sum "$provider" | cut -d ' ' -f 1)
SIMPLE_VECTOR_PROVIDER_PATH="build/providers/$provider_name" \
    SIMPLE_VECTOR_PROVIDER_SHA256="$pin" \
    build/test/runtime_simd_utf8_native_check/runtime_simd_utf8_native_test
```

The local evidence directory `C:/dev/wt/langref-probes/runtime-text-simd-68d7`
contains `replay.sh`, `inputs.txt`, `outputs.sha256`, `provider.log`,
`provider.time`, `scalar.log`, `utf8-provider.log` and
`provider/x86_64-linux-gnu/text_route.log`. Independent review verified all 160
extracted input blobs against the release source. The `receipt.sdn` SHA-256 is
`a728727f9af25d753d97a962a29513900d1d2402e05f308bad5da0bc67e90959`.
The input manifest pins Clang,
`llvm-objdump`, `llvm-readobj` and `ld.lld` by SHA-256. Its SHA-256 is
`b397bbeeb364fbc0e2428be865dc1fdb4aabd737ca56b766560b59a8dd965e5f`.
The source archive SHA-256
is `3680513f64799ab65365c6e2ef637b5383d4d976ec825c1dea4fee9734151494`, the provider
DSO SHA-256 is `f43a907bbf232bfde08268ab0aa22f73933425380373f9777c7b78d1fa93927f`,
and the UTF-8 executable SHA-256 is
`92941ef9ca29212803ae572446aaf771bd2d8e27a8c3d00d35c782859dc2f719`. The output
manifest SHA-256 is `2abf7d2247faf101de04677ba3d564735ef961bc3d1f506b21000e9693dd0719`
and the text-route log SHA-256 is
`291d8499a60b89f3b267930c2b7ab948bb7e10b932b593493fb62fa74f5d111a`.

### Linux x64 native Engine2D 8K CPU evidence

A stock native C run at release source
`262ef8ec453d48ea6e6f51860a087cb3672fa236` exercised 7 full-coverage
7680 × 4320 samples on an Intel Xeon E5-2673 v4 under WSL2. The harness
recorded 35 native SIMD hits. The final-buffer checksum across 33,177,600
pixels matched the separate scalar solid source-over reference.

The stock compile-and-run command took 7.14 s wall time and 519,704 KiB peak
RSS. The six-call sequence took 394.558 ms p95. The 80 fps budget was not
met. The checksum establishes parity for the final solid-blend buffer.
Intermediate fill, copy and image-blend buffers were overwritten. The
run provides CPU runtime evidence. The Simple caller, GPU execution and
full rendering performance require their own qualification.

[Engine2D 8K commands and recorded outputs](../../08_tracking/evidence/langref_linux_8k_simd_2026-12-21.md)

### Linux ARM64 NVIDIA GB10 Vulkan evidence

The Wave D1 run used an NVIDIA GB10 on Linux ARM64, Vulkan 1.4.312 and NVIDIA driver 580.173.02.
At source `f8399692f43b7a53a9e9dddefcd3b8fb5c85f9c8`, the C Vulkan provider probe selected the physical GB10,
passed synchronous and asynchronous compute, and checked strided and region readback. The recorded provider
SHA-256 is `d7b1f2aa7a2c585c5d56537122f146b7900bef51035e6fdf1bee7c2b01e8319e`. The exact C compiler version
and a downloadable copy of the scratch provider and raw traces remain unavailable.
[Wave D1 commands and recorded outputs](../../08_tracking/evidence/wave_d1_gpu_vulkan_gb10_2026-12-21.md)

The Wave D1 Simple specs used the Rust seed in interpreter mode. The parity suite compares CPU and software
output, and its Vulkan scenario constructs a backend. The drawing and batching totals lack branch-level
device receipts. Release qualification of rendered Vulkan parity still needs the admitted compiler and a
physical Linux Vulkan device. The existing gate takes an absolute compiled worker, an absolute Skia provider,
and a fresh output directory. [Vulkan 2D qualification gate](../../../scripts/check/check-vulkan-2d-qualification.shs)

### Managed typed queue execution

The [NVMe command requirements](../../02_requirements/feature/nvme_base_spec_commands.md#req-nvme-typed-queue-001)
bind the public `configure_queue` symbol and its acceptance criteria to the
exact `focused-api` cases and this evidence procedure.

Run the focused native queue cases from the exact candidate with the admitted full CLI, matching
Simple BuildRunner, canonical job manifest writer, local worker template and core C bootstrap runtime.
Use the verified `builder_program`, `manifest_program` and `template` from the
`SIMPLE-PHASE2-MANAGER-IMAGES-1` receipt produced by the existing managed bootstrap.
Keep the writer, runtime and template in that workspace so the template's absolute worker path
remains valid. The manager receipt and the separate Phase 3 or later producer receipt for
the tested CLI establish different inputs. Retain the original admitted runtime authority and tool
receipt with the focused result. The worker builds the core C runtime from its selected sources.
Both focused case sets retain direct checker diagnostics, then compile through the managed
file-to-object LLVM route with stub fallback disabled. The API lane also
compiles separate submission and completion modules that both declare _qid.
The successful client checks both payloads and enters its typed queue function.
Its cold receipt must identify both providers and the client in one snapshot.
The paired cross-type call must report QueueId versus CompletionId at the first
argument and produce neither an executable nor the function-entry marker.
[Managed bootstrap entry point](../../../scripts/bootstrap/run-managed-from-admitted.shs)

Use the following command on a host carrying those managed inputs. Run it once with
`--case focused-local` and once with `--case focused-api`, each with a fresh results directory. The adapter requires Node.js 20 or later and host ZIP tools (zip and unzip on Linux or the system tar.exe on Windows).

```sh
node scripts/check/check-typed-queue-incremental.cjs \
  --case focused-local --source-commit "$source_commit" --compiler "$candidate_cli" \
  --compiler-sha256 "$candidate_cli_sha256" --runner "$simple_build_runner" \
  --writer "$manifest_writer" --template "$host_template" --runtime "$core_c_runtime" \
  --memory-bytes "$manager_memory_bytes" --results-root "$results_root"
```

Whole Test Lanes currently resolves the CLI and its portable BuildRunner sibling. Its archive does
not carry the admitted manager workspace, manifest writer, worker template or core C runtime authority.
On Linux the admitted worker also needs its owned writable cgroup-v2 parent for enforced memory limits. The hosted typed queue lane
reports blocked with zero executions when those inputs are missing. The direct checker output
remains diagnostic evidence until the matching BuildRunner job and artifacts also verify.

#### Hosted offline queue controls

The protected [Typed Queue Offline Controls job](https://github.com/ormastes/simple/actions/runs/50943024179/job/157263567562)
passed on `3c3f953b45dad819c1844d347fabcb574b505c56` with Ubuntu 24.04
and Node.js 20.20.2. It checked synthetic fixture generation and diagnostics,
344 lane and receipt controls, 11 managed-adapter controls, and 47 intake
and handoff controls. The managed API test includes the missing and mismatched
firmware-provider receipts introduced in [#19371](https://github.com/ormastes/simple/pull/19371).

Following [PR #19532](https://github.com/ormastes/simple/pull/19532) (`4884017880627ff880c8044a5d0492bfea86c6cc`), the rerun [Typed Queue Offline Controls job](https://github.com/ormastes/simple/actions/runs/51016109374/job/157504219530) (`run 51016109374`, `db3a96212122f81ec96c3d548ad499688c3a93c2`, Ubuntu 24.04, `2026-12-22T09:04:24Z`) passed synthetic oracle and fixture generation, 345 lane and receipt controls (`run-whole-test-lanes.shs --selftest`), 11/11 managed-adapter controls (0 fail, 0 skipped, covering the `#19532` generic callback and firmware-receipt matrix), and 47/47 intake and handoff controls.

Dispatch those stock controls on the current protected release revision with:

```sh
gh workflow run whole-test-lanes.yml --repo ormastes/simple --ref release/1.0.0 \
  -f lanes=typed-queue-controls -f mode=interpreter
```

The workflow skips the Phase 4 resolver and the execution lanes in this mode.
The passing job verifies the harness and receipt checks. Actual interpreted
and native typed queue execution still require admitted tools.

## Order and completion

| Wave | Owners and exit evidence |
| --- | --- |
| A. Guide repair and guards | Docs and test tooling owners land the curated index, checked examples, structural merge fixture and non-vacuous lane receipts. Shell self-tests and static checks pass. |
| B. Candidate and language pilot | Release and compiler owners supply an admitted producer and P4 full CLI. Run focused books and the queue/short-grammar/ownership checks. Record reproduction, diagnostic or expected stdout, real backend, and unresolved issue links. |
| C. Typed trace and performance | SPipe, SCV, compiler and Caret owners run J01–J13 through public entry points. Promote required checks after positive and negative controls on PR and merge queue. Benchmark only measured hot paths with fixed fixtures. |
| D. Claim qualification | Firmware, platform and tool owners provide the evidence in Section 3. Publish only the routes and claims justified by their receipts, and leave open work linked to its owner. |

Local smoke used the released Linux x86-64 rc.77 package, whose manifest and `PHASE` stamp identify it as Phase 1. Its slim CLI has no packaged `test` command. Running the extracted quick-reference programs with that binary is preliminary evidence about their output. It does not qualify the SDoctest runner, the current compiler build, or a native backend. Phase 4 Markdown and SSpec acceptance remain pending an admitted full CLI.

Completed Wave A/D prerequisites landed on `release/1.0.0` include [#19520](https://github.com/ormastes/simple/pull/19520) (Required Gates `fetch-depth: 2` and `merge-base` fix), [#19521](https://github.com/ormastes/simple/pull/19521) (ARM64 `crt0.S` `entry-align.ld` linker alignment guard), [#19523](https://github.com/ormastes/simple/pull/19523) (Lean handwritten-proof source-bound custody check, `grants_acceptance_credit: false`), [#19524](https://github.com/ormastes/simple/pull/19524) (`spipe_docgen` publish-time `INDEX.md` and duplicate output collision preflight), [#19532](https://github.com/ormastes/simple/pull/19532) (generic typed-queue callbacks and firmware receipts; offline controls verified green in run `51016109374`), [#19533](https://github.com/ormastes/simple/pull/19533) (J09 unbound `Runtime`-origin direct call-site diagnostics), CI/RC fixes [#19576](https://github.com/ormastes/simple/pull/19576) (`linux-phase3-build` backfill archive, clang-only linker pins, swap, and stale peak-record pruning), [#19679](https://github.com/ormastes/simple/pull/19679) (multiarch OpenSSL header guard), [#19696](https://github.com/ormastes/simple/pull/19696) (macOS clang/SDK env parity), [#19707](https://github.com/ormastes/simple/pull/19707) (bounded 280m timeout and `quiescent=1` cache save), [#19713](https://github.com/ormastes/simple/pull/19713) (per-shard tools cache keys and shard-2 save), [#19727](https://github.com/ormastes/simple/pull/19727) (`--runtime-bundle core-c-bootstrap` on backend dynlibs), [#19749](https://github.com/ormastes/simple/pull/19749) (12 GiB `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB` on 16 GiB RC and MSVC builds), [#19902](https://github.com/ormastes/simple/pull/19902) (`phase-ladder-rung.yml` 12 GiB tree memory budget on non-macOS runners), [#19907](https://github.com/ormastes/simple/pull/19907) (`platform-wide-tools-rc.yml` publish API diagnostics and single retry), [#19923](https://github.com/ormastes/simple/pull/19923) (macOS in-process C driver probe, `popen` errno, and `ulimit -n 4096`), [#19935](https://github.com/ormastes/simple/pull/19935) + [#19950](https://github.com/ormastes/simple/pull/19950) (fast structural gate `scripts/check/check-guide-links-and-fences.shs` wired into `required-gates.yml` with `mawk`-safe regexes covering CRLF, nested Markdown, HTML comments, opaque blocks, broken-anchor/skip ratchets, time-boxed exceptions, renames, and staged/worktree isolation), [#20008](https://github.com/ormastes/simple/pull/20008) (`platform-wide-rc.yml` and `phase-ladder.yml` `gh release create` diagnostics and single retry parity with [#19907](https://github.com/ormastes/simple/pull/19907)), [#20023](https://github.com/ormastes/simple/pull/20023) (phase-aware RC selection via `scripts/release/select-highest-phase-rc.shs` and `phase:` emission in `scripts/release/platform-wide-rc-manifest.shs`, preventing downgrades from `rc.81` `PHASE=2` to `rc.82` `PHASE=1`; protected `scripts/bootstrap/resolve-bootstrap-compiler.shs` left pending owner approval), and [#20047](https://github.com/ormastes/simple/pull/20047) (offline inventory validator and diff-driven example selector `scripts/check/select-language-reference-examples.shs` wired into `required-gates.yml`, verifying 49/49 reviewed examples across the 3 guides with an 8-fixture `--selftest`).

Published `rc-1.0.0-rc.78`, `rc-1.0.0-rc.79`, `rc-1.0.0-rc.80`, and `rc-1.0.0-rc.82` (4 platforms from `50806734601`) remain `highest_phase: 1` per their attached `phase-ladder-release.sdn` manifests; `rc-1.0.0-rc.81` (`50945219814`) carries only a Stage 2 (`PHASE=2`) `linux-x86_64` artifact. Subsequent producer runs show: `platform-wide-rc.yml` run `50996921294` verified [#19576](https://github.com/ormastes/simple/pull/19576) live on both `linux-aarch64` and `linux-x86_64` Phase 3 builds and saved warm caches at the 300-minute deadline; `platform-wide-rc.yml` run `51201884986` verified [#19749](https://github.com/ormastes/simple/pull/19749) live on `Native Linux linux-x86_64 (release)` (`158374031626`: `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB: 12582912`, `10844788 kB` for workers, `defaulted=false`; runner lost communication at `12:48:17Z`) and delivered the 6th consecutive live [#19707](https://github.com/ormastes/simple/pull/19707) `quiescent=1` cache save on `Prepare host compiler (linux-aarch64)` (`158374031666`: `199,110,195` B saved at `12:33:43Z`), then progressed into `Phase 3` (`158585781823` `linux-x86_64`, `158585781686` `linux-aarch64`); `platform-wide-tools-rc.yml` run `51046343545` qualified 2 stable platforms (`tools-1.0.0-rc.80` manifest artifact `17590339956`) before Step 10 hit `HTTP 403: Resource not accessible by integration`, run `51242036515` verified [#19679](https://github.com/ormastes/simple/pull/19679) (`158333259244`), 5-for-5 [#19707](https://github.com/ormastes/simple/pull/19707)/[#19713](https://github.com/ormastes/simple/pull/19713) per-shard cache saves, and `windows-x86_64 [1/simple_build_runner]` (`158333259255`, `959/959` linked) before cancellation at `13:17:27Z` in favor of successor run `51340871054` (where `windows-x86_64 [3/spm]` `158625564374` is already `success`); and `phase-ladder.yml` run `51085769846` (`rung1`/`rung2`) saved multi-GB caches on `linux-aarch64`, `windows-x86_64`, and `darwin-arm64` at `exit=124` before progressing into `rung3` across 6 runnable platforms while `windows-x86_64-msvc` remains blocked by the `config/bootstrap/windows-msvc.sdn` policy deadlock (`min_phase: 3`, `allow_seed_fallback: false`, pinning `rc.75`/`rc.71` against the burned `rc.78+` floor with no MSVC assets). On `Required Gates`, hosted run `158601720973` verified `124/124` fast-gate rows green (`local-stage2-interp-scope-reuse` resolved; Step 30 stale-base check only after merge), and `check-guide-links-and-fences.shs` (`#19935` + `#19950`) passed on hosted Ubuntu 24.04 (`mawk`) across `158476387837`, `158486818394`, and `158500069466`. Phase 4 Markdown, SSpec, docgen, J09, and native typed-queue qualification remain pending an admitted Phase 3+/4 CLI.
