# Standalone repository ownership on release/1.0.0

## Where to make changes

Use the table before editing legacy product code, product docs, product tests, or product tracking. Open a separate checkout of the destination repository's `main`, create a work branch there, and submit the change to that repository. The last column gives the editable source location. Product docs, tests, and trackers live in the same destination repository.

| Frozen path in `ormastes/simple` | Destination for ongoing edits |
| --- | --- |
| `examples/06_io/restaurant_webapp/` | [`simple-restaurant`](https://github.com/ormastes/simple-restaurant) |
| `src/lib/nogc_async_mut/payment/` | [`simple-payment/src`](https://github.com/ormastes/simple-payment/tree/main/src) |
| `src/app/llm_caret/` | [`simple-caret-suite/src/app/llm_caret`](https://github.com/ormastes/simple-caret-suite/tree/main/src/app/llm_caret) |
| `src/app/scv/` | [`simple-caret-suite/src/app/scv`](https://github.com/ormastes/simple-caret-suite/tree/main/src/app/scv) |
| `src/app/orchestrator/` | [`simple-caret-suite/src/app/orchestrator`](https://github.com/ormastes/simple-caret-suite/tree/main/src/app/orchestrator) |
| `src/app/devhub/` | [`simple-caret-suite/src/app/devhub`](https://github.com/ormastes/simple-caret-suite/tree/main/src/app/devhub) |
| `src/app/dev_server/` | [`simple-caret-suite/src/app/dev_server`](https://github.com/ormastes/simple-caret-suite/tree/main/src/app/dev_server) |
| `src/app/nvim_plugin/` | [`simple.nvim`](https://github.com/ormastes/simple.nvim) |
| `examples/12_business/simple_erp/` | [`simple-erp/src`](https://github.com/ormastes/simple-erp/tree/main/src) |
| `src/app/browser/` | [`simple-browser/src/app/browser`](https://github.com/ormastes/simple-browser/tree/main/src/app/browser) |
| `src/app/ide/` | [`simple-ide/src/ide`](https://github.com/ormastes/simple-ide/tree/main/src/ide) |
| `src/app/office/` | [`simple-ide/src/office`](https://github.com/ormastes/simple-ide/tree/main/src/office) |
| `src/os/` | [`simple-os`](https://github.com/ormastes/simple-os) |
| `examples/09_embedded/simple_os/` | [`simple-os/examples/simple_os`](https://github.com/ormastes/simple-os/tree/main/examples/simple_os) |
| `src/app/office_cli/` | [`simple-ide/src/office_cli`](https://github.com/ormastes/simple-ide/tree/main/src/office_cli) |

[The freeze manifest](../../../../config/check/frozen_migrated_sources.sdn) is the authority for enforced prefixes and exception IDs. The parent owns compiler and SDK contracts, compiler-side SCV, and release integration, including any tests needed to qualify the SDK. A product fix starts upstream. A release maintenance exception needs an auditable `Allow-Frozen-Legacy-Update: <id>` commit trailer and a link to the upstream fix or forward-port. Keep existing parent records as historical cross-references when work transfers.

## Engineering, CAD and 3D view

No path of Simple is frozen for [`simple-engineering`](https://github.com/ormastes/simple-engineering). That product was written there and uses these parts of the SDK, which stay here:

| Part | Owner |
| --- | --- |
| Part and assembly text (Partdown), sketches, drawings, CAM, the `sim` scene format and packaging | `simple-engineering` |
| `std.gpu.scene_view`: scene files, drawing, picking and the linked view. Moved on 2026-12-30 from `src/app/model3d/` of this repository | Simple |
| `src/app/model3d/`: the command and window on top of it. Opens Partdown files through the program named in `SIMPLE_PARTDOWN` | Simple |
| `std.gpu.engine3d`, physics worlds and solvers | Simple |

## Local tracking and SPM

Run the Simple tracking commands from the product checkout. Use its `doc/08_tracking/bug/bug_db.sdn`, `doc/08_tracking/todo/todo_db.sdn`, and `doc/08_tracking/feature/feature_db.sdn`. A sharded bug tracker loads its base snapshot together with `bug/db/`. Preserve migrated IDs, evidence, and status. An empty schema marks an available local tracker. Migration requires a separate receipt mapping each old ID to its destination and carried-over evidence.

With an SDK containing the tracker scaffold, `simple spm create NAME --profile hello` or `--profile lib` initializes the three databases. For a pre-existing project, preview `simple spm adopt --dir PATH`, then add the missing files with `simple spm adopt --dir PATH --apply`. Existing tracker files and bug shards are preserved.

The destination PRs record the ownership rules and local database setup.

- [`simple-restaurant` #11](https://github.com/ormastes/simple-restaurant/pull/11)
- [`simple-payment` #11](https://github.com/ormastes/simple-payment/pull/11)
- [`simple.nvim` #8](https://github.com/ormastes/simple.nvim/pull/8)
- [`simple-erp` #10](https://github.com/ormastes/simple-erp/pull/10)
- [`simple-browser` #17](https://github.com/ormastes/simple-browser/pull/17)
- [`simple-caret-suite` #53](https://github.com/ormastes/simple-caret-suite/pull/53)
- [`simple-ide` #13](https://github.com/ormastes/simple-ide/pull/13)
- [`simple-os` #44](https://github.com/ormastes/simple-os/pull/44)

## Release cutover status

The eight destinations own ongoing product edits. The 15 listed paths are Phase 1 compatibility copies. At the audited release base `a4e2b34b8d9a`, live product callers and bootstrap inputs still require them. The [Gitlink reconciliation](gitmodules_reconciliation_2026-12-11.md) lists the five live pins and records the removed legacy declarations. The browser Gitlink under `examples/11_advanced/browser` has a separate pin from the frozen browser product.

The standalone CI jobs need an attested Linux SDK to run qualification. The December 20 jobs stopped during SDK acquisition because they could find no attested Linux x86-64 package in the compiler's GitHub releases. [Browser job](https://github.com/ormastes/simple-browser/actions/runs/50610063417), [Caret Suite job](https://github.com/ormastes/simple-caret-suite/actions/runs/50598093440), [SimpleOS job](https://github.com/ormastes/simple-os/actions/runs/50598093604).

The nonpublishing bootstrap run on `101e9b2609ae` reached Phase 1 on Linux x86-64. Rungs 2–4 rejected the declared optional returns in `unicode_scalar_from_utf8` and `unicode_scalar_to_utf8` during Phase 2 type checking. The compiler fix merged in PR #18891. The pinned follow-up passed rung 1 and timed out in rung 2. The private handoff run also timed out in rungs 2 and 3. The retained Linux packages inspected on December 22 had `PHASE=1` and lacked the full CLI, build runner, and test runner. Check the actual `PHASE` and tool receipts before using a handoff for standalone qualification. [Compiler fix](https://github.com/ormastes/simple/pull/18891), [pinned probe](https://github.com/ormastes/simple/actions/runs/50688571057), [private handoff](https://github.com/ormastes/simple/actions/runs/50711154257).

The [round-robin precheck](../../../../config/ci/round_robin_targets.sdn) pins the eight fallback Git checkouts and records the fetched commit. This verifies the package and source and test file presence. Standalone runtime qualification still requires executed behavioral tests with the exact SDK.

On December 21, the published noarch archives below matched their SHA-256 sidecars, contained the listed entry files, and had manifests whose source commits matched the release tags.

| Product release | Entry file in the archive |
| --- | --- |
| [Payment v0.1.0](https://github.com/ormastes/simple-payment/releases/tag/v0.1.0) | `src/card/card_validator.spl` |
| [Restaurant v0.1.0](https://github.com/ormastes/simple-restaurant/releases/tag/v0.1.0) | `main.spl` |
| [Neovim v0.1.0-alpha.2](https://github.com/ormastes/simple.nvim/releases/tag/v0.1.0-alpha.2) | `plugin/simple.lua` |
| [ERP v0.1.0](https://github.com/ormastes/simple-erp/releases/tag/v0.1.0) | `src/catalog.spl` |

A separate app ran the Payment card consumer using the extracted release archive. Neovim's headless plugin tests also passed from its extracted archive. The Neovim release manifest records package version `0.1.0-alpha.1` under release version `0.1.0-alpha.2`; SPM version resolution and the live SDK handshake still need verification.

| Cohort | Required before Phase 2 |
| --- | --- |
| Restaurant and Payment | Qualify a standalone restaurant workflow, a pinned consumer using the existing Payment imports and profile, and the parent callers and Carbon inputs. |
| Neovim and ERP | Run headless Neovim/LSP smoke and ERP end-to-end scenarios. Replace parent product specs, imports, and release checks with qualified equivalents. |
| Browser, IDE and Office, Caret Suite | Reconcile active release fixes upstream. Replace parent CLI dispatch, imports, bootstrap inputs, and P5 jobs with pinned equivalents. Verify browser example pin independently. |
| SimpleOS | Qualify independent image build, QEMU guest workload, and target-kit consumer with the exact host SDK. Keep compiler target and ABI checks in Simple. |

### Phase 2 cutover sequence

1. Recover the pinned Linux build through the protected private handoff workflow. Keep the existing recovery run in the fresh Linux queue. A second dispatch can replace the pending run. Verify the restored cache receipt, exact producer commit, package checksum, actual `PHASE`, and full CLI, build runner, and test runner evidence before using an artifact. The recovery probe is pinned to an older source revision. Record separate qualification against the parent revision used for the cutover PR. [Recovery run](https://github.com/ormastes/simple/actions/runs/50927320440)
2. Start with Neovim. Route product-only checks through the [release source pin](../../../../config/ci/round_robin_targets.sdn). Run Test Lens discovery against the standalone plugin and the same SDK spec input. Preserve the SDK worktree default command, shell quoting, and query checks until the pinned plugin passes equivalent checks. Qualify a live LSP initialize with the actual SDK in an independent project.
3. After one normal RC cycle, qualify a clean Neovim deletion checkout with only the legacy README present. Verify the default build and release checks without falling back to legacy source. Update the directory fanout baseline and compiler app unit map, and replace any remaining local-source test or packaging references with their qualified counterparts. Check P5 parity and the Phase 2 gate receipts.
4. Record the pre-cutover parent commit, standalone source pin, SDK package digest, and evidence links. Land a scoped PR with the `simple.nvim` freeze row set to `phase2_redirect` and the matching `Allow-Frozen-Legacy-Update` trailer. Revert that cutover if a required SDK consumer regresses. Qualify the other cohorts independently using the gates above, including Payment's SPM consumer and Carbon inputs, pinned Browser and Office executables, Caret's installed policy lookup, and the SimpleOS image and target kit.

The [2026-12-16 tracking receipt](repo_split_db_migration_receipt_2026-12-16.sdn) records 89 bugs and 89 todos transferred across four repos, and the [2026-12-22 tracking receipt](repo_split_db_migration_receipt_2026-12-22.sdn) records 0 bugs, 2 todos (`1581`, `1582`), and 35 features transferred and superseded across [`simple-os` #64](https://github.com/ormastes/simple-os/pull/64) (2 todos, 32 features at `f7d35a09dee05f94eaa0536af7f1b25a5ed63bf1`), [`simple-ide` #23](https://github.com/ormastes/simple-ide/pull/23) (1 feature at `f5044dee5f30cdcfd4b3dfc8e484567a78261806`), and [`simple-spostgre` #2](https://github.com/ormastes/simple-spostgre/pull/2) (2 features at `9907310d564407f3ee947fcc70a0e6f6bd755496`). Candidate [`svllm` #2](https://github.com/ormastes/svllm/pull/2) (`FR-LLM-RUNTIME-0002`) was intentionally skipped and left open in `ormastes/simple` because `svllm` was still a skeleton repository without migrated implementation paths. On 2026-12-27, `ormastes/svllm` was renamed to [`ormastes/slang`](https://github.com/ormastes/slang) and unified with `slang` into one LLM server ([`slang` #3](https://github.com/ormastes/slang/pull/3), [`simply` #46](https://github.com/ormastes/simply/pull/46); plan: [svllm_to_slang_unification_carbon_plan_2026-12-27.md](svllm_to_slang_unification_carbon_plan_2026-12-27.md)). The [docs and tests receipt](repo_split_docs_tests_migration_receipt_2026-12-16.sdn) records the copy history. Before removing each compatibility copy, satisfy the [Phase 2 gates](two_phase_repository_split_plan_2026-12-16.md#3-phase-2--cut-over-callers-and-remove-the-legacy-source) and land a scoped cutover PR. Optional game and demo destinations remain candidates under the split plan and need independent handoff evidence.

### SimpleOS feature handoff audit

At Simple `ce77b07d0eff` and SimpleOS `98e7484ee7c3`, four open records had reviewed `simpleos.scheduler` ownership and a `target_os=simpleos` selector. Their root owner files are present in the standalone checkout. The standalone feature tracker had no feature rows at that revision.

| Feature ID | Standalone owner path | Evidence to carry forward |
| --- | --- | --- |
| `FR-SOS-017` | `kernel/scheduler/authority_runtime.spl` | `test/01_unit/os/kernel/scheduler/topology_spec.spl` covers hardware topology. |
| `FR-SOS-018` | `kernel/scheduler/context_switch.spl` | Carry the scheduler design. Qualification for idle-path balancing and full wakeup preemption remains open. |
| `FR-SOS-019` | `kernel/scheduler/context_switch.spl` | `test/01_unit/os/kernel/scheduler/scheduler_spec.spl` covers priority inheritance. Bandwidth throttling remains open. |
| `FR-SOS-020` | `kernel/scheduler/context_switch.spl` | Carry the scheduler design. Deadline budget and tracing qualification remain open. |

Keep the four records open in the destination tracker and preserve their IDs, reviewed ownership, selectors, and donor links. Keep `FR-SOS-023`, the native-build timeout, with its reviewed SDK owner `compiler.driver`.

`simple tracking migrate-repo` carries primary and v2 side-table rows (`feature_classification`, `feature_effort`, `feature_intake`, and `feature_scope_selectors`) without rewriting creation timestamps. On December 22, all four scheduler records above plus 28 additional SimpleOS features and 2 todos (`1581`, `1582`) landed in [`simple-os` #64](https://github.com/ormastes/simple-os/pull/64) (`f7d35a09dee05f94eaa0536af7f1b25a5ed63bf1`) and were marked `closed` / `superseded` in the donor tracker; see the [2026-12-22 tracking receipt](repo_split_db_migration_receipt_2026-12-22.sdn).
