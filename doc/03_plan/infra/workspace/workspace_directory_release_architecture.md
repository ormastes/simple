# Simple Workspace, Directory, and Release Architecture

## Final plan and design

**Date:** 2026-11-30  
**Repository:** [ormastes/simple](https://github.com/ormastes/simple)  
**Source snapshot reviewed:** `6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4`  
**Status:** Adopted into `release/1.0.0` (2026-12-02); implementation and verification evidence tracked in [Section 15](#15-implementation-and-verification-status).  
**Scope:** Repository organization, root and special-directory protection, clone/worktree setup, temporary and generated data, tool/library placement, release candidates, GitHub distribution, and README changes.

This document consolidates the requested work into one design. **SPipe retains its existing placement and lifecycle conventions as an explicit, bounded exception.** Other first-party tools follow the common rules below.

The findings distinguish inspected source from proposed behavior. Statements about historical incidents are attributed to repository records; they are not a reproduction of a particular local failure.

## Contents

1. [Decisions and completion criteria](#1-decisions-and-completion-criteria)
2. [Why the current protection can fail](#2-why-the-current-protection-can-fail)
3. [Target repository structure](#3-target-repository-structure)
4. [One policy and shared implementation](#4-one-policy-and-shared-implementation)
5. [Efficient root and directory protection](#5-efficient-root-and-directory-protection)
6. [Clone and worktree initialization](#6-clone-and-worktree-initialization)
7. [Temporary data, generation, publication, and cleanup](#7-temporary-data-generation-publication-and-cleanup)
8. [Common tool and library distribution](#8-common-tool-and-library-distribution)
9. [Compiler phases and GitHub releases](#9-compiler-phases-and-github-releases)
10. [Implementation and migration plan](#10-implementation-and-migration-plan)
11. [Verification and performance gates](#11-verification-and-performance-gates)
12. [README and documentation update](#12-readme-and-documentation-update)
13. [Recovery and operating rules](#13-recovery-and-operating-rules)
14. [Evidence and references](#14-evidence-and-references)
15. [Implementation and verification status](#15-implementation-and-verification-status)

## 1. Decisions and completion criteria

### 1.1 Final decisions

| Area | Decision | Reason |
| --- | --- | --- |
| Allowed repository entries | Keep `FILE.md` authoritative for declared immediate entries and child manifests. | Preserve the existing contract while fixing its parser and enforcement. |
| Policy semantics | Add typed lifecycle/protection metadata under `config/workspace/`; compile it with the manifests into one policy. | Avoid separate allowlists in shell, MCP, CI, and OS adapters. |
| Default protection | Use incremental layout validation and process-scoped write confinement for build/tool workers. | Keep Git and editor operations usable while preventing worker output from polluting protected source. |
| Filesystem freezing | Keep directory chmod/ACL freezing opt-in, transactional, and recoverable. | Directory permissions cannot transparently implement every allowed filename and atomic editor-save rule. |
| Performance | No required daemon, recursive watcher, whole-tree scan, or per-source-file policy subprocess on the normal build path. | Work and memory should scale with policy boundaries and changed paths. |
| Initialization | Trusted setup once per clone; idempotent reconciliation per worktree; confinement once per independent worker process tree. | Hooks, worktree state, and process authority have different lifetimes. |
| Mutable storage | Reuse `StorageRoots` and the existing two-root model. | Do not introduce competing temp/cache authorities. |
| Generated scratch | Generate under worktree-owned temporary storage, publish successful outputs, then remove only owned disposable state. | Support parallel work and preserve failed-run evidence when requested. |
| Source placement | Applications under `src/app/`, shared libraries under the existing `src/lib/` ownership structure, developer integration under `tools/` and `scripts/`. | Separate shipped products, reusable code, and repository automation. |
| Binary distribution | Versioned, manifest-described release packages; shared verified download cache; complete versioned installations. | Eliminate arbitrary downloaded executables in source folders. |
| Releases | Separate semantic RC versions from build attempts; qualify required platforms; promote exact admitted bytes. | Prevent misleading phase labels, unsupported platform claims, and rebuilt release artifacts. |
| Exception | Register SPipe's actual owned paths and behavior explicitly. | Preserve the requested exception without granting unrelated tools broad write access. |

### 1.2 Completion criteria

The refactor is complete only when:

1. Every declared protected directory has an unambiguous policy, and unknown entries fail the appropriate boundary check.
2. Every migrated producer obtains output paths from the shared resolver and leaves no unauthorized root output.
3. A new clone and a new linked worktree reach a truthful ready state through documented setup or lazy reconciliation.
4. Tools report whether their worker is validated, confined, immutable, or degraded.
5. Cleanup cannot remove source, active work, unowned files, or recovery quarantine by accident.
6. Every published binary identifies product, version, platform/ABI, profile, producer lineage, and applicable phase.
7. The release manifest, package contents, tag, README download table, and support evidence agree.
8. Native platform tests and performance measurements satisfy Section 11.

These are gates to implement and measure, not claims that the initial reviewed snapshot already satisfied them.

## 2. Why the current protection can fail

### 2.1 The first distinction: checking and preventing

The current root guard has audit, repair, and opt-in lock modes. An audit reports a violation after a path exists; it does not deny the write that created it. Lock/unlock operations normally preview until `--apply` is supplied. A pre-commit hook also depends on being installed and invoked. Therefore an available guard script, a passing previous audit, and an actively enforced write restriction are three different states. [R2]

The most likely categories to investigate in a real checkout are: invocation missing, policy incomplete, path-classification bypass, permission operation ineffective, and status reporting stronger protection than actually exists. The inspected source confirms defects in several categories; determining which caused one particular local event still requires that checkout's configuration and logs.

### 2.2 Confirmed guard defects and required corrections

| ID | Inspected behavior | Required correction | Acceptance example |
| --- | --- | --- | --- |
| G01 | Child checks inspect the immediate parent. A deep leaf can avoid validating an undeclared ancestor such as `src/rogue`. | Validate every manifest-governed ancestor edge, deduplicated per operation. | `src/rogue/deep/file.spl` fails without recursively scanning its descendants. |
| G02 | Non-strict child violations are waived if listed by `git ls-files`; newly staged additions are included in that list. | Remove implicit tracked-file permission. Use exact, reviewed legacy exceptions. | The same forbidden child fails before and after `git add`. |
| G03 | Markdown extraction consumes backtick/bold tokens across entire table rows, including descriptions. | Parse only the declared path column in recognized sections. | A filename mentioned in prose never becomes an allowed root entry. |
| G04 | Missing root policy has a fallback list; missing linked child manifests can be skipped. | Missing, malformed, duplicate, cyclic, or escaping policy declarations cause a policy error. | Removing a required manifest cannot produce a clean verdict. |
| G05 | Some mutable prefixes are skipped before root membership is checked; audit and lock exception lists differ. | Check the root entry first, then apply lifecycle permissions from the same compiled policy. | An undeclared `bootstrap/` fails; SPipe permission stays within its declared paths. |
| G06 | `fix --dry-run` creates quarantine state; lock can honor `--apply` despite `--dry-run`. | Dry-run makes no persistent mutation. Reject conflicting flags or make dry-run dominant. | No file, directory, receipt, chmod, or ACL change occurs. |
| G07 | Repair suppresses audit failure with `run_audit || true` and parses human-readable output. | Use typed results and structured paths. Infrastructure error prevents mutation planning. | A failed Git/policy read produces an error and zero moves. |
| G08 | Path streams are newline-based; staged selection misses relevant modifications/type changes; `-e` omits dangling symlinks. | Use NUL-safe Git records, lstat/handle semantics, both rename endpoints, and policy-change expansion. | Newlines, broken links, staged manifests, and type changes are handled correctly. |
| G09 | Repeated lock overwrites original restore modes; partial failure is not transactional. Windows shell uses `%USERNAME%` literally. | Preserve the first active restore receipt; use identities and rollback; resolve native Windows SIDs. | Lock twice and unlock restores the initial state; partial failure remains recoverable. |
| G10 | Every invocation loads the tracked tree and its prefixes, even for small staged checks. | Eliminate the tracked-waiver table; stream only relevant changes and policy boundaries. | A large unrelated subtree does not materially increase small-check memory or work. |

These are source-inspection findings from the pinned guard, not executed reproductions. [R2]

### 2.3 Hook wiring is a separate failure surface

The repository's hook-installation checker records incidents involving a `core.hooksPath` pointing to a deleted temporary directory and a non-executable hook target. It also documents an older launcher being preserved as a local hook, causing dispatcher recursion. The existing installer and checker already address parts of this problem and should be extended rather than replaced by another hook system. [R5] [R6]

A checker invoked only by a missing hook cannot diagnose itself. The workspace entry point and CI must independently validate invocation wiring. Cache keys must include relevant hook paths, content, executability, configuration, and policy generation; content hashes alone do not detect permission-only changes.

### 2.4 Fanout and storage issues

The fanout guard currently scans `HEAD` by default, while its working-copy description suggests a different scope. Its `--ref` path can combine a historical tree with current configuration/baselines. Repeated baseline scans and routine self-tests add unnecessary work. Define explicit index, worktree, and ref modes, and read policy and paths from the same snapshot. [R3]

The earlier root-guard plan records a historical 30-second-plus hang from broad enumeration and ignore checks. That is a reason to avoid restoring the same algorithm; it is not a present-day benchmark. [R4]

The storage helper already establishes the two roots, but directly interpolates tool/operation identifiers and reuses an inherited worktree-root override. Validate segments and reconcile root ownership when moving between worktrees. [R7]

### 2.5 Release inconsistencies that must be corrected

| Finding at the reviewed snapshot | Required action |
| --- | --- |
| `release/version.sdn` says `1.0.0-rc.1` but `channel: beta`. | Reject inconsistent version/channel projections before build or admission. |
| RC support requires Windows x64/MSVC; the candidate workflow qualifies Linux. | Add Windows qualification/import and preserve the required-platform gate. |
| The support parser currently assumes exactly one required target per channel. | Extend schema/parser/aggregation before declaring several required platforms. |
| The tag-triggered release workflow still builds and packages binaries. | Convert publication to promotion of admitted artifacts. |
| A separate `rc-drop` path collects available packages, increments an RC-style tag, and uses `--clobber`. | Separate diagnostic availability drops from qualified semantic RC releases. |
| Legacy package `PHASE` numbering conflicts with README bootstrap phases. | Introduce a phase schema and explicit legacy translation based on producer receipts. |
| Candidate steps use both centralized and legacy bootstrap paths; staging creates root `candidate/`. | Pass resolved storage paths between jobs and place assembly in owned staging. |
| Some generated release/installer metadata says MIT while `LICENSE` identifies Apache-2.0. | Generate license metadata and notices from authoritative shipped sources. |

The main tag release's `create-release` job **does depend on whole tests** at this snapshot. The distinct problems are rebuilding during publication, evidence consistency, and the separate availability-drop route. Do not describe all release paths as lacking tests. [R11] [R12] [R13] [R14] [R15]

## 3. Target repository structure

### 3.1 Organize by ownership and lifetime

Keep root entries that serve a stable repository interface. Move mutable outputs out of root incrementally. Avoid a cosmetic mass move of established source, vendored trees, or platform-required files.

The table defines responsibilities; the complete exact root allowlist remains in `FILE.md`.

| Location | Intended content | Write/lifecycle rule |
| --- | --- | --- |
| `README.md`, `FILE.md`, `VERSION`, licenses, repository instructions | Entry documentation and identity | Reviewed source changes |
| `src/app/<product>/` | First-party executable product source | Source; output elsewhere |
| `src/lib/<existing-owner>/` | Reusable libraries within the established memory/concurrency organization | Preserve library ownership and import contracts |
| `src/compiler/`, `src/compiler_rust/`, `src/runtime/` | Compiler, bootstrap seed, runtime | Source and intentional fixtures only |
| `include/`, `sdk/` | Public interface sources and SDK assembly definitions | Built SDK packages live in storage |
| `tools/<integration>/` | Developer harnesses, packaging adapters, external-tool integration | No unversioned fetched executables |
| `scripts/<domain>/` | Small launchers, setup, checks, CI and compatibility adapters | Delegate policy and path derivation |
| `config/<domain>/` | Typed configuration and policy | Single authoritative owner per policy |
| `test/` | Tests and tracked fixtures | Run outputs go to worktree storage |
| `examples/` | Illustrative examples | Production tools move only with consumer migration |
| `doc/`, `spec/` | Documentation, requirements, specifications | Generated reports follow explicit retention rules |
| `assets/` | Tracked runtime/source assets | Generated assets stage outside source |
| `vendor/` | Intentional vendored source, assets, and prebuilt payloads with provenance | Preserve upstream structure, required payloads, and license notices |
| `cmake/`, `plugins/`, `variants/` | Existing build/plugin/variant definitions | Owned subtrees; no blanket mutable exemption |
| `bin/` | Stable checked-in launchers after migration | Preserve bootstrap compatibility during transition |
| `release/` | Tracked version/support/release policy | Generated archives do not live here |
| `.simple/storage/` | Default worktree mutable storage | Owned, classified, and lease-aware |
| `.scv/quarantine/` | Recoverable quarantined material | Separate from ordinary temp cleanup |
| SPipe-owned paths | Existing SPipe arrangement | Explicit exception, bounded to its ownership |
| Integration directories | GitHub/editor/agent configuration required by integrations | Keep required root placement; declare each entry |

The current manifest includes legacy output roots and describes tracked content under some of them. Classification must precede removal. [R1] [R16]

### 3.2 Migration map for root clutter

Use `W` for the resolved worktree storage root and `U` for the resolved shared user storage root.

| Existing path or pattern | Target | Migration condition |
| --- | --- | --- |
| `tmp/` and arbitrary root scratch files | `W/tmp/<operation>/<session>/` | Move only identified disposable or explicitly selected material |
| `build/`, `.build/` output | `W/build/<product>/<profile>/<target>/…` | Migrate producer and consumer together |
| Root `bootstrap/` or downloaded bootstrap output | Resolver-derived bootstrap build/download namespaces | Preserve producer receipts and fallback behavior |
| Root `candidate/`, packaging staging, `bootstrap-download/` | `W/tmp/release/<session>/` and admitted package/evidence namespaces | Remove hardcoded YAML path reconstruction |
| Root test logs and generated reports | `W/test-artifacts/<suite>/<run>/` | Persist qualification evidence separately |
| Generated archives under `release/` | Retained package namespace from Section 7.2, then GitHub Release assets | Keep `release/FILE.md`, `version.sdn`, `support.sdn` |
| `target/gc-boundary-check-tests` | An owned tracked fixture under `test/` | Update the consuming CLI/check implementation before retiring `target/` |
| Mutable parts of `var/` | `W` runtime/test namespace | First separate tracked sample fixtures from run state |
| Loose downloaded binaries under source or `tools/` | `U/downloads/<producer>/<digest>/` plus a versioned installation | Verify identity and migrate all launchers |
| Production Trace32 tooling under examples | Owned product source under `src/app/` with packaging integration under `tools/` | Preserve public tool tags and compatibility entrypoints |
| Legacy recovery quarantine | `.scv/quarantine/` or a deliberately migrated recovery store | Never classify recovery data as expiring scratch |
| SPipe paths | Existing paths | No relocation under this common-layout migration |

An existing tracked path never becomes disposable merely because its parent is named `tmp`, `target`, `build`, or `var`. Migration records must classify it as source, fixture, generated output, cache, recovery data, or unknown. Unknown data is retained or explicitly quarantined.

### 3.3 Folder fanout

Retain the existing fanout/depth policy as a ratchet while fixing its snapshot semantics. Group by domain and ownership, such as release, workspace, bootstrap, storage, or platform. Do not automatically create `topic_2` folders solely to satisfy a file count.

For each source move, change imports, manifests, build references, scripts, tests, documentation links, and package inputs in the same bounded change. Exceptions require a reason and owner. New changes must not expand the historical baseline simply to make a check green.

## 4. One policy and shared implementation

### 4.1 Authority model

Use three inputs with different responsibilities:

1. **`FILE.md` manifests:** exact immediate entry names and links to child manifests.
2. **`config/workspace/policy.sdn`, proposed:** lifecycle classes, protected scopes, operation profiles, and narrowly scoped exceptions.
3. **Existing release policy:** version, platform support, compatibility, and qualification requirements.

Compile workspace inputs into one immutable `WorkspacePolicy`. The SDN file references manifest-owned scopes; it must not repeat an independent list of allowed root filenames. If a future change makes SDN the name authority, migrate it and generate Markdown in one deliberate transition.

The parser accepts only the declared path column in recognized tables. Reject ambiguous names, conflicting duplicates, invalid segments, path escapes, broken links, and policy cycles. Track whether a governed directory permits arbitrary descendants or requires another child manifest; absence of a child manifest is never an accidental exemption.

Root declaration validation precedes all mutable-subtree exemptions. A permission for `.simple/storage` does not permit arbitrary additions under `.simple`, and a permission for SPipe does not permit writes under unrelated `plugins` or repository root.

### 4.2 Shared ownership

Reuse the existing storage contracts: `StorageRoots`, `StorageRootResolver`, `StoragePathPolicy`, `ChildStorageEnvironment`, `AtomicArtifactPublisher`, `SafeStorageCleanup`, and `StorageReceiptSink`. They already have a common contract module and an implementation plan. [R8] [R9] [R10]

| Component | Proposed ownership | Responsibility |
| --- | --- | --- |
| Storage contracts | Existing `src/lib/common/storage_roots/` | Two-root records and interfaces |
| Storage implementation | Existing `src/lib/nogc_sync_mut/storage_roots/` | Resolve roots, derive paths, markers, cleanup and publication |
| Workspace contracts | `src/lib/common/workspace_policy/` | Policy records, decisions, profiles, typed errors |
| Policy evaluator | `src/lib/nogc_sync_mut/workspace_policy/` | Parse/compile policy and evaluate changed paths |
| Host enforcement | Existing SOSIX/host process and filesystem owners | Platform capability discovery and confined worker creation |
| Command integration | Existing app/CLI owners | `simple workspace …` facade and startup reconciliation |
| Shell bootstrap entry | Existing guard/setup scripts | Thin compatibility adapter when a suitable Simple executable is unavailable |
| MCP integration | Existing MCP file-I/O protection owner | Apply the shared decisions to managed writes |
| CI | Existing check/candidate/release workflows | Invoke the same evaluator with an explicit snapshot and profile |

The two workspace-policy directories require their parent manifests to be updated. Do not create a second process runner, second platform codec, or second storage resolver. Host enforcement extends existing SOSIX ownership; platform support must be proven for the particular profile. [R21]

### 4.3 Proposed contract surface

```text
WorkspacePolicyLoader.load(snapshot) -> WorkspacePolicy | PolicyError
WorkspacePolicy.evaluate(operation, path, context) -> Decision
WorkspaceInitializer.ensure(context, policy) -> WorkspaceReceipt | SetupError
WorkerProtection.probe(profile) -> CapabilityReport
WorkerProtection.spawn(profile, policy, storage, command) -> WorkerLease
WorkspaceAudit.check(snapshot, changed_paths, scope) -> AuditResult
```

`Decision` distinguishes allow, deny, declared redirect, and managed atomic publication. Redirection is explicit in the caller contract; do not silently redirect an intended source edit into scratch.

`AuditResult` distinguishes clean, violations, and infrastructure/policy error. CLI exit codes are `0`, `1`, and `2` respectively. A skipped or unsupported check cannot report clean.

### 4.4 Snapshot and cache rules

| Operation | Paths being checked | Policy source |
| --- | --- | --- |
| Interactive filesystem audit | Current files, including relevant ignored/untracked entries | Current worktree manifests and policy |
| Pre-commit | Proposed index tree | Index versions of manifests, configuration, and baseline |
| CI admission | Exact commit or merge tree under admission | The same tree's policy and baseline |
| Worker launch | Actual workspace view and declared profile | Validated current policy generation |
| Release admission | Exact source and artifact identities | Frozen release/support policy digests |

Cache compiled policy by input digests, schema version, platform capability set, and relevant filesystem identity. Cache successful computation, not a timeless assertion that protection is active. Reconcile directory identity and hook wiring at their boundaries. A policy change invalidates affected scopes and expands checking to their immediate entries.

## 5. Efficient root and directory protection

### 5.1 Protection profiles

| Profile | Intended actor | Allowed changes |
| --- | --- | --- |
| `developer` | Human editor and trusted Git operations | Source edits and allowed entry changes; layout checks enforce declared structure |
| `build` | Compiler, generator, linker, test worker | Read source/toolchains; write only declared run/build/temp outputs |
| `managed-edit` | MCP or other managed source writer | Explicitly authorized source edits through shared path policy and atomic writer |
| `maintenance` | Reviewed layout migration | Declared source moves and policy updates with a migration receipt |
| `release` | Qualification and packaging | Read frozen inputs; write attempt staging/evidence; publish only admitted outputs |

A build worker receives no write authority to `.git` or Git's shared metadata. A specific test requiring Git mutations gets a separately declared disposable fixture, not write access to the real checkout.

### 5.2 Default architecture

```mermaid
flowchart TD
    A["Tool entry"] --> B["Resolve worktree and policy"]
    B --> C["Derive owned output paths"]
    C --> D["Create confined worker"]
    D --> E["Build or generate"]
    E --> F["Validate and publish"]
    F --> G["Release lease and clean scratch"]
    B --> H["Reject invalid policy"]
    D --> I["Report missing capability"]
```

The normal worker does not mutate source. Its writable output scopes are derived before launch. The kernel or isolation backend handles supported denied operations; userspace validation handles the repository naming contract. Managed source editing is a separate operation profile because ordinary editors and Git need atomic replacement, rename, and directory updates.

### 5.3 Efficient layout algorithm

Let:

- `K` be changed paths;
- `D` be the maximum relevant path depth;
- `P` be configured protected boundaries;
- `E` be their immediate-entry count;
- `N` be total repository files;
- `B` be policy input size.

Compile exact-name lookup tables or a compact trie in `O(B)` work. For staged/CI changes, stream NUL-delimited Git records, evaluate both endpoints of renames, and validate every governed ancestor edge. Relevant modifications include manifests, policy, type changes, and mode changes. Git provides `-z` output for raw/name-status forms. [W4]

Deduplicate ancestor checks and load any legacy baseline once into an exact-key map. Read staged manifests from the index; do not inspect their unstaged filesystem versions.

When ignored/untracked entries matter, enumerate only the immediate entries of configured boundaries. A forbidden child directory is rejected at that boundary without descending into it. Policy edits expand validation to affected entries. Explicit deep audits can enumerate more, but build startup does not walk all of `N`.

Target steady-state complexity is `O(K × D + E_affected)` after policy loading, with policy-sized resident memory. Broad audits may be `O(N)` and are scheduled at explicit audit/admission boundaries. There is no per-file subprocess loop and no repeated full-baseline scan per directory.

### 5.4 OS backend guarantees

| Platform/mechanism | Design use | Guarantee and limitation |
| --- | --- | --- |
| Linux Landlock | Preferred unprivileged worker write confinement where required rights are supported | Query ABI; include applicable write, truncate, create, remove, and rename/link restrictions; close inherited writable handles before confinement. |
| Linux read-only source mount/container | Stronger release or hostile-worker isolation | Protect the worker's source view; use a private frozen snapshot for stable release inputs and keep output mounts separate. |
| Windows native adapter | Restricted/separate worker identity or supported isolation with explicit directory rights | A deny ACE for the developer's normal identity affects other processes too; it is not worker-specific confinement. |
| macOS adapter | Supported app/worker isolation or an explicitly configured stronger runner | App Sandbox is an app entitlement model; do not claim it is automatically available to arbitrary existing CLI tools. |
| FreeBSD adapter | Capsicum-compatible worker or stronger configured isolation | Capability-mode integration needs deliberate descriptor/toolchain handling; arbitrary CLI compatibility requires tests. |
| SimpleOS adapter | Shared policy contract implemented by its filesystem/process capability owners | Treat as pending until native execution and denial tests exist. |
| chmod/ACL freeze | Optional workstation maintenance mode | Can disrupt Git and atomic saves; must preserve exact original state and offer recovery. |
| Watcher | Optional invalidation/diagnostic aid | Detects events; does not prevent writes or prove complete observation. |

Landlock's `REFER` right requires ABI 2 and `TRUNCATE` requires ABI 3. Query actual capability support, establish the required no-new-privileges state, enforce before exec, and rely on inherited restrictions for descendants rather than stacking a new ruleset at every compiler exec. A broad parent grant cannot be repaired by a narrower child allow rule in the same ruleset. [W5]

Sanitize inherited handles before launch, preserving only explicitly authorized output/stdio handles. Never pass a writable source handle. A hostile-worker profile must also prevent receipt of new privileged handles through IPC; the ordinary accidental-output profile does not claim that wider isolation.

Landlock does not provide complete metadata immutability: operations such as chmod and timestamp changes have limitations. Reserve the label `immutable` for a stronger backend that demonstrates the requested guarantee. [W6]

A read-only mount alone does not stop another process or a writable mount alias from changing its backing files. Report that guarantee as read-only to this worker. Strict release qualification additionally uses a private frozen source snapshot, or an equivalent source-stability mechanism, whose content identity is bound into the evidence.

Windows delete/rename behavior must be tested against parent and child rights, inheritance, reparse points, and handles; avoid shell substitutions for principal identity. [W8] macOS and FreeBSD adapters require their native platform contracts, not assumptions based on POSIX directory modes. [W9] [W10]

Inotify can lose events on queue overflow, and rename event pairing has races. Overflow or watcher failure invalidates affected cached state. Shallow before/after listings also cannot prove that a forbidden temporary file was never created and removed between checks. [W7]

### 5.5 Truthful status

Every launcher/doctor result reports:

| Status | Meaning |
| --- | --- |
| `validated` | Layout was checked against a named policy/snapshot at a recorded boundary |
| `confined` | Listed content/namespace operations are denied for this worker and descendants |
| `immutable` | The required source immutability and source-stability profile is enforced for the declared snapshot |
| `degraded` | Requested enforcement is unavailable; missing guarantees are listed |

Strict release/CI profiles refuse required unavailable capabilities. An interactive user may choose a documented weaker profile, but the tool must not silently label it confined.

This system primarily prevents accidental output pollution and confines declared worker operations. Hooks are bypassable by the repository owner, and a process-specific sandbox does not constrain unrelated processes. Repository admission and stronger execution isolation remain separate controls.

### 5.6 Why blanket root chmod is not the default

Removing directory write permission controls entry creation/removal/rename, not all modifications to existing writable files. An editor's atomic-save pattern replaces a directory entry; Git also creates, renames, and removes entries during normal operations. A filename allowlist cannot be expressed transparently by a single directory mode.

Keep the optional lock mode for deliberate use. Record original modes/ACLs and directory identities before the first mutation; lock twice is idempotent; unlock restores only a matching active receipt. A failed operation rolls back or records an explicitly recoverable partial transaction. Do not overwrite the original receipt with already-locked modes.

## 6. Clone and worktree initialization

### 6.1 Direct answer

**Yes: every clone needs setup, and every worktree needs its own state. Repeated manual setup should normally be unnecessary.** Separate three lifetimes:

| Lifecycle | What happens | Frequency |
| --- | --- | --- |
| Clone trust/setup | Inspect and integrate trusted hook dispatch; register supported entrypoints | Once per clone, then reconcile on relevant changes |
| Worktree state | Discover Git metadata, resolve `W`, validate ownership, compile policy | Once initially, then idempotent lazy reconciliation |
| Worker protection | Apply the selected OS profile before running a tool | Every independent worker process tree |

Plain clone does not install arbitrary tracked hook scripts. An already configured hook can run after clone/worktree creation; `--no-checkout` skips the post-checkout trigger. A post-checkout failure does not undo the completed checkout. Therefore hooks are a convenience trigger and tool-entry reconciliation is the reliable fallback. [W1]

### 6.2 Discovery and identity

Use Git to discover the checkout, per-worktree metadata, and common metadata:

```sh
git rev-parse --show-toplevel
git rev-parse --absolute-git-dir
git rev-parse --path-format=absolute --git-common-dir
```

Use `git rev-parse --git-path <name>` for Git-owned paths. A linked worktree can have a `.git` file, so directory concatenation is not sufficient. [W2] [W3]

Resolve `W` using the existing storage contract and a worktree identity. If an inherited `SIMPLE_WORKTREE_STORAGE_ROOT` belongs to another worktree, refuse it with a concrete explanation or apply a deliberately configured identity namespace. Never let two worktrees accidentally share mutable build output.

Git configuration is normally shared across worktrees. Do not store a single worktree's absolute output path in common config. Avoid enabling `extensions.worktreeConfig` solely for this feature; use worktree storage for guard state. Existing worktree-specific config must still be respected. [W2]

### 6.3 Setup sequence

1. Discover worktree and Git identities without mutating them.
2. Read and validate manifests/policy; check required bootstrap tooling.
3. Resolve `U` and `W`, validate ownership, and create permitted marked state.
4. Inspect effective hook configuration, existing dispatcher, executable state, and local chaining.
5. Extend the existing installer/dispatcher integration when applicable; preserve foreign hooks and avoid recursive chains.
6. Probe platform protection capabilities and write an accurate setup receipt.
7. Run a shallow layout check and show remaining migration violations.
8. Return ready, degraded, or blocked with a specific reason.

Do not download toolchains or scan every source file merely to initialize a worktree. A missing compiler can use a small bootstrap/setup entrypoint; that entrypoint must fail explicitly if required capabilities are not implemented.

### 6.4 Hook integration

Reuse `scripts/setup/install-must-check-hooks.shs`, `scripts/hooks/`, and `scripts/check/check-hook-installation.shs`. The current installer primarily handles pre-push; adding workspace/pre-commit/post-checkout behavior is implementation work. [R5] [R6]

A relative `core.hooksPath` can resolve from the worktree hook execution directory, but do not overwrite an existing custom hook manager. Inspect effective configuration and integrate deliberately. A hook dispatched from a checked-out branch executes that branch's code; environments that inspect untrusted branches should use a trusted installed dispatcher and treat branch policy as data. [W11]

The lazy `ensure` operation must not repeatedly change hook configuration or silently enable global hooks. It checks freshness and performs safe worktree-state reconciliation; hook installation belongs to explicit clone setup.

### 6.5 Proposed CLI

```sh
simple workspace setup
simple workspace ensure
simple workspace doctor
simple workspace check --index
simple workspace check --worktree
simple workspace check --ref <commit>
simple workspace run --profile build -- <command>
simple workspace clean --dry-run
```

`setup` performs clone integration; `ensure` is cheap and idempotent; `doctor` explains policy, paths, hook wiring, capabilities, and active receipts. Normal build/test/package entrypoints call `ensure` internally and launch their worker with a declared profile.

After `git worktree add`, an installed post-checkout hook may initialize the worktree. If absent, skipped, or interrupted, the next managed tool invocation does so. Plain Git operations remain functional under the default developer profile.

## 7. Temporary data, generation, publication, and cleanup

### 7.1 Two storage authorities

Reuse the current environment names:

```text
SIMPLE_USER_STORAGE_ROOT       -> U
SIMPLE_WORKTREE_STORAGE_ROOT   -> W
default W                     -> <worktree>/.simple/storage
```

The shell helper currently uses platform-specific user defaults and derives tool cache, temp, and build paths from these roots. The common design adds validation, ownership, and consistent path derivation through the existing interfaces. [R7] [R9]

Do not create an independent root-level `tmp` allocator alongside `W/tmp`. During migration, old paths are compatibility inputs with receipts and expiry criteria. Avoid new symlink aliases that create platform-specific behavior or policy escapes.

### 7.2 Namespace contract

Retain the existing storage-class grammar and specialize within it:

| Class | Path pattern | Lifetime |
| --- | --- | --- |
| Reusable cache | `U/cache/<producer>/<schema>/<shard>/<key>` | Evictable, recreatable |
| Download | `U/downloads/<producer>/<digest>/` | Verified archive; cache policy |
| Toolchain/package | `U/toolchains/<tool>/<version>/<target>/…` | Managed reusable content; pin active consumers |
| Build | `W/build/<product>/<profile>/<target>/<phase>/<attempt>/` | Incremental build lifecycle |
| Generated scratch | `W/tmp/gen/<session>/<tool>/…` | Operation-owned; clean after success |
| Other scratch | `W/tmp/<operation>/<session>/…` | Operation-owned |
| Test artifacts | `W/test-artifacts/<suite>/<run>/` | Test retention policy |
| Evidence | `W/evidence/<plan-or-release>/<run>/` | Retain through review/admission requirements |
| Admitted release packages | `W/evidence/release-<release-id>/<attempt>/packages/<product>/<phase-or-stage>/<host>/<profile>/<asset-name>` | Retained immutable package bytes; excluded from temporary cleanup |
| Managed worktree | `W/worktrees/<owner>/<worktree-id>/` | Explicit worktree lease and removal policy |
| Workspace control | `W/workspace/` | Small policy/cache/receipt state; registered protected subtype |

The `phase` and `attempt` suffixes extend a producer's build namespace; they do not create new roots. The workspace-control subtype is registered with cleanup policy before use.

The release package row is a retained subtype of the existing evidence class. `release-id` is the coordinated product/version identity, such as `simple-1.0.0-rc.1`; `attempt` is the immutable candidate attempt. Artifacts without a phase or tool stage use the neutral path segment `payload`, while the manifest records phase as not applicable. Store the release manifest and receipts alongside `packages/`. Retain admitted bytes locally or archive them to the approved durable artifact store before local or Actions retention expires.

Existing shell helper paths such as `W/tmp/tools/<tool-id>` remain compatibility projections until their callers migrate. One path policy owns the translation.

### 7.3 Generate, publish, delete

```mermaid
flowchart TD
    A["Allocate marked session"] --> B["Generate in tmp"]
    B --> C["Validate output"]
    C --> D["Stage payload and publication record"]
    D --> E["Publish atomically"]
    E --> F["Append completion event"]
    F --> G["Clean owned scratch"]
    B --> H["Retain bounded failure evidence"]
    C --> H
    D --> H
```

Each session carries operation identity, producer, worktree identity, allowed cleanup class, and lease information. Validate tool and operation IDs as path segments; reject separators, `.`/`..`, reserved names, and excessive length.

Generation uses disk-backed temporary storage by default. Do not force large compiler outputs into RAM-backed storage. Stream hashing, copying, and archive processing with bounded buffers.

Publish through `AtomicArtifactPublisher`. Stage on the destination filesystem, validate expected files/digests, and prepare immutable ownership/publication metadata inside the staged directory before atomically exposing it. Where crash durability is promised, synchronize payload, metadata, and containing directories as required by the backend. If the destination cannot contain its record, use a durable prepare/commit journal with explicit recovery rules.

A crash after publication is reconciled from that already-persisted record and the visible destination identity; a later completion event is supplementary. Publication metadata does not claim release admission before qualification has succeeded. A cross-filesystem move requires destination-local copy/verification followed by publication; it is not an atomic rename. Retain the source until publication and durable recovery state succeed. [R9]

For generated source intended for version control, publish through an explicit managed source-update operation. Temporary generation must not silently overwrite hand-maintained source.

### 7.4 Cleanup safety

Cleanup is limited to marked, owned, disposable descendants. The plan and execution phases must:

1. Verify root and subtree ownership markers against current canonical identity.
2. Prove containment using directory handles or platform-equivalent safe resolution.
3. Reject symlink/junction/reparse escapes, unexpected mounts, and protected subtrees.
4. Acquire a cleanup lease and check producer leases.
5. Treat uncertain liveness as in use; a stale PID or elapsed TTL alone is insufficient.
6. Revalidate identities before deletion so a path swap cannot redirect cleanup.
7. Remove only the planned disposable scope and emit a receipt.

On Linux, handle-relative resolution with appropriate `openat2` resolution constraints supports containment checks; a string-prefix test does not. Other backends must demonstrate equivalent behavior. [W12]

Dry-run creates no workspace state, including on a fresh uninitialized clone. It uses read-only inspection and bypasses mutating `ensure`, marker creation, policy-cache/receipt writes, hook repair, and tool downloads. Unknown root files are reported; repair can quarantine explicitly selected material with reversible receipts. Tracked source is never automatically moved by generic cleanup.

Ownership and cleanup authority are established by the trusted storage owner, not accepted solely from an arbitrary file inside worker-writable scratch. Keep authoritative control records outside the worker's writable grant and validate any worker-produced claims. A marker by itself does not authorize deleting a checkout.

Generic TTL/recursive cleanup excludes managed worktrees. Their explicit removal operation checks live leases, dirty and untracked content, and Git's locked-worktree state, then uses supported Git worktree removal and reconciles Git metadata. It must not silently force removal of active or dirty worktrees. [W2]

`.scv/quarantine` is recovery data with a separate retention policy. Qualification receipts and admitted packages are also outside ordinary scratch TTL cleanup.

### 7.5 Sharing, cache eviction, and installation

Share verified immutable downloads by digest. Coordinate concurrent downloads with a per-key lock and destination-local staging. Mutable builds remain worktree-local.

An installed tool must remain usable after download-cache eviction. Give the installation its own complete payload in a versioned prefix, or a clearly managed durable store whose pinned objects cannot be evicted. Avoid writable hardlinks from an installation into shared content.

An install destination is a user-selected publication target, not a third temp/cache authority. Existing credentials and user configuration stay in their established locations; this refactor does not migrate them into cache storage.

## 8. Common tool and library distribution

### 8.1 Product registry

Add a typed product registry under `config/tools/`, or extend the existing authoritative registry where one already serves this role. It must describe identity, not duplicate workspace permissions.

Each product record includes:

| Field | Purpose |
| --- | --- |
| `id` and `kind` | Compiler, tool, library/SDK, plugin, or bundle |
| `source_owner` | Canonical source location |
| `version_source` and `tag_pattern` | Product version and existing public tag convention |
| `entrypoints` | User-facing executable names |
| `dependencies` | Required runtime libraries, assets, and private helpers |
| `host_triples` / `target_triples` | Where it runs / what it can produce |
| `compatibility` | Compiler/runtime/plugin/package ABI constraints |
| `asset_template` | Canonical archive naming |
| `storage_producer` | Namespace passed to shared storage APIs |
| `install_layout` | Payload placement and launcher behavior |
| `qualification` | Required package/runtime evidence |
| `exception` | Explicit SPipe placement/lifecycle exception where applicable |

Independent tools can retain independent semantic versions and public tag prefixes. Common rules standardize identity and placement; they do not force every tool to use the compiler's version.

### 8.2 Package layout

| Package location | Content |
| --- | --- |
| `bin/` | User-facing executable entrypoints |
| `libexec/<product>/` | Private executables and helpers |
| `lib/<product>/` | Runtime libraries and plugins, partitioned by ABI as needed |
| `include/<product>/` | Public headers and SDK interfaces |
| `share/<product>/` | Runtime assets, schemas, documentation, licenses and notices |
| `metadata/` | Product manifest, compatibility, provenance/receipt references |

Windows may require dependent DLLs beside the executable or an explicitly configured loader policy. Test relocation on every platform; do not ship hardcoded build/worktree paths. Debug symbols are separate assets when useful, bound to the exact binary identity.

A tool is eligible for a standalone binary download only if it is actually self-contained or has an explicit dependency contract. Otherwise distribute an archive containing its complete runnable payload. A successful `--version` command alone does not prove package completeness.

### 8.3 Download and install

Resolve a version/channel once, then pin the tag, manifest, asset name, digest, target/ABI, and compatibility for the operation. Download to owned staging, verify before extraction, reject unsafe archive paths and escaping links, and atomically publish verified content.

User-facing "latest stable" discovery is a convenience that resolves to a pinned identity. Bootstrap/release producers use explicit identities and receipts. They must not select a compiler merely because its filename has the highest phase number.

Installers, package-manager wrappers, npm adapters, and container packages consume admitted payloads. If an adapter changes distributed bytes or layout, assemble and test that deliverable before its own admission.

### 8.4 SPipe exception

SPipe keeps its existing source, state, plugin, and release conventions under this plan. Register its actual owned scopes and route its existing entrypoints through an adapter only where required for interoperability.

The exception does not exempt all `plugins/`, all `examples/`, all tool downloads, or the repository root. It does not confer SPipe's write scope on other workers. No common-layout migration should relocate SPipe implicitly.

## 9. Compiler phases and GitHub releases

### 9.1 Distinguish the dimensions

The following values describe different things and must not be overloaded:

| Dimension | Example | Meaning |
| --- | --- | --- |
| Product version | `1.0.0-rc.1` | Semantic identity |
| Channel | `rc` | Derived release channel |
| Candidate attempt | `a023` | Immutable build/qualification attempt |
| Compiler phase | `phase4` | Bootstrap lineage under a named phase schema |
| Artifact stage | `stage5` | Tool/package assembly stage where applicable |
| Host triple | `x86_64-pc-windows-msvc` | Platform/ABI that runs the binary |
| Target triple | `aarch64-unknown-linux-gnu` | Platform/ABI generated by a compiler/backend |
| Profile | `release`, `debug` | Build mode |
| Role | `compiler`, `tool`, `sdk`, `plugin`, `symbols` | Payload purpose |

An unsuccessful or repeated attempt for `1.0.0-rc.1` gets another attempt identity. It does not silently become `rc.2`. A new semantic RC version requires a coordinated version-policy update.

### 9.2 Canonical phase schema

Adopt a versioned schema `simple-bootstrap-phase/1`:

| Phase/stage | Meaning | Evidence requirement |
| --- | --- | --- |
| Phase 1 | Rust/Cargo bootstrap seed | Source, toolchain, configuration, seed digest |
| Phase 2 | Simple compiler produced using the seed | Producer Phase 1 digest and build receipt |
| Phase 3 | Self-hosted compiler produced using the admitted preceding compiler | Producer lineage and required bootstrap evidence |
| Phase 4 | Release/debug compiler products from the declared self-hosted chain | Required Phase 3-to-4 chain and platform qualification |
| Stage 5 | Essential tools/packages produced with an admitted compiler | Tool identity, producer compiler phase/digest, package tests |

This resolves the README versus legacy `.spk` naming conflict. A legacy `PHASE=1` package must not be relabeled solely from the old number: translate using its actual producer evidence. If lineage is missing, mark it legacy/unverified. Preserve old public assets; publish a new corrected identity instead of rewriting history. [R13] [R16]

Libraries, SDKs, and plugins carry meaningful producer-phase fields where applicable; they do not receive a fictitious compiler phase. A cross-built binary also records whether runtime evidence is native, emulated, or unavailable.

### 9.3 Artifact identity and examples

The release manifest is authoritative. It includes product/version/channel, candidate attempt, source commit, phase schema, phase or artifact stage, producer digests, host/targets, profile, role, compatibility, payload digest, archive digest, and evidence references.

GitHub assets are a flat collection, so encode necessary dimensions in filenames and organize the richer hierarchy in manifests and local storage. Proposed examples:

```text
simple-1.0.0-rc.1-phase4-x86_64-pc-windows-msvc-release.zip
simple-1.0.0-rc.1-phase4-x86_64-unknown-linux-gnu-release.tar.gz
simple-1.0.0-rc.1-phase4-x86_64-unknown-linux-gnu-debug-symbols.tar.gz
simple-mcp-1.0.0-rc.1-stage5-x86_64-unknown-linux-gnu-release.tar.gz
simple-sdk-1.0.0-rc.1-x86_64-unknown-linux-gnu.tar.gz
release-manifest.json
checksums.sha256
```

These filenames illustrate the contract; they are not claimed existing downloads. Independently versioned tools substitute their own version. Include a role suffix whenever otherwise two assets could collide.

Candidate storage additionally includes `aNNN` so attempts never overwrite each other. Final release filenames may omit the attempt because the immutable manifest binds each to the selected attempt.

### 9.4 Qualification and support

Keep `release/support.sdn` authoritative for required and optional rows. At the inspected snapshot, Windows x64/MSVC is required for RC. A Linux candidate alone cannot satisfy it. A diagnostic Phase 4 build from Phase 2 is not equivalent to required Phase 3-to-4 qualification. [R12] [R17]

Implement Windows receipts and admission before claiming that RC qualification works. If the project wants multiple required targets, change and test the support schema/parser/aggregator first; the current exactly-one-required-target assumption is explicit.

Every support row reports actual evidence. Cross-build success, a smoke test, native bootstrap convergence, and whole-test success are different results. Optional platforms may be absent. Published notes must not convert missing evidence into a green checkmark.

### 9.5 Publication pipeline

```mermaid
flowchart TD
    A["Freeze identity and policy"] --> B["Build platform candidates"]
    B --> C["Bootstrap and runtime evidence"]
    C --> D["Package and install tests"]
    D --> E["Aggregate required support"]
    E --> F["Admit exact archives"]
    F --> G["Upload complete draft"]
    G --> H["Verify remote assets and tag"]
    H --> I["Publish once"]
    C --> J["Retain failed attempt evidence"]
    D --> J
    E --> J
```

1. Freeze source commit, version/support policies, dependency identities, candidate attempt, and producer toolchains.
2. Build each platform/phase/profile through the shared path and protection APIs.
3. Execute required bootstrap and whole tests on the appropriate platform.
4. Package compiler, tools, SDK/libraries, plugins, symbols, and relevant registry adapters from exact outputs.
5. Test installation and relocation from a clean destination, including libraries, assets, and real tool operations.
6. Produce individual archive checksums, payload identities, manifests, evidence, and the project's required attestations.
7. Aggregate required support rows and produce an admission receipt.
8. Create a draft GitHub Release for the existing approved tag; upload only admitted artifacts.
9. Verify remote asset names/counts/content identities and the tag's commit against admission.
10. Publish once. Promotion performs no rebuilding or repacking.

Keep Actions artifact identity/digest separate from each contained archive's SHA-256. Actions artifacts transfer job outputs; they are not interchangeable with dependency caches or a permanent installation store. Preserve admitted bytes beyond the candidate retention window when delayed promotion is possible. [W13]

When repository release immutability is enabled, published assets and the associated tag gain protection; drafts remain mutable. Release prose can still change, so the machine-readable manifest asset is the authority. Upload the complete asset set before publication. [W14]

Use explicit `--verify-tag`, `--prerelease` for RC, and `--latest=false`. Do not rely on automatic tag creation or automatic "latest" selection. These flags do not themselves establish correct provenance; the admission/remote verification steps do. [W15]

### 9.6 Release workflow changes

| Workflow area | Required change |
| --- | --- |
| Candidate | Resolve storage once; carry paths/receipts; add required Windows qualification; normalize phase schema |
| Admission | Verify version/channel, required support, exact archive digests, lineage, and dependency completeness |
| Tag release | Retrieve admitted candidate assets and publish them; remove rebuild/repack steps from promotion |
| Diagnostic availability drop | Use a clearly diagnostic identity; never claim qualified semantic RC support |
| Upload | Remove overwrite semantics for candidate/final identities; compare an existing immutable identity and stop on mismatch |
| Registry distribution | Consume already admitted artifacts; test wrappers as deliverables before publication |
| Notes and downloads | Generate platform, phase, tool, license, and availability rows from authoritative manifests/evidence |

Preserve existing protected-tag/owner publication rules. This document does not authorize a release dispatch.

## 10. Implementation and migration plan

### 10.1 Ordered work packages

| Package | Work | Depends on | Exit gate |
| --- | --- | --- | --- |
| M0 — Inventory and freeze contracts | Pin source, classify producers/root entries, record baselines, identify policy owners, preserve SPipe scopes | None | Reviewed migration inventory and versioned contracts |
| M1 — Correct existing guard | Fix parser, ancestor checks, staged semantics, dry-run, typed errors, baseline handling, restore receipts | M0 | Guard regression cases pass without broad scans |
| M2 — Unify storage and setup | Extend shared resolver, validate IDs/markers, reconcile per worktree, integrate existing hooks/doctor | M0, M1 | Fresh clone and multi-worktree tests pass |
| M3 — Migrate producers | Bootstrap/build, tests, package downloads, IDE/MCP, agent worktrees; producer/consumer pairs | M2 | No new legacy writes in migrated lanes |
| M4 — Worker confinement | Implement capability reporting and native adapters through existing host owners | M2 | Required operation denials and compatibility tests pass |
| M5 — Artifact/release contract | Phase schema, product registry, packaging layout, version/support checks, Windows receipt path | M0, storage parts of M2 | Validated manifest and platform admission fixtures |
| M6 — Promotion workflow | Build/test/package candidates; publish exact admitted assets; repair diagnostic drop semantics | M3, M4 for required profiles, M5 | Private/draft rehearsal matches exact candidate digests |
| M7 — Documentation and enforcement | README, guides, manifests, policy tables, deprecation notices; remove migrated compatibility writes | M1–M6 | Documentation matches measured behavior; strict CI enabled |
| M8 — Retire legacy state | Remove obsolete outputs/aliases only after receipts, consumers, and rollback windows are satisfied | M7 | Final audit and owner sign-off on remaining exceptions |

M3 producer lanes and M4 platform adapters can run in parallel after their shared contracts are stable. One owner edits each generated policy/registry surface. M5 can begin early but cannot bypass required storage and qualification gates.

### 10.2 File-level work map

| Existing or proposed file group | Intended change |
| --- | --- |
| `FILE.md` and linked child manifests | Strict declaration format, semantic regrouping, obsolete-root retirement after migration |
| `scripts/check-workspace-root-guard.shs` | Correctness fixes immediately; later thin shared-evaluator adapter |
| `scripts/check/check-directory-fanout.shs` | Explicit snapshot modes, same-snapshot baseline, single-pass evaluation |
| `scripts/tool/storage-roots.shs` | Validated compatibility facade; avoid independently evolving path semantics |
| `src/lib/common/storage_roots/` and existing implementation | Ownership/lease/path/publication extensions required by migration |
| `config/workspace/policy.sdn` | Lifecycle and protection semantics |
| `src/lib/common/workspace_policy/` and `src/lib/nogc_sync_mut/workspace_policy/` | Shared pure contracts and bounded evaluator |
| Existing SOSIX/host process owners + `tools/workspace_confinement/` | Capability-aware worker enforcement; no duplicate runner |
| Existing hook installer, dispatcher, and checker | Worktree reconciliation, invocation verification, safe chaining |
| Existing MCP protection owner | Shared decisions and managed-write behavior |
| `release/version.sdn` and projections | Consistent version/channel and registry metadata |
| `release/support.sdn` and consumers | Required-platform admission; schema evolution if needed |
| `.github/workflows/candidate.yml` | Canonical paths and complete qualification inputs |
| `.github/workflows/release.yml` | Promotion-only publication and corrected diagnostic releases |
| Product build/install adapters | Common registry, archive layout, verified download/install paths |
| `README.md` and existing guides | Section 12 changes after the implemented commands are verified |

### 10.3 Safe migration transaction

For each producer:

1. Record old path, content class, owner, consumers, active sessions, and intended target.
2. Add the new resolver-based write path and update readers together.
3. If necessary, allow a temporary explicit legacy read path with a visible receipt.
4. Stage/copy or move only owned content; verify before publishing the target.
5. Exercise the real build/test/tool path and check that source/root layout is clean.
6. Stop legacy writes; observe compatibility reads until no required consumer remains.
7. Remove old generated content only when ownership and lease checks permit it.
8. Remove the old root permission/manifest entry after its source/fixture consumers have migrated.

Do not delete untracked material merely because a clean branch would not contain it. Do not revert another agent's work to simplify a directory move. Track each bounded migration in its own reviewable change.

## 11. Verification and performance gates

### 11.1 Required functional cases

| Area | Required evidence |
| --- | --- |
| Policy | Malformed/missing manifests, duplicate declarations, descriptive backticks, escaping links, cycles |
| Paths | Forbidden root entry, forbidden ancestor, ignored junk, broken symlink, Unicode, whitespace/newline names, case collisions |
| Git snapshots | Added/renamed/deleted/type-changed entries; staged policy differing from worktree; historical ref using its own baseline |
| Dry-run/error handling | No persistent mutation even before setup; no lazy-initialization writes; failed audit cannot move files; contradictory flags handled |
| Hook setup | Missing path, non-executable target, foreign hook manager, repeated install, old launcher recursion |
| Worktrees | Fresh clone, no-checkout clone, linked/detached/moved worktree, cross-drive Windows paths, concurrent worktrees |
| Ordinary development | Editor atomic saves, checkout, merge, rebase, manifest changes |
| Worker denial | Create, overwrite, truncate, unlink, rename/link across scopes, inherited write handles, metadata-limit reporting |
| Storage | Invalid IDs, inherited wrong worktree root, symlink/junction/mount escape, race during cleanup/publication |
| Cleanup | Live lease, PID reuse/uncertainty, unowned data, source fixtures, quarantine, Git-aware worktree removal, crash recovery |
| Publication durability | Crash before/after atomic visibility; persisted publication record reconciles without inventing qualification evidence |
| Packaging | Relocation, complete dependencies/assets, ABI mismatch, unsafe archive members, cache eviction after install |
| Release | Version/channel mismatch, missing required Windows evidence, stale/different attempt receipt, altered archive, wrong tag commit |
| Compatibility | SPipe behavior unchanged; old tool entrypoints work through documented adapters during migration |

Tests should exercise meaningful failure behavior and mutation boundaries. Do not add a second implementation solely to assert that it returns the same decisions.

### 11.2 Performance objectives

The following are **engineering budgets**, verified against measured fixtures:

| Path | Objective |
| --- | --- |
| Idle workspace | No required background daemon or polling |
| Compiler parse/read loop | No added policy subprocess or per-source-file userspace filesystem audit |
| Repeated in-process root resolution | No environment reread, filesystem I/O, or allocation after valid initialization |
| Small staged check | Work proportional to changed paths and affected boundaries |
| Policy memory | Bounded by declared policy/entries, not total unrelated tracked files |
| Normal guard invocation | Bounded process launches; self-tests run in dedicated test/CI modes |
| Worker launch | One capability/policy setup per independent worker tree; descendants inherit |
| Large temp/archive work | Streaming I/O; no full archive or whole tree in memory |

Initial measurement targets for a documented local-SSD fixture of up to 200 boundaries, 10,000 immediate declarations, and 1,000 changed paths:

- Native warm layout check: aim for p95 at or below 250 ms on Linux and 1 s on Windows.
- Incremental policy/guard memory: aim for at most 16 MiB above the runtime baseline.
- End-to-end representative compile overhead from confinement: aim for no more than 2% median beyond measured run-to-run noise.

Publish machine, OS/filesystem, policy size, changed-path count, cache state, sample count, timings, peak RSS, and process counts. Compare the same compiler/configuration with and without the new path. If a target is not met, optimize or revise it with evidence before making a performance claim.

A synthetic large unrelated subtree must not make a tiny staged check scale with the whole repository. Include both warm and cold policy initialization, concurrent worktrees, Windows process-start cost, and realistic bootstrap/package runs.

### 11.3 Rollout gates

Start new detection in report mode only where an explicit historical baseline is required. Fix correctness and migrate producers before enforcing their new path rule. Preserve existing mandatory checks throughout.

A skipped native test is recorded as unsupported/unverified, not passed. A mock filesystem test cannot establish actual Windows ACL or Linux kernel enforcement. Release qualification needs real platform execution appropriate to the policy.

## 12. README and documentation update

### 12.1 Main README changes

Update the main README after the corresponding behavior is implemented:

| Section | Change |
| --- | --- |
| Status and badges | Remove unsupported timeless readiness claims; link dated evidence and current support policy |
| Install/download | Show manifest-derived product, platform/ABI, phase/stage, profile, channel, and verification links |
| Developer quick start | Explain trusted clone setup and automatic worktree reconciliation |
| Project structure | Show stable source roles and the single worktree storage authority |
| Build/bootstrap | Define canonical phase schema and producer requirements |
| Tooling | Explain common source/package/download/install rules and the SPipe exception |
| Cleanup | Explain owned tmp generation, explicit dry-run, and separate recovery quarantine |
| Release process | Link candidate qualification and exact-byte promotion rules |

Do not advertise `simple workspace` commands until implemented and exercised on the documented platforms. Keep existing working bootstrap instructions during the transition.

### 12.2 Ready-to-adapt README text

The block below is intended for insertion after implementation. Command names are the target contract from Section 6.

> #### Developer workspace
>
> Clone the repository and run workspace setup after reviewing and trusting the checkout:
>
> `git clone --recurse-submodules https://github.com/ormastes/simple.git`
>
> From the checkout, use the installed or bootstrapped Simple launcher to run `simple workspace setup`. Setup checks repository layout, configures supported hook integration, resolves storage, and reports available protection.
>
> Build, test, and package commands reconcile their worktree automatically. After `git worktree add`, the installed hook or the first managed command initializes the new worktree. Each worktree has separate mutable build and temporary state.
>
> Use `simple workspace doctor` to inspect paths, hook wiring, policy, and worker-protection capability. Use `simple workspace check --index` before committing a layout change.
>
> #### Generated files and cleanup
>
> Generated scratch belongs under the resolved worktree storage root, normally `.simple/storage/tmp/`. Build outputs, test artifacts, and retained evidence have separate namespaces. Tools publish successful results before cleaning owned scratch.
>
> Preview cleanup with `simple workspace clean --dry-run`. Cleanup excludes source, active sessions, unowned files, and recovery quarantine.
>
> #### Tools, libraries, and downloads
>
> First-party applications live under `src/app/`; reusable libraries use the existing `src/lib/` ownership structure. Repository `tools/` contains development and packaging integrations. Downloaded binaries are verified and stored outside source directories.
>
> Release packages contain the complete runnable payload and declare platform/ABI, compatibility, version, and producer lineage. SPipe retains its existing placement and lifecycle as the documented exception.
>
> #### Binary phases and release candidates
>
> Compiler phases identify bootstrap lineage: Phase 1 seed, Phase 2 seed-built Simple, Phase 3 self-hosted compiler, and Phase 4 release/debug products. Stage 5 identifies tools assembled with an admitted compiler. Individual tools and libraries record the applicable producer metadata.
>
> Release candidate versions and build attempts are separate. Published downloads come from admitted candidates, with checksums and platform qualification evidence. Required platform support must pass before a release candidate is published.

The README download table should be generated from the admitted manifest, with columns:

| Product | Version/channel | Phase/stage | Host/ABI | Profile | Evidence | Download/checksum |
| --- | --- | --- | --- | --- | --- | --- |
| Populated by release tooling | Exact admitted identity | Applicable schema label | Full target triple | Actual profile | Native/emulated/unverified status | Exact asset and digest |

The example row is a schema description, not a download claim. A missing product/platform is omitted or clearly marked unavailable.

### 12.3 Supporting documentation

Update the existing root-guard requirements/design/plan, centralized-storage design, bootstrap guide, Windows RC policy guide, tool installation guides, and release guide. Remove obsolete quarantine paths and reconcile "complete" status with actual tested behavior.

Place this consolidated document under an appropriate owned infrastructure planning/design directory if adopted into the repository, update that directory's manifest, and link it from the existing plans. Avoid duplicating contradictory copies across several phase folders.

## 13. Recovery and operating rules

| Failure | Required behavior |
| --- | --- |
| Policy cannot load | Return policy error; do not claim enforcement or perform repair |
| Required sandbox capability absent | Refuse strict worker launch; expose a documented degraded developer option |
| Setup interrupted | Re-run idempotent reconciliation; inspect partial receipt; preserve foreign hooks |
| Lock interrupted | Restore from matching original-state transaction or show explicit recovery instructions |
| Build/generator fails | Retain bounded diagnostic evidence; release lease; clean only eligible scratch |
| Publish interrupted | Keep destination incomplete state invisible; recover using the publisher receipt |
| Cleanup uncertain | Refuse and report the identity/lease/ownership conflict |
| Migration fails | Keep verified source/legacy copy and restore consumer mapping; do not delete evidence |
| Draft release incomplete | Leave unpublished; reconcile assets against admission |
| Published artifact wrong | Publish a new corrected version/identity under project policy; do not replace immutable bytes |

Rollback is per bounded migration. Keep compatibility readers only for their documented window; record remaining use. Turning off a new platform enforcement adapter must not disable layout validation or shared storage routing.

Final implementation review answers four questions with evidence: **Where may this operation write? Who owns the result? What exact bytes were qualified? Can setup, publication, and cleanup recover safely after interruption?**

## 14. Evidence and references

### 14.1 Repository evidence

All repository links below are pinned to the reviewed commit. They describe source at that snapshot, not the result of executing workflows.

| ID | Source | Used for |
| --- | --- | --- |
| R1 | [Root FILE.md][R1] | Declared roots, child manifests, fixture/recovery classification |
| R2 | [Workspace root guard][R2] | Guard, repair, and lock implementation findings |
| R3 | [Directory fanout guard][R3] | Snapshot, baseline, and performance findings |
| R4 | [Earlier root-guard plan][R4] | Historical scan hang and stale documentation |
| R5 | [Hook-installation checker][R5] | Hook wiring incidents, checks, and cache behavior |
| R6 | [Hook installer][R6] | Existing pre-push integration and preservation logic |
| R7 | [Tool storage helper][R7] | Existing roots and tool path projections |
| R8 | [Central storage contracts][R8] | Frozen common API |
| R9 | [Central storage design][R9] | Path grammar, markers, publication, cleanup |
| R10 | [Central storage implementation plan][R10] | Ownership and merge ordering |
| R11 | [Release version policy][R11] | RC version/channel mismatch and projections |
| R12 | [Release support policy][R12] | Required Windows RC support and parser constraint |
| R13 | [Release workflow][R13] | Tag rebuilds, main test dependency, diagnostic drop, legacy phase metadata |
| R14 | [Candidate workflow][R14] | Linux qualification, staging, and path inconsistency |
| R15 | [Repository license][R15] | Authoritative license identity |
| R16 | [README][R16] | Existing project structure, phase definitions, documentation scope |
| R17 | [Windows RC1 policy guide][R17] | Qualification versus diagnostic evidence |
| R18 | [Release manifest][R18] | Tracked release policy placement |
| R19 | [Bin manifest][R19] | Launcher/binary migration caution |
| R20 | [Fanout incident record][R20] | Baseline ratchet and concurrent-change considerations |
| R21 | [SOSIX runtime guide][R21] | Existing host process ownership and profile-specific support |

Key inspected blob identities: root guard `07f5acbbc61a67da110885d41be9417fc95319f0`; root manifest `2e3897d8e62615683952503c3c943883c2c56580`; storage helper `352e4ac7e592d6df5608ebb853102ce7377bd5c9`; fanout guard `717d7ecc697726a6180bf6370844caaab8065f1a`; version policy `533d0f2437722b61b5a4bf36ee8d2b1bae12cfcf`.

### 14.2 Primary technical documentation

Consulted 2026-11-30. Platform behavior still requires testing on supported deployment versions.

| ID | Source |
| --- | --- |
| W1 | [Git hooks][W1] |
| W2 | [Git worktree][W2] |
| W3 | [Git rev-parse][W3] |
| W4 | [Git diff][W4] |
| W5 | [Linux kernel Landlock documentation][W5] |
| W6 | [Linux Landlock manual and limitations][W6] |
| W7 | [Linux inotify manual][W7] |
| W8 | [Microsoft file security and access rights][W8] |
| W9 | [Apple App Sandbox][W9] |
| W10 | [FreeBSD Capsicum][W10] |
| W11 | [Git core.hooksPath configuration][W11] |
| W12 | [Linux openat2 manual][W12] |
| W13 | [GitHub workflow artifacts][W13] |
| W14 | [GitHub immutable releases][W14] |
| W15 | [GitHub CLI release creation][W15] |

## 15. Implementation and verification status

_Updated 2026-12-02 on `release/1.0.0` (verified on `Linux thor 6.8.12-1021-tegra aarch64`, 14 cores, 122 GiB RAM, Landlock ABI 4)._

| Package | Status | Evidence / Notes |
| --- | --- | --- |
| M0 — Inventory and freeze contracts | Complete | Plan saved at `doc/03_plan/infra/workspace/workspace_directory_release_architecture.md`; `config/workspace/policy.sdn` (`simple-workspace-policy/1`) and `config/workspace/FILE.md` registered in `config/FILE.md` and `FILE.md`. |
| M1 — Correct existing guard | Complete | G01–G10 fixed in `scripts/check-workspace-root-guard.shs` (single-pass manifest+policy compiler, column-1-only parsing, cycle/escape/missing-manifest exit 2, root-first check, dry-run zero mutation, NUL-safe Git records, transactional idempotent lock/unlock). `scripts/check/check-directory-fanout.shs` updated with `--index`/`--worktree`/`--ref` same-snapshot baselines and single-pass `awk` evaluation (9/9 selftest fixtures pass). |
| M2 — Unify storage and setup | Complete | `scripts/tool/storage-roots.shs` and `scripts/lib/storage-roots.shs` enforce segment validation and worktree-owner reconciliation; `StorageClass.WorkspaceControl` added across `src/lib/{common,nogc_sync_mut}/storage_roots/`; shared `src/lib/{common,nogc_sync_mut}/workspace_policy/` modules added; `scripts/setup/workspace.shs` + `src/app/workspace/main.spl` (`simple workspace`) + `scripts/hooks/post-checkout` + `install-must-check-hooks.shs --workspace-hooks` + policy-digest hook cache key implemented. |
| M3 — Migrate producers | Complete (core lanes) | MCP `src/lib/nogc_async_mut/mcp/fileio_protection.spl` routed through shared `workspace_policy` (stale hardcoded allowlist removed); `.github/workflows/release.yml` `rc-drop` migrated from root `release/` to `storage_roots_mktemp` owned staging. |
| M4 — Worker confinement | Complete (Linux); non-Linux honest degraded | `tools/workspace_confinement/simple_landlock_exec.c` enforces Linux Landlock ABI >= 3 (`WRITE_FILE`, `TRUNCATE`, `REFER`, `NO_NEW_PRIVS`) + FD > 2 sanitization; natively verified on Linux 6.8 (ABI 4): allows `$TMPDIR` writes (`status=confined`), denies source create/truncate/unlink/rename and leaked writable FD, fails closed for `release` profile when `immutable` backend is absent. |
| M5 — Artifact/release contract | Complete | `scripts/release/phase-schema.shs` (`simple-bootstrap-phase/1` validation, evidence-gated legacy `PHASE` translation, asset grammar, version/channel/Apache-2.0 parity); `check_multi_target_coverage` added to `src/app/release/support_policy.spl`; MIT -> Apache-2.0 metadata fixed in `.github/workflows/release.yml` and `tools/{mcp,lsp-mcp}-registry/package.json`. |
| M6 — Promotion workflow | Complete | Explicit `--verify-tag`, `--prerelease`, `--latest=false` on prerelease `gh release create`, owned staging + phase-schema translation in `rc-drop`; existing `stage-immutable-draft-assets.shs` and `candidate.yml` preserved and verified with `check-release-policy-parity.shs`. |
| M7 — Documentation and enforcement | Complete | `README.md`, `workspace_root_write_guard.md`, `centralized_temp_cache_roots.md`, and manifests updated; `test/01_unit/workspace/workspace_architecture_test.shs` (21/21 PASS) and `test/01_unit/workspace/workspace_policy_spec.spl` added. |
| M8 — Retire legacy state | Deferred by policy | Legacy root directories (`build/`, `tmp/`, `target/`) remain governed by migration receipts until consumer observation windows and explicit owner sign-off complete. |

### Measured Section 11.2 Performance Evidence (2026-12-02)

- **Host:** `Linux thor 6.8.12-1021-tegra aarch64`, NVMe local SSD, 14 cores, 122 GiB RAM.
- **Fixture:** 200 manifest boundaries, 10,000 immediate declarations, 1,000 changed paths, plus a 20,000-file unrelated subtree (`test/01_unit/workspace/workspace_architecture_test.shs`).
- **Results (7 warm samples after 1 warmup):**
  - 1,000 changed paths across 200 boundaries / 10,000 declarations: **p50 = 100.7 ms, p95 = 113.8 ms** (target: <= 250 ms Linux p95 — **PASS**).
  - Peak child RSS: **12.62 MiB** (target: <= 16 MiB — **PASS**).
  - 5 changed paths with 20,000 unrelated files: **p50 = 97.2 ms** (proves G10 subtree independence — **PASS**).
- **Fanout + depth guard (`check-directory-fanout.shs` on full ~112k-file repository):** **0.60 s** wall time after single-pass baseline optimization.

[R1]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/FILE.md
[R2]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/scripts/check-workspace-root-guard.shs
[R3]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/scripts/check/check-directory-fanout.shs
[R4]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/03_plan/infra/misc/workspace_root_write_guard.md
[R5]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/scripts/check/check-hook-installation.shs
[R6]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/scripts/setup/install-must-check-hooks.shs
[R7]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/scripts/tool/storage-roots.shs
[R8]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/lib/common/storage_roots/contracts.spl
[R9]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/05_design/centralized_temp_cache_roots.md
[R10]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/03_plan/agent_tasks/centralized_temp_cache_roots.md
[R11]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/release/version.sdn
[R12]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/release/support.sdn
[R13]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/.github/workflows/release.yml
[R14]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/.github/workflows/candidate.yml
[R15]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/LICENSE
[R16]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/README.md
[R17]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/07_guide/infra/rc1_windows_support_policy.md
[R18]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/release/FILE.md
[R19]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/bin/FILE.md
[R20]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/08_tracking/bug/directory_fanout_guard_red_on_landing_2026-08-11.md
[R21]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/07_guide/lib/sosix_runtime_library.md
[W1]: https://git-scm.com/docs/githooks
[W2]: https://git-scm.com/docs/git-worktree
[W3]: https://git-scm.com/docs/git-rev-parse
[W4]: https://git-scm.com/docs/git-diff
[W5]: https://docs.kernel.org/userspace-api/landlock.html
[W6]: https://man7.org/linux/man-pages/man7/landlock.7.html
[W7]: https://man7.org/linux/man-pages/man7/inotify.7.html
[W8]: https://learn.microsoft.com/en-us/windows/win32/fileio/file-security-and-access-rights
[W9]: https://developer.apple.com/documentation/security/app-sandbox
[W10]: https://man.freebsd.org/cgi/man.cgi?query=capsicum&sektion=4
[W11]: https://git-scm.com/docs/git-config#Documentation/git-config.txt-corehooksPath
[W12]: https://man7.org/linux/man-pages/man2/openat2.2.html
[W13]: https://docs.github.com/en/actions/concepts/workflows-and-actions/workflow-artifacts
[W14]: https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases
[W15]: https://cli.github.com/manual/gh_release_create
