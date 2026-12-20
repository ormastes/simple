# A11 bounded checkpoint bundle

DevHub's composition owner collects quiesced, authorized snapshots from the respective writers. The codec accepts explicit owner/schema/path/bytes records, not host paths or a filesystem scan. One checkpoint ID and exact source revision apply to the complete bundle. Each logical owner has one schema revision at the checkpoint; unknown owners are refused. Paths are relative, component-bounded and restricted to a portable ASCII subset; the restore owner must still map them to its private target and enforce platform-specific alias/permission rules.

The existing regular-member USTAR codec carries a canonical SDN manifest plus sorted owner/path payloads. Each row binds owner, schema, path, exact length and SHA-256. The whole archive hash must match the separately retained trusted operator receipt, along with checkpoint/source identity. Verification refuses unknown/missing/duplicate members, regular-file ancestor/descendant conflicts, noncanonical manifest, inconsistent schema, wrong path/mode/length/digest, and bounded parse/size failures before releasing any payload. The private mode is 0600. A bounded buffered profile admits at most 128 members, four MiB per file, 32 MiB per archive and 256 KiB metadata. A header-only preflight enforces metadata/member size before buffered payload materialization; the second shared reader verifies complete structure. Larger production checkpoints need the existing streaming archive family, not silently raised limits.

The fixture writes an actual archive in a private directory, reads it back, checks deterministic order and exact binary/empty data, and exercises wrong receipt identity, modified member with recomputed archive hash, extra member, duplicate, schema conflict, invalid path, unknown owner, both ancestor collision orders, valid siblings and oversized declared member/metadata headers. Native qualification of this scoped codec passed as recorded below. This codec does not provide cross-store quiescence, key/secret backup policy, atomic durable publication, staged restore, migrations or operator command integration. The existing A11 component restore receipts are separate prior execution evidence.

## Executed native receipt

Exact source `e1cb798bfc3330df1ac4b04077bc829b16116035`, admitted compiler SHA256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`, executable SHA256 `94daad45ff42c527c38a3279cecdedf4494e20d1e18ce7a862ce83131bc0f79d`. Native build and separate run exited 0/0. Actual fixture output: PASS canonical checkpoint archive, exact disk bytes, owner schema/generation and integrity refusal. Astra source review returned zero P0/P1/P2. This establishes the bounded codec, not installed operator publication or restoration.

### Local operator verification

`devhub checkpoint verify <archive> <trusted-sha256> <checkpoint-id> <source-revision>` is a read-only owner-boundary operation. The selected local operator supplies a trusted digest and expected identities independently of the archive; OS access and provisioned parent path ownership remain the local trust boundary. The command uses the bounded regular-file/no-follow reader, then the canonical codec. It prints only a member count on success (exit 0), a generic read/verification refusal (exit 1), or usage refusal (exit 2); no payload or local path is printed. Help exits 0. This is deliberately not exposed through DevHub remote routing and grants no restore authority. The separate native fixture produces one archive, then exercises the operator command in independent processes with correct/incorrect digest and identity, malformed arguments and missing/symlink file; its host harness records the archive hashes before and after. Installed DevHub dispatch qualification remains separate.
The native launcher consumes only known leading `itf` or script invocation positions; later operands are opaque, including an archive path ending in `app/devhub/main.spl` and a source identity equal to `itf`. The fixture checks these calls through the shared argv decoder and creates its seed only in a newly allocated private child directory.

Qualification attempt on exact source `8320203f2f921e8f142bffdafa3bc74ec5a920a5`: Astra re-review closed the argv and fixture findings. The native build was not launched: 40 resource admission observations over a bounded 20-minute window reported available memory from 12,176,312 to 29,001,724 KiB, below the predeclared 33,554,432 KiB floor. Admission exited 3. No operator executable or test outcome was produced. Retain this as resource refusal, not a behavioral failure or an installed qualification; retry only after meaningful host capacity change.

Native qualification after meaningful host capacity recovery (2026-12-09): source `fc4137deb359af025885d1a9f9c032dd099ac0d8`, admitted Stage2 compiler SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`, two-worker explicit `core-c-bootstrap` native probe SHA-256 `f4af4c0ac2f9fda5cd45f184a1afbbca43c45f510c8b78e7bbc1cfffc2088d9b`. Resource admission 0 at 55,324,280 KiB available and 16,761,536 KiB disk; build and independent seed exit 0. All independent invocations exercise the shared argv decoder; exact known launcher forms preserve path and literal `itf` source operands. Correct verification exits 0 with `CHECKPOINT_VERIFIED: members=1`; wrong digest, checkpoint ID, source ID, absent archive and symlink each exit 1; unauthorized restore verb exits 2; help exits 0. Harness exits 0 and the archive hash is identical before and after. The fixture calls the real command handler but does not compile or execute the entire DevHub dispatcher or installed wrapper. Installed operator dispatch, coordinated backup and restore remain unqualified A11 gates.

### Read-only preparation of one SCV checkpoint envelope

The local caller of `devhub_checkpoint_prepare_scv_v1` provides the archive path, trusted archive digest, checkpoint ID, source revision, current SCV checkpoint authority and expected SCV state revision. The shared operator file reader verifies one bounded regular archive. Preparation accepts exactly one member with owner `scv`, path `database.checkpoint`, and the schema revision from the independently pinned SCV policy.

The SCV owner decodes its original signed checkpoint envelope and checks the repository, namespace, epoch, policy, signer, signature and checkpoint revision. After the state revision matches, the function returns the exact envelope bytes in memory together with both SCV revisions. It accepts no destination path or activation callback. Object/page availability, installation, publication and service resume remain responsibilities of the SCV effect owner. The existing operator CLI remains a verification entry point.

The first three qualification attempts did not execute the fixture. On the first source revision, the sparse compiler inventory required four tracked alias targets. After those were materialized, the build reached MIR and failed on SSpec matcher calls imported by the previous test helper. The revised fixture shares a standalone SCV checkpoint constructor with the existing unit fixture. Its two-worker build was terminated by the disk reserve monitor at 106 seconds, with 13,033,549,824 disk bytes available. The later available disk reading was 10,463,522,816 bytes, below the required 12 GiB reserve. At that observation neither the exact prepared bytes nor the private owner sentinel had a runtime result. [Source identities, diagnostics and resource measurements](../../../03_plan/release/1.0.0/completion_a11_scv_checkpoint_preparation_2026-12-09.sdn)

**Subsequent native observation.** The exact reviewed source `380db283092a9c9f31d91ba3728b7a9c21f2c6b4` was built in an isolated tmpfs worktree using the admitted Stage2 compiler, two workers and explicit `core-c-bootstrap`. Cycle four reached linking but exited 1 because the sparse checkout omitted `tools/counterpart/sdk/c/simple_counterpart_abi.h`. Cycle five materialized the exact tracked header blob `7c65a95fa19c854efedd48ac0bab902fb0656ce4`, preserved the scratch cache, built and executed the private fixture with exits 0/0. Probe SHA-256 `52608e8f6597b93816d0cec82d2453b6371897283627b94992eef6902038c60b`. The positive signed SCV envelope bytes and both revisions were checked in memory, refusal controls executed, and the independent private `ACTIVE` sentinel retained its exact prior bytes. The positive outer archive was overwritten by the later controls: the retained `bundle.tar` is the final rejected wrong-path archive (`payload/scv/other.checkpoint`), preserving the same member payload bytes under that changed path. The [tmpfs receipt](../../../03_plan/release/1.0.0/completion_a11_scv_checkpoint_preparation_tmpfs_2026-12-09.sdn) records build/run and artifact hashes, resource minima and the prior link failure. This qualifies only local read-only preparation, not a restore write, owner activation, service resume or installed operator.

### SCV installation dependency and acceptance

On release source `c0fec8f16438b8bc2b6875a2e902744553349454`, SCV's
`db_checkpoint_prepare_install` and `db_checkpoint_resume_install` depend on
the SJ lease for the final expected-head comparison and journal publication.
The acquisition path in `src/lib/scv/sj_capsule.spl` treats
`dir_create(lease_path, false)` as exclusive and then writes the holder.
`src/runtime/simple_core/core_fs.spl` returns success for an existing directory
after a failed `mkdir`. The retained native competing-acquire control at source
`11df0e4bd291b6535a754b3603ddad28b28d531f` exited 106 and observed the holder
replaced on the same lease directory. A caller can therefore pass an owner or
head check while a competing caller replaces its holder. The release helper
also recursively removes the directory and acknowledges unchecked removal.

The proposed owner repair `ff1cb748450` stages a complete marker then uses
no-replace publication on a directory. That change has not landed on this
release source. Its Linux run stopped before the concurrent cases, and the
FreeBSD native and macOS bootstrap publication paths have unresolved directory
semantics. These are dependencies of a write-capable restore adapter. The
existing archive preparation remains the available read-only operation.
See the [A10 release evidence](../../../03_plan/release/1.0.0/simple_completion_evidence_delta_2026-12-09.md).

For independent SJ owner repair, the POSIX runtime already offers
`std.nogc_sync_mut.io.dir_entry_ops.directory_create_mode(path, 0o700)`.
It returns the underlying single `mkdir` result. Only zero grants creation.
The existing C oracle in `src/runtime/test/rt_core_exports_behaviour_selfcheck.c`
checks zero followed by negative `EEXIST` for the same leaf. Use of this
primitive in SJ still requires native qualification on each enabled provider.
The Windows providers currently differ. `src/runtime/runtime_core_exports.c`
uses `_wmkdir`, and the Rust runtime uses `std::fs::create_dir`. The
`_WIN32` branch at `src/runtime/runtime.c:2533` always returns
`-EINVAL` from `rt_mkdir`, including for a fresh directory. Replacing the
existing SJ acquisition globally with this wrapper would disable acquisition
for that provider. The portable SJ change depends on provider parity and
target-specific qualification.
The similarly named `dir_create_private_exclusive_v1` explicitly adopts an
existing empty directory. The generation-bearing file lock has process-local
ownership, whereas the SJ marker persists across process calls.

Acceptance for that owner repair covers competing processes on a single
private SJ root, exact holder identity, and acquisition with an empty
pre-existing lease directory. Every existing leaf must refuse acquisition.
The creator must persist and confirm its complete marker before acknowledging
ownership. A failed marker write or crash must leave the lease closed to other
claimants until its state can be recovered safely. Release must check the
owner, unlink its marker and remove only the empty directory, preserve
unexpected contents, and acknowledge its own successful removal through an
immediate successor acquisition. This is an owner proposal with an existing
C-level oracle. SJ does not yet have a passing native contention result for it.

After the owner dependency is qualified, the local operator integration must
verify a current, independently issued restoration grant for the resolved
project and destination. The archive digest, checkpoint and state revisions,
SCV signer policy, destination root, immutable page source and expected active
head all come from trusted operator inputs. A verified archive or a generic
project edit permit cannot authorize publication. The adapter must compose the
existing SCV owners in a private Git fixture:

1. Supply real immutable metadata pages matching the authenticated envelope.
   Refuse missing or modified pages, wrong scope or signer, and a stale
   expected active head. Compare the prior active descriptor and journal head
   after refusal. SCV may stage immutable content-addressed bytes while
   verifying pages.
2. Prepare at the exact expected head. Require a durable `Prepared` journal,
   the prior active head, the expected checkpoint anchor and a pending barrier
   that refuses an ordinary competing write.
3. Reopen the owner. Require current operator authorization and the exact
   retained journal head for resume. Check that a mismatched journal head
   preserves the pending journal, then resume through the existing owner.
4. Read the installed checkpoint from SCV. Compare the active generation
   head, checkpoint anchor and signed checkpoint bytes with the independent
   fixture expectations, and confirm the pending barrier clears.

## Qualified operator-authorized SCV checkpoint install and resume slice

- **Tested commit:** `a2a0e56032124ee871ff1360bfb20493093cb4bc` (`work/release/completion-a11-checkpoint-scv-install-20261209`, rebased onto `release/1.0.0` at `b1f06d042c8c35ed86a6d9c4b7383cf98fc4ff4b`).
- **Admitted Stage 2 producer:** `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`), `--threads 2 --runtime-bundle core-c-bootstrap --entry-closure --strip`.
- **Prior native cycles & root-cause fix:**
  - **Cycle 1 (`449f7524f414794f512d70c29cf3fe54be8393b9`):** build exited `0` (`1063s`, `build.log` SHA-256 `93a08b000dc9545aa22ee20af0107b18ddffc86a8deeb96e012b02fb4926d25a`); refusal checks passed (`PASS`), then fixture exited `30` on `devhub_checkpoint_prepare_install_scv_v1`.
  - **Cycle 2 (`449f7524f414` + diagnostic print):** build exited `0` (`1034s`, `build.log` SHA-256 `8d186fdbaf2ff315ae6a88dbf4709bd9f621463e2f3de078791ef29b601128b8`); fixture exited `30` (`PEAK_RSS_KIB=79204`) with `ERR_30=SCVDB_CHECKPOINT_PAGE_MISMATCH`. Root cause: `src/lib/scv/db_pages.spl` lacked `impl DbRecordPage: fn __eq__` and `impl DbPageManifest: fn __eq__`, so `build.pages[0] != page` in `src/app/scv/db/checkpoint_objects.spl` compared unimplemented struct array handles under `stage2-admitted`; additionally replaced direct `HostFinalPath` `!=` in `checkpoint_objects.spl` with `path_identity_same` and 3-tuple `!=` in `src/app/scv/db/checkpoint_store.spl` with explicit field checks.
- **Cycle 3 (`a2a0e56032124ee871ff1360bfb20493093cb4bc`, `Wave 2C Code Reviewer` `P0=0, P1=0`):**
  - Native build (`test/fixtures/devhub/checkpoint_scv_install/main.spl`): `BUILD_EXIT=0` (`1080s`), `build.log` SHA-256 `b5a015338fd7551976434f9b8c0a5e6cf735b87347e17427879c3d702ab29d7c`, probe SHA-256 `01448e7d2837426434ae06afb3accee11cb1b7b16657ff53b7dbb93ba0a03237`.
  - Executed native probe: `RUN_EXIT=0`, `PEAK_RSS_KIB=111372`, `run.log` SHA-256 `d2d6fe6c00748079ef9a9b0c595af1315f9e167d8421efe8157c4bc013f48fc6`.
  - Verified output: `PASS Read/Edit, wrong-scope/destination/signer, missing-page, channel-mismatch and stale head denied cleanly`, `PASS authorized SCV checkpoint prepare established barrier and blocked competing write`, and `PASS authorized SCV checkpoint resume cleared barrier, verified active bytes/head and enforced revocation`.
  - Receipt logs directory: `/home/yoon/dev/simple-completion-w2c-scv-install-native-20261209/cycle3` (`cycle1/` and `cycle2/` retained alongside).
- **Scope:** qualifies the operator-authorized SCV checkpoint restore adapter (`src/app/devhub/checkpoint_scv_install_v1.spl`), native structural equality repairs (`db_pages.spl`, `checkpoint_objects.spl`, `checkpoint_store.spl`), standalone native fixture, and SPipe BDD spec/manual (`test/02_integration/app/devhub/checkpoint_scv_install_spec.spl`, `doc/06_spec/02_integration/app/devhub/checkpoint_scv_install_spec.md`) from an empty clean repository on Linux x86-64. Modified `.page` corruption testing, non-empty prior active generation install tests, and hosted CLI/transport integration remain open.
