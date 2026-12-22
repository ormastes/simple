# Release 1.0.0 merged plan (SDK and GPU/media/display sessions)

22 December 2026 KST. This plan merges the two local Codex sessions running in
`/home/yoon/dev/simple` and their handover documents:

| Session | Handover | Goal |
| --- | --- | --- |
| Linux SDK (Codex rollout 2026-12-21 02:31) | `build/linux-x86_64-sdk-handover.md` (shared checkout, untracked) | Qualified Linux x86-64 GNU SDK, downloadable from Simply and installable with standalone SPM |
| GPU, media and display (Codex rollout 2026-12-20 13:17) | `doc/09_report/simple_gpgpu_media_display_handover_2026-12-22.md` (shared checkout, untracked) | Shared compute, pure-Simple codecs, display scanout, browser playback |

## Status update, 22 December 15:20 KST

This section overrides the older state below.

| Item | State |
| --- | --- |
| #19471 AAC-LC and AVC headers | Closed at the draft time limit with the required gate failing and full decoding still open. The gate failure was a stale PR merge parent, not a code finding. Continued on `work/rel100-aac-avc-headers-20261222`: 15 of 15 spec examples pass on the admitted Stage 2 `fa574743`. Scale factors, spectral data and slice decoding are still open |
| #19472 D3D12 tickets | Closed at the draft time limit with the required gate failing. Branch kept at `7db2649fdfec`. The Windows DLL and AMD adapter checks need a Windows host |
| #19495 adaptive HLS | Merged 15:16 KST at `944c9e8bc03`. The review fix `b87cab7b6d1` was never pushed and is not on release; it needs a follow-up PR |
| #19499 DASH | Open draft at `7a56814b79a`, owned by the CS and media merged plan session (`work/codex-merged-plan-20261222`). Do not start a second copy |
| #19500 NVDEC | Closed at the draft time limit with the required gate failing on stale merge parents. Branch kept at `74504143bc9a` |
| #19461 local ProRes | Closed at the draft time limit with the required gate failing. No scenario has run: the compile timed out at 129 of 829 modules. Also needs a `simple-browser` change. Branch kept at `ab240c9d5ffb` |
| SDK backports #19375, #19032 | Landed on release with #19538 |
| `d5c6a09778a` SDK link inputs | Already on release. No decision left |
| SDK assembly | Waiting for the Linux x86-64 job of run 50945219814. Main run 50893076788 failed |
| Display os#60 | Closed. Resume after the SDK is qualified |
| Local integration worktrees `rel100-merge-20261222`, `simple-os-merge-20261222` | Removed |

## Repository routing

Since the repository split, product work goes to the product's own repository.
`src/os`, `src/app/{ide,office,office_cli,browser}` and the other prefixes in
`config/check/frozen_migrated_sources.sdn` are `phase1_frozen` here.

| Repository | Owns in this plan | Integration worktree / state |
| --- | --- | --- |
| `ormastes/simple` (`release/1.0.0`) | Compiler, stdlib (`src/lib/**` media, compute, GPU bindings), runtime C (`src/runtime/spl_d3d12`), release scripts and SDK workflow | `/home/yoon/dev/rel100-merge-20261222`, branch `work/rel100-merge-20261222` (local only) |
| `ormastes/simple-os` (`main`) | EDID, Linux DRM connector/clear-mode, framebuffer layout, scanout, in-guest SDK consumption | `/home/yoon/dev/simple-os-merge-20261222`, branch `work/os-merge-20261222` (local only) |
| `ormastes/simply` (`main`) | Downloads page and pinned SPM install command | No open PR. #23 merged. Worktree `simply-linux-sdk-command` is clean and 1 commit behind its remote branch (0 ahead) |
| `ormastes/simple-browser` | Browser playback product | No open PR from these sessions. ProRes BrowserSession work is still stdlib-side in simple #19461 |
| `ormastes/simple-ide` | Astra IDE/office | No open PR from these sessions. The media session's Astra lane only wrote architecture/design docs here |

The stray copies in the shared checkout, `src/os/drivers/gpu/{edid_base,linux_drm_connector_snapshot}.spl`
and `test/01_unit/os/drivers/gpu/edid_base_spec.spl`, are older than `simple-os`
`main` (`drivers/gpu/...`). `edid_base.spl` is byte-identical there. After normalising the `os.` import prefix,
the snapshot has 0 unique lines and the spec has only a narrower import line. They are superseded and should not be ported. Do not add them here.

## Integration worktree contents (simple)

Base `origin/release/1.0.0` `ea1e5cafddd`. The shared checkout's HEAD
`f9c568b5ca2` is **not** an ancestor of the rewritten release line, so do not
build on it. Every dirty file in the shared checkout is captured by #19471 or
#19472. Its local `nogc_{async,sync}_mut/media/mod.spl` lack later upstream HLS,
ProRes and DNxHR exports, so they are stale and must not be used.

| Merged into the integration branch | Head | Result |
| --- | --- | --- |
| #19471 AAC-LC channel headers, AVC SPS/slice prefixes | `5fd2012ae498` | textually clean |
| #19472 Optional D3D12 compute tickets | `7db2649fdfec` | textually clean |

Nothing in the branch has been compiled or tested. "Clean" means only that git merged it without conflicts.

**Owned by another active session, so not merged here.** Neither handover and
neither Codex rollout mentions these PRs. All were committed on 22 December
between 03:06 and 04:05 UTC.
#19495 `15b610b64510` (adaptive HLS), #19499 `f77623e0e8b8` (DASH static),
#19500 `74504143bc9a` (NVDEC AVC), #19461 `ab240c9d5ffb` (ProRes BrowserSession),
#19505 `b26bbf084c55` (required-gate repair), #19506 (VP bug drain).
In a trial merge, #19495 conflicted with #19499/#19500 in
`nogc_sync_mut/media/mod.spl` (resolve by taking the union of DASH, PES and
adaptive exports) and in the `simple_nogc_sync_mut` version in
`carbon_lib_packs.sdn`. #19461 conflicted only in `.csm` seals. The owner should
expect to reseal and re-bump when landing them one after another.

`check-frozen-migrated-sources.shs --range origin/release/1.0.0..HEAD`:
`PASS, 15 frozen prefixes, 37 changed paths, 0 violations`.

**Host finding:** the shared checkout has no `bin/simple` symlink. The deployed
`bin/release/x86_64-unknown-linux-gnu/simple` is the bootstrap CLI, which has no
`run`, and `xxhsum` is absent. No xxh3 seal can be computed on this host until
a full CLI is deployed (`scripts/setup/setup.shs` or `deploy-gh-rc-local.shs`).

## Ordered plan

1. **Re-run the required check on #19471 and #19472.** The failure is not in
   either PR's content. `Exercise traceability enforcement on the candidate`
   exited 2 with `expected PR merge parents BASE_SHA and HEAD_SHA`: release
   advanced past the PR's base (ce02e246bc6). Update the branch, re-run, and
   follow `doc/07_guide/infra/vcs/pr_landing_timing_race.md`. Independently,
   another session's #19505 repairs two other required-gate failures on release.
2. **SDK lane (unblocks SimpleOS CI, which fails at SDK acquisition).**
   - Backport #19375 (`src/os` in the core-host-slim interpreter sources). It applies cleanly to
     release. Backport #19032 (reject missing or draft producer releases), which
     **conflicts** in `.github/workflows/sdk-release.yml`. First check whether
     release already has an equivalent guard. Both are on `main` only.
   - Wait for an admitted Linux x86-64 release compiler from CI. Main run
     50893076788 is in progress, and release run 50945219814 is pending. Then
     build `simple_build_runner`, `simple_test_runner` and `spm` from a clean
     pinned checkout. Assemble the SDK with `assemble-sdk-spk.shs`, qualify it
     with `qualify-sdk-install.shs --require-standalone-spm`, and promote it
     after owner approval. Then run Simply `daily-update.yml` and test the
     public install command.
   - Unpushed SDK work to decide on: `rel100-sdk-tls-provider`, which carries
     one local commit (`d5c6a09778a` Preserve SDK tool link inputs on failure),
     and `rel100-linux-sdk-ac0252fd753`, which has one dirty file
     (`linux_process_replace_abi_v1.spl`). That file is probably from the
     closed SPM syscall attempt #19376, but the link is unverified. Retest syscall alias lowering on a newer compiler before changing
     the ABI. `simple-linux-sdk-preflight` is #19375, which is merged, so it can
     be removed.
3. **Media and codecs (simple).** Land #19471. Coordinate the order of the
   foreign PRs (#19499, #19500, #19495, #19461) with their owning session. Then continue with AAC-LC
   scale-factor and spectral decoding and H.264 slice reconstruction and
   conformance before enabling any profile.
4. **D3D12 (simple).** Run #19472 on physical AMD Windows: DLL load, ticket
   receipt and exact readback pixels. Do this before admitting the shared
   provider or changing routing.
5. **Display (simple-os).** Land os#60 after the SDK lane gives its CI an
   attested SDK. Then verify clear guest scanout in QEMU with real firmware,
   then a connected physical monitor (board-runnable rule). All four DisplayPort
   connectors were disconnected at handover. Track SimpleOS work in the
   simple-os plan `doc/03_plan/os/display_scanout_merged_plan_2026-12-22.md`.
6. **Browser and protected playback.** Stays open until a qualified display
   and provider exist. Its product code belongs to `simple-browser`, not `src/app/browser`.

## Owner cleanup (shared checkout, not done: two Codex processes still use it)

- Stray file `"orkaround for pre-#18028 compilers#"` at the repository root (an accidental shell redirect).
- Stale (superseded) `src/os/drivers/gpu/*` and `test/01_unit/os/drivers/gpu/edid_base_spec.spl` copies.
- 21 modified files already captured by #19471 and #19472.
- `/home/yoon/dev/simple-os-gpgpu-display` dirty files are identical to os#60.

Doc fanout note: `doc/03_plan/release/1.0.0` is already far over the
10-file limit, and the fanout guard fails tree-wide (1184 directories). Move this plan
before any push if the guard is enforced for the PR.
