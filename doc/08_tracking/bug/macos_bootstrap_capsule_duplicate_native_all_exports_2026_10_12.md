# macOS bootstrap capsule duplicates native-all exports

Status: CLOSED (2026-12-19, live macOS aarch64 Stage-2 capsule build & strict link verified on release/1.0.0 @ 63717d4f4a7).

Native run 38153526327, head 2ee1f60e7830734295b6af6e49bf953353363913, job 114511703674 compiled all 1237 Stage2 modules, then ld64.lld rejected seven duplicate exports. The admitted Rust native-all archive and bootstrap mutex core-C capsule both defined rt_simple_abi_version, rt_simple_abi_version_deferred, rt_file_sync, rt_file_create_excl, and rt_mem_snapshot_open/record/close. The retained artifact provides the actual linker diagnostics.

The bootstrap supplement now inspects the exact selected native-all archive and keeps its existing exports authoritative. Canonical archive symbol handling preserves Mach-O underscore semantics. Inspection failure propagates; duplicate requested native providers fail closed. Missing native providers remain requested from core-C and the existing projection still requires exactly one root definition. Core-C-only runtime construction is unchanged.

Validation: four extracted production-policy Rust tests passed (mixed ownership, absent native exports, duplicate provider rejection, non-runtime dependency exclusion). A separate Linux-executed macOS-cfg test passed Mach-O underscore canonicalization. These are policy tests, not native macOS link or bootstrap qualification. The third focused cycle additionally passed an extracted-production archive projection and strict native Linux link/run using two real synthetic provider archives: seven overlaps, cross-provider calls, mixed and core-only lanes, and actual unreadable-archive/duplicate-provider/missing-root rejection. Explicit overlap retention roots alone extracted the native owner; no unrelated native anchor or whole-archive option was used. The harness uses direct LLVM23 tool adapters. No full compiler package was rebuilt, and native macOS requalification is still pending. A prior capsule-first/no-retention fixture failed and is preserved as evidence of weak fallback extraction risk. Linux bootstrap now roots actual native-owned requested exports before adding the selected native archive.

Evidence: /mnt/c/Temp/simple-macos-latest-failure-20261012/artifact; ownership-policy-tests.rs; ownership-policy-tests-macho-cfg.rs.

**Revalidated 2026-11-02: still plausible because source repair; native macOS requalification pending; no merged fix commit with a passing regression is cited in this doc.**

## Live macOS Qualification (2026-12-19)

- Baseline: `release/1.0.0` @ `63717d4f4a7fbf4e5c55d15709858306079dbc77` on `aarch64-apple-darwin`
- `stage2-native-build.log`: `1849 compiled, 0 cached, 0 failed`, `Linked: .../stage2/aarch64-apple-darwin/simple (245435 KB)` with zero duplicate `native-all` exports.
- Admitted Stage-2 binary `candidate_sha256=bff9d06a65e0e282cc976de977a9bdb4d1e5a18010c8a503760ebe238b7406ec`, `capsule_receipt_sha256=c650d4219c1a67f75752873a2f9c03bc54c7dc308825a6ee44d90f08b537a080`, `stage2-sanity PASS`.
