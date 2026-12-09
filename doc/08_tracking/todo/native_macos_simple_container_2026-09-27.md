# Native macOS Simple Container qualification

Status: open, P1. The user selected macOS programs running directly on the
Mac host, with shared Simple Container logic and no VM. SimpleOS programs run
through the SimpleOS kernel provider on SimpleOS.

Implement the [native Mac plan](../../03_plan/agent_tasks/native_macos_simple_container.md)
and meet [REQ-NMC-001–005](../../02_requirements/feature/native_macos_simple_container.md).
The shared host admission and SDN source now recognizes `native-sandbox`, but
the Mac signed helper/provider and live sandbox/exit/cleanup evidence are
missing. The earlier QEMU/HVF preflight is not evidence for this TODO.

2026-09-28 Simple implementation: the Mac leaf now has a bounded Mach-O
format preflight and a request gate in
`src/lib/nogc_async_mut/container/providers/macos/`. It reuses
`RuntimeIdentityV1` and `RuntimeOperationV1`, rejects cross-OS/VM requests and
forged lifecycle state, and keeps even a valid-format request blocked until a
signed independent sandbox owner exists. The focused `.spl` unit specs are
written but unrun under this session's verification cap. This is admission
work, not a native container launch or completed Mac provider.

Mac host check (2026-09-27): macOS 26.5 has `/usr/bin/clang`, `codesign`, and
`security`; `security find-identity -v -p codesigning` reports zero valid
identities. An ad-hoc signature can support a local App Sandbox prototype,
but this host has no distribution identity for a signed release helper.
No native lifecycle provider, helper entitlements, or live App Sandbox
qualification exists in this checkout. Complete those pieces on this Mac
before calling the Mac implementation done.

2026-09-28 probe: an ad-hoc signed App Sandbox CLI and a signed `.app` fixture
both verified their signatures but exited with SIGABRT before `main` in this
restricted Codex host session. An unsandboxed control reached `main` and read
its test files. The probe establishes an environment/launch blocker here; it
does not prove that App Sandbox denied a file or that the Mac route works.
Repeat on an unrestricted Mac login, record actual sandbox state and the
host-sentinel/workspace checks, then test nonzero exit and cleanup.
The exact commands and results are in the
[Mac preflight report](../../09_report/native_macos_simple_container_preflight_2026-09-28.md).
The [replay script](../../../scripts/check/check-native-macos-simple-container-sandbox.shs)
is a host preflight only; it cannot mark this TODO complete.

The existing Process Observation V4 owner provides pinned execution, deadlines,
and bounded output on supported hosts, but reports unavailable on macOS and
does not advertise exact descendant containment.
Before admitting untrusted work, establish a real no-detach/no-child authority
and run the detaching-child cleanup case. Keep launch unavailable for that
class until the authority and live evidence exist.

Other-host follow-up is already tracked in TODO 348 (Linux rootless), TODO 353
(Windows Server HCS), and TODO 354 (FreeBSD jail). Each requires its own live
host fixture and exit/destroy/isolation evidence; Mac results do not qualify
those providers.

Do not mark complete from a process launch alone. Confirm the actual App
Sandbox boundary, exact process exit, prohibited host-sentinel access,
identity-bound cancellation, and fresh cleanup. The SimpleOS kernel path has
its separate authenticated-loader bug 355.

2026-09-28 authenticated worker ingress: `worker_protocol_v1.spl` in the Mac
provider directory now implements a bounded byte frame, HMAC-SHA256 binding
of the complete attempt identity and fresh session nonce, strict sequences,
one submit/cancel, and channel close. Focused unit specs include an independent
HMAC known vector and replay, cross-attempt, mutation and size rejection cases;
they remain unrun under this logical session's verification cap. This is a
reusable ingress component, not an executable worker or launch provider.
An accepted request authenticates only possession of the provisioned key.
The transport must bound reads before allocating the full frame; the service
must retain one session and provision fresh secret/nonce values through an
OS-authenticated channel. Closing the channel does not prove process cleanup.

Native integration remains blocked by missing Simple bindings for independent
XPC/app service launch, audit-token/code-signing peer validation and secure
session provisioning. The existing Unix socket and parent-result frame
surfaces do not supply those Mac authorities. Process Observation V4's native
capability function returns unavailable/ENOTSUP outside Linux, and the browser
sandbox spawn implementation is also Linux-only. Generic process spawning
cannot replace the required pinned identity, independent sandbox, or
no-detach/no-child authority. Implement these native owners and live evidence
before connecting ingress acceptance to any container lifecycle transition.

2026-09-28 native bundle generator: `src/app/macos_xpc_bundle/` now stages a
macOS `.app` with an embedded `.xpc` service from two supplied native
executables. It writes the required metadata and independent service sandbox
entitlement, signs the nested service before the host app, and verifies both.
Explicit `-` ad-hoc signing supports local development without a certificate.
The generator and its focused Simple specs are unrun under this session's
verification cap. A separate host-only signing experiment using copies of
`/usr/bin/true` confirmed that this Mac accepts the same ad-hoc hardened-runtime
nested signing and strict verification order; it did not launch an XPC service.
Build the real Simple XPC client and `xpc_main` service, then connect and test
them on an authorized unrestricted Mac. Supplied executables must be
self-contained; the generator does not bundle non-system dynamic libraries or
resources. This generator alone does not complete
the native container provider.

## 2026-11-13 verification on Linux aarch64 (no Mac available)

Host: Linux aarch64 (`Linux 6.17.0-1032-nvidia`), release/1.0.0 at
`517f20ae777`. Binary: Rust seed built from that head. Per
`.claude/rules/bootstrap.md` seed verdicts are **seed-diagnostic**, not
self-hosted qualification; the sys_test plan still requires the self-hosted
runtime. Every run was capped (`systemd-run --user --scope -p MemoryMax=16G
timeout 900`) and run serially. This section supersedes the "unrun" notes
above for the specs listed.

### (a) Host-independent: ran here

| Item | Spec | Result |
|---|---|---|
| Mach-O format preflight (REQ-NMC-001 part) | `test/01_unit/lib/nogc_async_mut/container/providers/macos/executable_preflight_v1_spec.spl` | 15/15 pass |
| Authenticated worker ingress (HMAC, replay, size) | `.../providers/macos/worker_protocol_v1_spec.spl` | 10/10 pass |
| Provider admission/provision/framing, fail-closed lifecycle | `.../providers/macos/native_sandbox_provider_v1_spec.spl` | 9/9 pass |
| XPC `.app` bundle generator (staging, plist, sign order, as spec mocks it) | `test/01_unit/app/macos_xpc_bundle/generator_spec.spl` | 8/8 pass |
| Host capability contract incl. `native-sandbox` (REQ-NMC-005 part) | `test/01_unit/lib/common/contracts/container/host_capability_v1_spec.spl` | 14/14 pass |
| Host capability SDN source | `test/01_unit/lib/common/contracts/container/host_capability_sdn_v1_spec.spl` | 6/6 pass |
| Superseded VM-route host preflight, faked `uname`/QEMU | `test/00_unit/scripts/macos_simpleos_container_host_spec.shs` | PASS (contract only) |
| Superseded VM-route guest dispatcher rejection paths | `test/01_unit/os/services/container/macos_simpleos_guest_dispatch_v1_spec.spl` | 2/3 pass; 3rd blocked (see toolchain row) |

### Bugs found and fixed here (red -> green on the seed)

1. **`ContainerWorld.image_digest_of` never existed.**
   `src/os/services/container/container_runtime.spl:79` calls it on every
   `start_into_scheduler`, but `container_manager.spl` never defined it
   (`git log -S'fn image_digest_of' --all` is empty). Every SimpleOS container
   launch, including the Mac guest dispatcher's, failed with
   `method image_digest_of not found`. Fixed by adding the accessor over the
   create-time RO base digest (`images[idx].base_digest`, which GC keeps).
   Red: `container_runtime_spec` 2/5, guest dispatch 2/3, both on that error.
   Green: `container_runtime_spec` 4/5, and the error is gone in both.
2. **Spec ELF fixtures violated PT_LOAD congruence.** The fixtures in
   `container_runtime_spec.spl` and `macos_simpleos_guest_dispatch_v1_spec.spl`
   placed `p_offset=0x80` at `p_vaddr=0x400000` with `p_align=0x1000`. The
   loader (`elf_loader.spl:355`, hardened in `c6cd52b5574`) correctly rejects
   this (`ELF PT_LOAD alignment is invalid` -> `-8`). Fixed in the fixtures
   (`p_vaddr`/`e_entry` = `0x400080`); the loader is unchanged.

### Toolchain-blocked (neither PASS nor Mac-blocked)

The remaining live-launch cases (`container_runtime_spec` "marks running only
after a hash-bound policy creates a live task", guest dispatch "publishes only
the matching scheduler-observed task exit") now fail with `-13` from the
managed launch seam. `test/01_unit/os/kernel/loader/managed_workload_launch_spec.spl`
fails the same way on the same seed (3/5, `expected -13 to be greater than 0`),
so this is the seed defect already tracked by bug 355
(`simpleos_managed_container_launch_authority_mismatch_2026-09-27.md` and its
two seed blockers), not a container defect. Re-run on the self-hosted binary.

### (b) Needs a real Mac: still BLOCKED (not PASS, not skipped)

| Item | Why |
|---|---|
| REQ-NMC-002 signed helper launches pinned program; changed signature fails | `codesign`, App Sandbox entitlements |
| REQ-NMC-003 live nonzero exit, host sentinel denied, cancel/timeout, detaching child | App Sandbox, launchd/XPC |
| XPC client + `xpc_main` service connect | XPC / `launchd` |
| Audit-token / code-signing peer validation; OS-authenticated key provisioning | Security.framework, XPC |
| Process Observation V4 native capability on macOS | returns unavailable outside Linux |
| Generator output actually signs and verifies (`codesign --verify --strict`) | `codesign` |

Missing host: an unrestricted macOS login (Apple Silicon, ad-hoc signing is
enough for local qualification; zero distribution identities was the last
recorded state). Resume, from the repo root on that Mac:

```bash
printf 'host-secret\n' > /tmp/simple-host-sentinel
sh scripts/check/check-native-macos-simple-container-sandbox.shs /tmp/simple-host-sentinel
bin/simple test test/01_unit/lib/nogc_async_mut/container/providers/macos/
bin/simple test test/01_unit/app/macos_xpc_bundle/generator_spec.spl
```

Expected artifacts: the script's `signed CLI status:` and signed `.app`
status lines showing the probe reached `main` with the App Sandbox active and
the sentinel read **denied** (exit 0 from the script); the three provider
specs and the generator spec green on the self-hosted `bin/simple`; then the
first real REQ-NMC-002/003 receipts once the XPC client/service exist.

## 2026-12-09 Apple Silicon (M4) macOS 26.5 Native Live Verification (TODO 362 PASS)

- **Host:** `Darwin Yoons-MacBook-Air.local 25.5.0 Darwin Kernel Version 25.5.0: Mon Apr 27 20:41:26 PDT 2026; root:xnu-12377.121.6~2/RELEASE_ARM64_T8132 arm64`, `macOS 26.5` (`25F71`), Apple M4 (`aarch64-apple-darwin`).
- **Staged native Mach-O artifacts (`build/bootstrap/macos-sandbox-package/`, core-c-bootstrap):**
  - `macos_sandbox_worker`: `8185840faf0a5ac2e66e7de24abb6ad8178ca27bb526867d276e3042412bcbef`
  - `macos_sandbox_host`: `a9f71c25acec9d5ca47ccd359c707f0a62795fbb038b6e631e148ff0ddf13039`
  - `simple_orchestrator`: `cc470d39b519094902b0cdcae74f27d879e0fcefdc5370f753d7cebb4d3e0d42`
  - `tmp/sosix_darwin_sandbox_v1_selfcheck`: `d71415befc8d0d88dff168d431bb2171aa0495310c2a5c79eafa67628b106c95` (`23/23` SOSIX Seatbelt canaries -> `SEATBELT_QUALIFIED_V1`)
- **Pre-verified specs on host:** `executable_preflight_v1_spec.spl` (15/15), `native_sandbox_provider_v1_spec.spl` (12/12), `macos_xpc_bundle/generator_spec.spl` (9/9), `seatbelt_capabilities_v1_spec.spl` (11/11), `darwin_sandbox_v1_spec.spl` (5/5), `macos_seatbelt_session_v1_spec.spl` (3/3), `check-native-macos-simple-container-sandbox.shs` (exit 0).
- **Live native verification (`tmp/w2_darwin_live_verify_bin`, sha256 `49154ca306c61eda1b3c8f6837bd3f07664cd6677c366cb3d0cfc3702c895878`, `1m9s`, `FAILURES=0`):**
  - `SECTION_1_C_23_CANARY_LEAF: PASS`
  - `SECTION_2_PROTOCOL_PROFILE_PROVIDER: PASS`
  - `SECTION_3_N3_SEATBELT_LIVE: PASS`
  - `SECTION_4_APPSANDBOX_CROSS_HOST: PASS`: `generate_macos_appsandbox_bundle` + `verify_macos_appsandbox_bundle` + Mach-O `__TEXT` byte-`4096` tamper rejection; `macos_sandbox_host --ipc-client` `DarwinKernelObservedPeer` + HMAC round-trip (`IPC_CLIENT_STATUS=OK`) and `--ipc-serve` cross-UID policy enforcement (`HOST_ERR:accept:local_unix_invalid_argument_or_path_policy`, consistent with single-UID host `local_unix_v1_selfcheck` `separate-UID accept NOT_RUN`); `MacOsNativeSandboxProviderV1.execute_signed_app_sandbox_v1` (`SANDBOX_ACTIVE=1`, `SENTINEL_STATUS=DENIED`, `WORKSPACE_STATUS=OK`, exit `37`, timeout `macos-native-workload-timeout`); `sosix_app_sandbox_run_v1` (exit `37`, timeout `app-sandbox-timeout`, zero `~/Library/Containers/org.simple.appsandbox.*/Data` residue).
  - `SECTION_5_CARET_SEATBELT_LIVE: PASS` (TODO 1097)
  - `SECTION_6_ORCH_AGY: PASS` (TODOs 1095, 888 with `simple_orchestrator` + `agy`)
- **Defects resolved during live macOS qualification:**
  - `executable_preflight_v1._mac_u32`: replaced `BinaryReader.read_u32` + `.to_i64()` (which miscompiled to `_rt_interp_cstr`) with bounds-checked little-endian `i64` shifts.
  - `darwin_appsandbox_owner_v1.darwin_appsandbox_cleanup_container_v1`: remove `Data/` before `container_root` and treat SIP-locked `.com.apple.containermanagerd.metadata.plist`-only stubs on macOS 26.5 (`EPERM`) as clean once `Data/` and all other entries are removed.
  - `worker_main.spl` / `darwin_appsandbox_owner_v1.spl`: use `process_run_bounded` instead of `process_run_bounded_bytes` for workload child launches so timeout markers reach `process_bounded_timed_out`.
  - Note on `TODO 971`: superseded by `TODO 362` native App Sandbox qualification.
  - Standalone ABI & Darwin archive verification (`tmp/w2_abi_verify_bin`, sha256 `38a097026e4cf76f96e215be014bcdbbdf9b96a51dece69b1dbd96317bc8b1e7`): `ASYNC_ABI_CHECKS PASS`, `rt_package_host_evidence=aarch64-apple-darwin|aarch64|-|-`, `PLATFORM_ARCHIVE_SELECTION PASS`, `W2_ABI_VERIFY: PASS`.
