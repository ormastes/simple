# Native Qualification Evidence — Spy Sessions, LLVM-Independent Sanitizers, Dynloadable SKLEE & Highly-Dynloadable Codegen (Tracks 0–3)

- **Date:** 2026-12-11
- **Target Branch Base:** `release/1.0.0`
- **Host / Triple:** Linux (`x86_64-unknown-linux-gnu`)
- **Stage-2 Compiler Capsule:** `simple-completion-m0-build-attempt6/phase2-runtime-capsules/11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464/simple` (`--backend cranelift --runtime-bundle core-c-bootstrap`)
- **Plan Reference:** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](../../../03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md)

## 0. Re-verification at the landed tree (landing session, 2026-12-11)

Sections 1–5 below were recorded by the implementing session at the first
implementation's tip (`c2e38289b47`). The landing review then restored the
cooperative sanitizer facades, converted `nil` to `None`, and squashed history
(see the handover § 2), so **the digests and module counts in § 1 no longer
describe the landed tree**. The binaries were rebuilt from the landed tree with
the same capsule and flags (`native-build --entry <file> --entry-closure
--backend cranelift --runtime-bundle core-c-bootstrap`), one isolated
`XDG_CACHE_HOME` per build.

| Binary | SHA-256 at the landed tree | `ldd` |
|---|---|---|
| `simple_spy` | `a3d2c954aceed8cd4de3ecf97071ae38f0ef8a8b9b0f288f0a75b1e7f7cd7a75` | `linux-vdso.so.1`, `libc.so.6`, `ld-linux-x86-64.so.2` |
| `spy_native_qual_probe` | `157e00cabf53a0eb4779ed0b093a16ddbab60beb787b270b37b327ba9300e7b8` | same |
| `spy_codegen_x86_probe` | `35043c41d0dc630e88a768cfb92864cbb5034eda6b029bf0ad16cff2f358e9e5` | same |

Observed, run from the repository root:

- `spy_native_qual_probe`: exit 0, `SPY_SAN_NATIVE_QUAL_PROBE: PASS`,
  `VM_RSS_SOAK_AUDIT: warm_kb=9400 end_kb=10032 delta_kb=632`,
  `CODEGEN_AB_BA_PARITY_30: base_med_us=9 cand_med_us=10`, 12 of 12
  `mirror=current`. `--deliberate-red`: exit 1.
  The first run at the landed tree exited 1 with eight `MIRROR != current
  (stale)` rows, because the `None` conversion changed eight spec sources; the
  mirrors' source hashes were re-bound (the manual text does not quote the
  changed tokens) and the run above is the re-run.
- `spy_codegen_x86_probe`: exit 0, `CODEGEN_X86_NATIVE_PROBE: PASS`,
  `X86_ENCODE_PARITY_30: base_med_us=1607 cand_med_us=1601`,
  `X86_CODEGEN_VMRSS_SOAK: warm_kb=22308 end_kb=22356 delta_kb=48`.
- `simple_spy`: 29 invocations (`capabilities`, `enable`, `status`, `sklee run`
  with and without `--post-bound 11`, `demo-joint`, `findings`, `disable`, in
  SDN / JSON / TUI formats, plus the usage-error paths) produce **byte-identical
  output and exit codes** on the binary built from the first implementation's
  tip and on the binary built from the landed tree. `sklee replay` was not
  re-run (no witness file was written in the working directory used).


**After merging `origin/release/1.0.0` @ `17256b3ca7c`** (the tree this PR
lands) the three binaries were rebuilt and re-run once more:

| Binary | SHA-256 at the merged tree | Result |
|---|---|---|
| `simple_spy` | `8723c56d96d69540fb42629ba05d2490bd99af891c4a63fcd279c893efb3f80a` | `capabilities` exit 0, output identical to the pre-merge build |
| `spy_native_qual_probe` | `157e00cabf53a0eb4779ed0b093a16ddbab60beb787b270b37b327ba9300e7b8` (unchanged) | exit 0, `PASS`, `delta_kb=656`, AB/BA `6` vs `7` us; `--deliberate-red` exit 1 |
| `spy_codegen_x86_probe` | `0bf08dca6ffcfe66ce1737f9dbd584af71f7df6c324ff89a26ac7cd19ceeab61` | exit 0, `PASS`, encode parity `1176` vs `1211` us, `delta_kb=48` |

What this does and does not show:

- The probes exercise the new engines, the lease, the UBSan fixes and the CLI
  natively. They pass at the landed tree.
- **No SSpec `it` block was executed on this host**, for the 12 new specs or
  for the 18 pre-existing sanitizer / `mem_tracker` specs: `bin/simple` is a
  dangling symlink and no seed is built. The `scan=100 gate=100` figures are
  documentation-shape scores from `app.sspec_maintain`.
- The `expected_generation: 1` / `observed_generation: 2` figures in § 4 come
  from `sklee_analyze_pool_fixture_v1`, which returns a fixed witness. They are
  fixture constants, not analysis output.
- Two concurrent `native-build` runs sharing `~/.cache/simple` failed each
  other here (`E-UNIT-TLDR-PROVIDER-METADATA`, spurious `unproven-call-origin`
  ICEs in modules outside this change); the isolated-cache builds above did
  not.


## 0b. Follow-up verification (WP-1A inversion and executed specs, 2026-12-11)

Spec runner: `src/compiler_rust/target/bootstrap/simple test <spec> --no-session-daemon`
(Rust seed, interpreter mode; the pure-Simple CLI is not deployed here, so this
is seed-attributed evidence). Verdicts are the per-file `SPEC FILE VERDICT`
lines.

| Set | Before the follow-up (tree of #16046) | After |
|---|---|---|
| 17 legacy cooperative sanitizer / `mem_tracker` specs | 17 pass | 17 pass (after the pack inversion) |
| 12 lane specs | 5 pass; 2 do not parse; 5 fail | 10 pass in full; 2 have one blocked scenario each |
| `asan_reuse_and_bounds_spec.spl` (new) | 0 of 2 (run against the unfixed ASan) | 2 of 2 |
| `resource_interp_drop_spec.spl` (constructs `MirInterpreter`) | — | 3 of 3 |
| `sync_facade_forwarding_spec.spl` (new; cooperative API through `std.nogc_sync_mut.*`) | — | 2 of 2 |
| Interpreter-owner scenario in `spy_interp_and_loader_switch_spec.spl` (new) | 3 of 4 with the module argument sabotaged back to `""` | 4 of 4 |

Seed identity for every spec run above: sha256 `d99f98ab558214aa45ff744ea7b945db997c91c5e7de6ebf788c93d21c133bab`, 75,265,608 bytes, mtime 2026-12-11 14:59:52.

The two blocked scenarios need `spl_memtrack_*` externs the seed interpreter
does not register; see the bug doc named in the handover § 3.

Native, same capsule and flags as § 0, one `XDG_CACHE_HOME` per build, at the tree merged with `release/1.0.0`:

| Binary | SHA-256 | Result |
|---|---|---|
| `simple_spy` | `767a73f097f84a34ddcba4e9ba340d27d83e59c0603c66c3787761ed44da9f91` | `capabilities`, `demo-joint`, `sklee run` exit 0; `finding_status: "confirmed_defect"` |
| `spy_native_qual_probe` | `ebd73e0bae1e9cf06822aed0c00430c43b04e481c0971421042282d69cb35106` | exit 0, `PASS`, `delta_kb=624`, AB/BA `6` vs `7` us, 12 of 12 `gate=100 mirror=current`; `--deliberate-red` exit 1 |
| `spy_codegen_x86_probe` | `96608200872449c4083793fb67cbc1e5d92cae66c8bf2eff7f499a1650e49070` | exit 0, `PASS` |

| `stage4_mem_tracker_parse_contract` (imports the sync-tier path) | `7ce35eeb1b4162f96e518de905098d017df68e24c54b9dbf8c6ce4ad2e5c4db0` | exit 30 (its success code); the same entry built from `release/1.0.0` before this change exits 71 |
| sync-tier facade entry (`san_enable_all`, ASan, `MemLeakEntry` via `std.nogc_sync_mut.*`) | `5e19b5bf36106690e7b8e557b18edb7a8ad22154b0d0e240cbccd2ee3049d83b` | exit 0 |

The probe passing natively covers the struct-to-class changes, the lease flow
and the inverted packs under Cranelift.
The probe gained `lsan_disable_keeps_manual_default_lease` (lease count 2 with
LSan on, 1 after `lsan_disable`), which the shared-lease implementation would
fail. `demo-joint`, `findings` and `sklee run` print byte-identical output on
the first implementation's binary and on this one, so the derived fixture
witness equals the constants it replaced.


## 0c. Closeout (tracker externs in the seed interpreter, generated manuals)

- A seed built from this tree (`cargo build --release --bin simple`, sha256
  `508e888f1f606086ac110f86ea16d6b59f610bf3d7ddb907382a1c98f94a44d6`,
  75,458,736 bytes) registers the `spl_memtrack_*` externs. With it, all 32
  specs listed in § 0b pass in full, including the two tracker-lease scenarios
  that the earlier seed could not run (`sanitizer_facade_lease_spec.spl` and
  `spy_broker_and_evidence_recovery_spec.spl`: 2 of 3 → 3 of 3 each), and
  `stage4_mem_tracker_parse_contract.spl` exits 30.
- The 14 lane manuals are `spipe-docgen` output (0 stubs each) plus a
  provenance line. The scorer reports SCAN 100 for all 14, and
  `spy_native_qual_probe` (binary from § 0b) run against this tree reports 12
  of 12 `gate=100 mirror=current` and exits 0.
- Gates on the closeout commit: rewind, text encoding, conflict markers, tree
  size, private-import, primitive-api-added, nil-outside-unsafe-added,
  text-len, carbon versions, lib unit graph, runtime-API regression, Rust
  duplicate re-export, interpreter extern registry gap, raw-SFFI ratchet,
  bug-close-evidence — PASS. `check-seed-extern-registry.shs` is red on the
  release line independently of this change (248 unregistered, 40 stale; none
  of them `spl_memtrack_*`).

## 1. Compiled Native Binaries & Dependency Isolation (LLVM / Clang / Z3 Absent)

Every compiled binary linked strictly against standard Linux `libc.so.6` (`linux-vdso.so.1` + `/lib64/ld-linux-x86-64.so.2`), with zero static or dynamic links to LLVM, Clang, compiler-rt sanitizer runtimes, libunwind, or Z3.

| Binary | Entrypoint | Modules | SHA-256 Digest | `ldd` Libraries |
|---|---|---:|---|---|
| `simple_spy` CLI | `src/app/spy/main.spl` | 135 | `b38246b745ca307fd0f0cbcbe027fb808a142588613b13227b269b492bd314cd` | `linux-vdso.so.1`, `libc.so.6`, `ld-linux-x86-64.so.2` |
| `spy_native_qual_probe` | `test/fixtures/spy/native_qual_probe/main.spl` | 197 | `ac5b0cc9ef7e974f2a48e6a237e099f228375acc7962209cf2dcefad3712cf49` | `linux-vdso.so.1`, `libc.so.6`, `ld-linux-x86-64.so.2` |
| `spy_codegen_x86_probe` | `test/fixtures/spy/codegen_x86_probe/main.spl` | 204 | `62a31402d81902c2dbad9b8f33c15f3d91a32b376c443d89c62ed1ff68b6ba68` | `linux-vdso.so.1`, `libc.so.6`, `ld-linux-x86-64.so.2` |

## 2. Full-Stack Native Qualification Probe (`spy_native_qual_probe`)

### Green Run (`EXIT=0`) and Red Non-Vacuity Check (`--deliberate-red`, `EXIT=1`)

```text
VM_RSS_SOAK_AUDIT: warm_kb=9340 end_kb=9972 delta_kb=632
CODEGEN_AB_BA_PARITY_30: base_med_us=9 cand_med_us=10
SSPEC test/01_unit/lib/rt_base/checked_ops_arith_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/01_unit/lib/trace/sanitizer_profile_strict_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/01_unit/lib/sanitizer/msan_tsan_lsan_engines_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/01_unit/compiler/frontend/sanitize_attribute_tag_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/02_integration/compiler/interp/spy_interp_and_loader_switch_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/02_integration/app/spy/spy_broker_and_evidence_recovery_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/03_system/app/spy/feature/spy_joint_pool_and_gather_e2e_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/01_unit/lib/trace/sklee_scalar_and_profile_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/02_integration/app/spy/sklee_dynload_pool_and_replay_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/01_unit/compiler/backend/highly_dynloadable_codegen_policy_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SSPEC test/02_integration/compiler/backend/checked_native_simd_and_gpu_kernel_spec.spl: scan=100 gate=100 blockers=0 mirror=current
SPY_SAN_NATIVE_QUAL_PROBE: PASS (Tracks 0-3 + Joint 1 & 2 + zero-leak VmRSS + 30-pair AB/BA + 12 SPipe GATE>=95/SCAN>=95 verified)

--deliberate-red:
DELIBERATE_RED: stale_check_ok=false payload_exposed=false (exiting 1 as required)
```

- Verified runtime behaviors in native compiled machine code:
  - Track 0 & 1: `I64_MIN/-1` checked traps, `ubsan_div_i64` / `ubsan_shl_i64` fixes, `strict_v1` profile parsing, refcounted `TrackerConsumerLeaseV1` across 1,000 leases, `san_enable_all` including LSan, MSan 2-plane 4 KiB memmove & negative FFI short-read handling, TSan FastTrack shared-reader race detection across tasks 1–3, LSan mark-queue overflow downgrade, `@sanitize` / `@no_sanitize` / `@sklee` tag rules, selective interpreter `CheckedTreeWalk` vs sibling `ExecIR`, Joint Fixture 1 (`gen=1/val=17 -> gen=2/val=41`, zero payload exposure on stale handle), and Joint Fixture 2 (`[0, 1, 2, 4]` across 16 masks = 8 pass / 8 fail).
  - Track 2: Lazy `SpySkleeDynRegistryV1` (`load_count == 0` until invoked), `simple.spy/sklee-v1` strict SDN parsing, `bucket_boundary(x)` (`0x09 -> 11` for `post.ret_le_10`, `0` findings for `post.ret_le_11`), `QF_BV` SMT-LIB2 emission, exhaustive 256-value `u8` equivalence, 8/16/32/64-bit semantics, hash-consed expression arena collision non-merging, `(worker_id, query_id)` cache pinning, atomic `SKLW` witness persistence + replay classification, `MissingSolver` disclosure, and 1,000-cycle zero-leak dynload soak.
  - Track 3: Host-default `native` AOT `HostDefaultStaticResident` vs cross-ISA/GPU/source/heavy (`llvm`, `cranelift`, `cuda`, `wasm`, `aarch64`) `DynloadRequired`, static/dynamic ABI parity, epoch-invariant cache keys, 3-reg cycle swap, x86-64 SysV 8-arg + hidden `sret`, masked `u32` RVV tail safety, worked `u32` odd+1 GPU kernel (`[99, 2, 0, 99, 6]` + `131,073`-element `513`-workgroup resident zero-transfer & cancel pin), and 1,000-cycle zero-leak codegen soak (`VmRSS` delta `+632 kB <= 1,024 kB`).

## 3. Native x86-64 Codegen Probe (`spy_codegen_x86_probe`)

```text
X86_ENCODE_PARITY_30: base_med_us=1602 cand_med_us=1615
X86_CODEGEN_VMRSS_SOAK: warm_kb=22308 end_kb=22356 delta_kb=48
CODEGEN_X86_NATIVE_PROBE: PASS (host-static/dynload policy + MachVerify + byte-identical x86-64 encode + 30-pair speed + VmRSS plateau verified)
```

- Verified:
  - Static host-default native AOT admission vs strict-dynload rejection of un-plugged `llvm` and admission of attested `/opt/simple/plugins/cuda.so` (`DynloadRequired`).
  - Rejection of 1-byte `0xc3` `compile_native_stub` ELF64 objects.
  - Post-regalloc `MachFunction` verification (`verify_mach_function_post_regalloc_v1`) rejecting `CMP..Jcc` flag clobbers, unallocated virtual registers, and unspilled caller-saved registers across `CALL`.
  - Byte-identical unprepared x86-64 machine code via `encode_module` (`verify_unprepared_trace_off_byte_identical_v1`), 30-pair AB/BA encode throughput parity (`1602 us` vs `1615 us`), and 500-cycle `transient_scope_begin` / `transient_scope_end` `encode_x86_64_with_origin_map_v1` + half-open PC lookup (`Resolved` at `0x400000 + len0` -> `sibling_sample`, `UnmappedEndExclusive` at `0x400000 + len0 + len1`) with `VmRSS` delta `+48 kB`.

## 4. `simple_spy` Native CLI Qualification Matrix

- `simple_spy capabilities`: `sklee_residency: "dynloadable_on_demand"`, `sklee_entry_symbol: "simple_spy_analysis_plugin_v1"`, `codegen_host_default: "host_default_static_resident"`, `codegen_selected_provider: "native"`, `codegen_selected_residency: "host_default_static_resident"`.
- `simple_spy capabilities --codegen-provider cuda --target cuda-ptx`: `codegen_selected_residency: "dynload_required"`.
- `simple_spy capabilities --format=json`: emitted valid structured JSON matching capabilities fields.
- `simple_spy enable`: `ok: true`, `map_epoch: 2`, `activation_epoch: 1`, `runtime_epoch: 1`, `coverage_status: "complete"`.
- `simple_spy status --format=tui`: rendered ASCII box status view with `active: "true"`, `activation_epoch: 1`.
- `simple_spy sklee run --profile bucket-small.sdn`: `analysis_id: "an-bucket-small-10"`, `residency: "dynloadable_on_demand"`, `finding_status: "candidate"`, `exploration_status: "complete_within_domain"`, `finding_count: 1`, `branch_arms_visited: 2`, `runtime_epoch: null`, wrote atomic `witnesses/0001.sklw`.
- `simple_spy sklee run --profile bucket-small.sdn --post-bound 11`: `finding_status: "none_observed"`, `exploration_status: "complete_within_domain"`, `finding_count: 0`, `branch_arms_visited: 2`.
- `simple_spy sklee replay witnesses/0001.sklw --engine mir`: `finding_status: "interpreter_reproduced"`, `expected_property: "post.ret_le_10"`, `observed_return: 11`, `runtime_epoch: 1`.
- `simple_spy demo-joint`: `pool_stale_caught: true`, `pool_valid_ok: true`, `gather_pass_masks: 8`, `gather_fail_masks: 8`, `cross_track_complete: true`, `finding_status: "confirmed_defect"`, wrote `run.spy.idx.sdn`.
- `simple_spy findings`: decoded 3 binary `SPYE` frames (`finding_count: 2`, `terminal_seen: true`, `expected_generation: 1`, `observed_generation: 2`, `payload_exposed: false`).
- `simple_spy disable`: `execution_status: "completed"`.

## 5. Static & Ratchet Audits

- `find doc/06_spec -name '*_spec.spl' | wc -l` -> `0`
- `sh scripts/check/check-lib-unit-graph.shs` -> `PASS — 9436 file(s), 25152 import line(s) checked ... 0 new, 0 stale, 0 unmapped`
- `sh scripts/audit/direct-env-runtime-guard.shs --working` -> `STATUS: PASS`
- `sh scripts/audit/compiler-sync-io-audit.shs --check` -> `PASS — 5 pure async/Carbon core(s) clean, 12 compiler/interpreter/CLI layer(s) within sync-IO ratchet (10 improved)`
- `sh test/01_unit/scripts/build_carbon_libs_test.shs` -> `PASS — all 10 carbon lib pack selftests passed`
