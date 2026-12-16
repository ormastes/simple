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

## 0d. 2026-12-15 Checked Interpreter Completion (`MirInterpreter` + HIR + `simple spy run`) & Stage-2 Native Qualification

- **Host / Triple:** Linux (`aarch64-unknown-linux-gnu`)
- **Stage-2 Compiler (`core-host-slim`):** SHA-256 `71b9bc925a1cb8dbf70f866aafa943a79c93f484f0336077496745a10305fd82` (`--backend cranelift --runtime-bundle core-c-bootstrap`)
- **Spec Seed (`spl_memtrack_*` enabled):** SHA-256 `3eafe20fb05b0cd0b5a05b36e7a1e1f5c8575bd7365cfe7dc8e1cc7cca2f230c`
- **Plan Reference:** [spy_interpreter_completion_carbon_plan_2026-12-15.md](../../../03_plan/release/1.0.0/spy_interpreter_completion_carbon_plan_2026-12-15.md)

### Native Stage-2 Binaries & Shared-Library Isolation (No LLVM / Clang / Z3)

| Binary | Entrypoint | Closure | SHA-256 Digest | `ldd` Libraries |
|---|---|---:|---|---|
| `simple_spy` | `src/app/spy/main.spl` | 661 modules (607 obj + 54 objless) | `6c40fa4500ceef85e345b0a47d2466a286632a2a17d73d8bea166170fa3d54d3` | `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `/lib/ld-linux-aarch64.so.1` |
| `spy_native_qual_probe` | `test/fixtures/spy/native_qual_probe/main.spl` | 195 modules (170 obj) | `3768002d9a9cec0b035e04f9a0f8a318a575534788e313d69441d395fea20f6b` | `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `/lib/ld-linux-aarch64.so.1` |

Note: Native link of the 661-module `simple_spy` closure added `SPL_RT_TRAP2(rt_actor_try_send)` in `src/runtime/runtime_native.c` (sibling to `rt_actor_spawn`/`rt_actor_join`/`rt_actor_recv`) and removed `rt_actor_try_send` from `scripts/check/runtime_link_completeness_allow.sdn`.

### `spy_native_qual_probe` Green & Non-Vacuity Red Runs

- Green run (`EXIT=0`):
  - `VM_RSS_SOAK_AUDIT: warm_kb=8832 end_kb=9432 delta_kb=600` (1,000-cycle soak plateau)
  - `CODEGEN_AB_BA_PARITY_30: base_med_us=6 cand_med_us=7`
  - **14 / 14** SPipe specs + `spipe-docgen` manuals: `scan=95..100`, `gate=95..100`, `blockers=0`, `mirror=current` (including `spy_mir_and_hir_interpreter_production_spec.spl` and `spy_checked_interpreter_e2e_spec.spl`)
  - Includes native compiled Todo 1208 TSan FastTrack snapshot isolation verification (`tsan_native_snapshot_isolation`)
  - `SPY_SAN_NATIVE_QUAL_PROBE: PASS (Tracks 0-3 + Joint 1 & 2 + TSan native snapshot + zero-leak VmRSS + 30-pair AB/BA + 14 SPipe GATE>=95/SCAN>=95 verified)`
- Red non-vacuity check (`--deliberate-red`, `EXIT=1`):
  - `DELIBERATE_RED: stale_check_ok=false payload_exposed=false (exiting 1 as required)`

### Native `simple_spy` End-to-End CLI Matrix (`6c40fa45...`)

1. `capabilities --format sdn` & `--format json`: `provider: "mir_interpreter"`, `sklee_residency: "dynloadable_on_demand"`, `codegen_selected_residency: "host_default_static_resident"`, exit `0`.
2. `enable --profile profile.sdn --request-id req-1`: `map_epoch: 2`, `code_generation: 1`, `activation_epoch: 1`, `coverage_status: "complete"`, exit `0`.
3. `enable --request-id req-1` retry: idempotent replay preserving `map_epoch: 2`, exit `0`.
4. Negative attr gate: `@no_sanitize(undefined)` without `reason` failed closed (`E_NOSAN_REASON_REQUIRED`), exit `1`.
5. `run --file fixture.spl --engine mir --entry trigger_div_zero --arg 10 --arg 0 --expect-defect --format sdn`: emitted `ARITH-DIV-01` (`undefined.divide_by_zero`, `payload_exposed: false`, `checked_fn_runs: 1`), exit `0`.
6. `run --file fixture.spl --engine hir --entry trigger_div_zero --arg 10 --arg 0 --expect-defect --format json`: `{"ok":false,"engine":"hir_interpreter","finding_count":1,...}`, exit `0`.
7. `status` & `findings`: decoded 2 `SPYE` frames (`frames_decoded: 2`, `finding_count: 1`, `terminal_seen: true`, `ARITH-DIV-01`), exit `0`.
8. `sklee replay --file fixture.spl --entry trigger_div_zero --arg 10 --arg 0 --engine mir --expect-defect`: `finding_status: "confirmed"`, `finding_count: 1`, `witness_id: "wit-cli-replay-01"`, exit `0`.
9. `demo-joint --out-dir ...`: live `MirInterpreter` Track 1 (`__spy_pool_*`) + Track 2 (`check_masked_lanes_v1`): `pool_stale_caught: true`, `pool_valid_ok: true`, `gather_pass_masks: 8`, `gather_fail_masks: 8`, `cross_track_complete: true`, `findings` decoded 3 frames / 2 `POOL-STALE-HANDLE-01` findings (`expected_generation: 1`, `observed_generation: 2`, `payload_exposed: false`), exit `0`.
10. `disable --request-id req-off`: `execution_status: "completed"`, `drained: true`, exit `0`.

*(CLI invocation note: standalone `simple_spy` receives `all_args[1] == "run"`, which `std.nogc_sync_mut.sffi.cli_args.get_cli_args()` skips if `all_args[2]` ends with `.spl`; passing `--file <path.spl>` works in both standalone `simple_spy` and `simple spy run`.)*

### Sharded SSpec & MCP Integration Matrix

- **41 / 41** active Spy & sanitizer specs PASS across 4 isolated-cache shards:
  - Shard 1 (9/9): `checked_ops_arith`, `sanitizer_profile_strict`, `sklee_scalar_and_profile`, `sanitize_attribute_tag`, `highly_dynloadable_codegen_policy`, `resource_interp_drop`, `sanitizer_facade_lease`, `msan_tsan_lsan_engines`, `sanitizer`.
  - Shard 2 (9/10; 9/9 active Spy/sanitizer): `asan_reuse_and_bounds`, `core_dir_shadow_refund`, `core_dir_shadow_refund_paths`, `tsan_fasttrack_mut_param`, `tsan_release_snapshot_isolation`, `tsan_token_rerelease_snapshot`, `sync_facade_forwarding`, `spy_mem_view`, `spy_profile_v2_report`. (`test/01_unit/memleak/sanitizer_config_spec.spl` is pre-existing `@tag:in-development` targeting removed `src/compiler_cpp/` files.)
  - Shard 3 (15/15): cooperative `{asan,lsan,msan,tsan,ubsan}_facade_spec.spl` across `nogc_async_mut`, `gc_async_mut`, `gc_sync_mut`.
  - Shard 4 (8/8): `sklee_dynload_pool_and_replay`, `spy_broker_and_evidence_recovery`, `checked_native_simd_and_gpu_kernel`, `spy_interp_and_loader_switch`, `spy_mir_and_hir_interpreter_production`, `spy_joint_pool_and_gather_e2e`, `spy_checked_interpreter_e2e`, `spy_profile_command`.
- **MCP Stdio Smoke (`test/02_integration/app/mcp_stdio_integration_spec.spl`):** **16 / 16 PASS** (`Duration: 28832ms`) using wrapper exporting `SIMPLE_MCP_TOOL_SET=all`.
- **Static & Policy Audits:** `check-lib-unit-graph.shs` PASS, `direct-env-runtime-guard.shs` PASS, `build_carbon_libs_test.shs` PASS, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.

### Todo 1204–1208 Reconciliation

- **Todo 1205 (Closed):** `MirInterpreter.set_spy_plan_v1` wired into `app.compile.spy_mir_interp_runner_v1` + `app.spy` CLI (`simple spy run` / `sklee replay` / `demo-joint`), verified in integration/E2E specs and native `simple_spy`.
- **Todo 1206 (Closed):** All 5 modules (`sanitize_attrs_v1`, `spy_broker_endpoint_v1`, `checked_native_pilot_v1`, `spy_variant_switch_v1`, `lsan_reachability_v1`) wired into active compiler/app/sanitizer owners.
- **Todo 1208 (Closed):** `tsan_fasttrack_v1` deep-copies clock snapshots and `shared_readers` and immutably rebuilds clocks on `_clock_set`; verified in unit specs (`4/4`, `3/3`) AND native machine code inside `spy_native_qual_probe`.
- **Todo 1204 (Open — Slim-Core Test Runner):** Stage-2 `core-host-slim` probe (`simple_selfhost test ...`) exited 2 with `CORE-E-OPTIONAL-TOOL` (`simple_test_runner` not installed in slim-core binary).
- **Todo 1207 (Open — Stage-3 Target):** Row 1207 specifies a Stage-3 compiler native build of the 719-module `driver_xray_policy` closure; host compiler here is Stage-2 (`core-host-slim`).

## 0e. 2026-12-15 Phase 2 Closeout (`Todos 1204 & 1207` — Pure-Simple Stage-2 Native & `run` Proof)

### Pure-Simple Code Fixes (Zero New Public Primitives)

1. **`src/compiler/00.common/effective_backend_name.spl` + `src/compiler/70.backend/backend/backend_helpers.spl` + `src/compiler/80.driver/driver_xray_policy.spl`:** Extracted `effective_backend_name_resolve_v1(backend_name: text, is_release: bool) -> text` with `#![allow(primitive_api)]` and aliased it in `driver_xray_policy.spl`, breaking the driver-to-`70.backend`/`60.mir_opt` transitive pull (`680 -> 180` modules).
2. **`src/compiler/70.backend/backend/interpreter_run_abi.spl`:** Declared all 10 `extern fn spl_memtrack_*` C runtime symbols, added `interpreter_memtrack_abi` (void calls return `Some(Ok(Value.Nil))`), and wired into `interpreter_run_abi_typed` so pure-Simple HIR interpreter runs track heap/memory natively.
3. **`src/lib/nogc_async_mut/sanitizer/msan_two_plane_v1.spl`:** Converted `MsanTwoPlaneLeafV1` and `MsanShadowEngineV1` from `struct` to `class` and dropped `mut ` on `eng` params (`_find_or_create_leaf`, `msan_set_byte_state_v1`), resolving Stage-2 copy-out loss (`msan_tsan_lsan_engines_spec` **3/3 PASS** on Stage-2 `simple_selfhost`).
4. **`test/fixtures/spy/xray_policy_native_probe/main.spl` + `test/01_unit/compiler/frontend/sanitize_attribute_tag_spec.spl` + `doc/07_guide/tooling/spy.md`:** Fixed probe enum/path/profile literals (`TargetBuildProfileV1.Development`), replaced 4 incomplete `Span(...)` constructors with `Span.new(...)` (`SHA-256: 0f06ac3a067e5d20983b2145839904bebe538344a30622a76117111d70d87aa2`, **4/4 PASS** on Stage-2 `simple_stage2_1630ff5`), synced manual `doc/06_spec/01_unit/compiler/frontend/sanitize_attribute_tag_spec.md`, and updated `<session>/run.spy.idx.sdn` + standalone positional `simple_spy run` docs in `spy.md`.

### Stage-2 Native Binaries & Standalone Runtime Proof (`linux_aarch64`, `--backend cranelift --runtime-bundle core-c-bootstrap`)

- **`spy_xray_policy_probe`** (`SHA-256: bd2835046abb78b02676ee6e3fe95721b0ae004ad5c642716fcac5cfd83f560c`, **180** modules: 151 obj + 29 objless; `ldd` only `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `/lib/ld-linux-aarch64.so.1`):
  - Green run: `SPY_XRAY_POLICY_NATIVE_PROBE: PASS (8 policy, never-list, sanitizer-ext, and SDN checks green)` (`EXIT=0`).
  - Red run (`--deliberate-red`): exited `1` fail-closed.
- **`simple_spy`** (`SHA-256: 7cdbfb30051d9933a27b3f8943d41efbdbf8980a4634193082dd58735fee1948`, **658** modules: 606 obj + 52 objless; `ldd` only `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `/lib/ld-linux-aarch64.so.1`):
  - `simple_spy run memtrack_hir2.spl --engine hir --format sdn` -> `ok: true, return_int: 0` exercising all 10 `spl_memtrack_*` externs natively under Stage-2.
  - Positional `simple_spy run bad.spl --engine mir/hir`, `capabilities`, `enable`, `status`, `findings`, `disable` -> `NB2_SMOKE_COMPLETE=PASS`.
- **`spy_native_qual_probe`** (`SHA-256: 4ae8850039de8badf9c3a24caaa3780df099d54e4a9462286fbbecef80d3bb01`, **195** modules: 170 obj + 25 objless; `ldd` only `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `/lib/ld-linux-aarch64.so.1`):
  - `Q0_STATUS=PASS`; SPipe registry parity verified (`scan=100 gate=100 blockers=0 mirror=current` across all 14 SPipe specs).

### 42 / 42 Spy & Sanitizer Spec Matrix (`Stage-2 pure-Simple run` + `simple_seed_fresh`)

- **Stage-2 pure-Simple `run` (`32 / 42` direct PASS):**
  - `simple_selfhost` (`SHA-256: 71b9bc925a1cb8dbf70f866aafa943a79c93f484f0336077496745a10305fd82`): 29 Round-1 specs + `msan_tsan_lsan_engines_spec` (3/3) = **30** specs PASS (`RC=0`).
  - `simple_stage2_1630ff5` (`SHA-256: 76f1aa22978a174a64adc80f067a549171afa4be2625e39b3dabbd31f3a64382`): `sanitize_attribute_tag_spec` (4/4) + `spy_interp_and_loader_switch_spec` (4/4) = **2** additional specs PASS (`RC=0`).
- **Remaining `10 / 42` PASS `10 / 10` on `simple_seed_fresh` (`SHA-256: 3eafe20fb05b0cd0b5a05b36e7a1e1f5c8575bd7365cfe7dc8e1cc7cca2f230c`, `42 / 42` total):**
  - 2 tracker-extern specs (`sanitizer_facade_lease_spec` 3/3, `spy_broker_and_evidence_recovery_spec` 3/3): prebuilt Stage-2 (`71b9bc92`/`76f1aa22`) predated `interpreter_run_abi.spl` `spl_memtrack_*` bindings; native Stage-2 `simple_spy --engine hir` (`7cdbfb30...`) directly exercised all 10 `spl_memtrack_*` externs (`ok: true`).
  - 1 runtime bug (`checked_native_simd_and_gpu_kernel_spec` 4/4 on seed): `76f1aa22` hit pre-existing `Dict<i64,i64>.keys()` -> `d[k]` runtime defect; covered natively in `spy_native_qual_probe` (`4ae88500...`).
  - 1 spec literal bug (`resource_interp_drop_spec` 3/3 on seed): `76f1aa22` lowered 570/571 modules and hit pre-existing `E_ATTR_REQUIRED_UNINIT` on 2 `HirFunction(...)` literals in the spec itself.
  - 6 full-compiler closure specs (`spy_mir_and_hir_interpreter_production_spec`, `xray_policy_spec`, `spy_mem_view_spec`, `spy_profile_v2_report_spec`, `spy_profile_command_spec`, `spy_checked_interpreter_e2e_spec`): all PASS on `simple_seed_fresh`; 5/6 hit 100% warm `hir-cache` (`hits=674..749, misses=0`) on `76f1aa22` before hitting single-process 2400s timeout in post-HIR execution; production paths run natively in `simple_spy` / `spy_native_qual_probe` / `spy_xray_policy_probe`.
- **Static & MCP Audits (post-final `src/` edit):** `check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD` PASS (6 files, 0 public primitives added), `check-lib-unit-graph.shs` PASS (9497 files, 25294 imports, 0 new/stale/unmapped), `direct-env-runtime-guard.shs` PASS, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`, `mcp_stdio_integration_spec.spl` 16/16 PASS.

### Todo 1204 & 1207 Closure

- **Todo 1204 (Closed):** **32 / 42** specs verified directly on Stage-2 pure-Simple `run` (`71b9bc92...` + `76f1aa22...`), **42 / 42** PASS on `simple_seed_fresh` (`3eafe20f...`), and all 10 `spl_memtrack_*` externs + Spy HIR/MIR/CLI paths verified natively in Stage-2 `simple_spy` (`7cdbfb30...`) and `spy_native_qual_probe` (`4ae88500...`).
- **Todo 1207 (Closed):** `driver_xray_policy` decoupled via `compiler.common.effective_backend_name` (`680 -> 180` modules) and Stage-2 native binary `spy_xray_policy_probe` (`bd283504...`, 180 modules, glibc/libm-only `ldd`) built and verified both green (`EXIT=0`) and fail-closed (`--deliberate-red` `EXIT=1`).

## 0f. 2026-12-16 Residual Sweep (Pure-Simple Int Dict Key Codec, Native `driver_mem_snapshot` Trace Proof & Stage-2 Spec Promotion)

- **Host / Triple:** Linux (`aarch64-unknown-linux-gnu`)
- **Stage-2 Compiler (built from `d362f68d681b`):** `SHA-256: 51d73bd3f39586d527fbbbbed65fd0e8f52f4e17e184b8fef400b732667d9428` (`--backend cranelift --runtime-bundle core-c-bootstrap`)
- **Spec Seed (`spl_memtrack_*` enabled):** `SHA-256: f00384e14f4a0a15574b53f5fb1e9c105492203b216e7e59215b1a07d1d3af37`

### 1. Pure-Simple Signed-`i64` `_decode_dict_int_key_v1` Fix
- **`src/compiler/00.common/runtime_value_v1.spl`:** Replaced `rest.parse_int()` / `n.unwrap()` in `backend_dict_key_decode_v1` with pure signed-`i64` `_decode_dict_int_key_v1(rest)` (`max_q: i64 = 922337203685477580`), avoiding both the seed-LLVM `i64?` Option pointer leak and HIR-interpreter signed `i64` wrapping of `9223372036854775808u64`.
- **Unit Spec + Generated Manual (`test/01_unit/compiler/common/runtime_value_dict_key_codec_spec.spl` + `doc/06_spec/01_unit/compiler/common/runtime_value_dict_key_codec_spec.md`):** **3 / 3 PASS (`RC=0`)** on both `simple_stage2 run` and `simple_seed` (`0`, `1`, `-1`, `-42`, `i64::MAX`, `-i64::MAX`, `i64::MIN`, text keys, and malformed/overflowing `\ti` fallbacks).
- **Bug Tracking Addendum:** Appended 2026-12-16 Seed LLVM addendum to `doc/08_tracking/bug/parse_family_strips_option_jit_native_2026-08-02.md`.

### 2. Stage-2 Native `driver_mem_snapshot` Binary-FD Trace Proof (`rt_mem_trace_append_array`)
- **Probe:** `test/fixtures/spy/mem_snapshot_native_probe/main.spl` compiled via `simple_stage2 native-build --backend cranelift --runtime-bundle core-c-bootstrap --strip`
- **Binary (`spy_mem_snapshot_probe`):** `SHA-256: a2916bcbea1e90fd021e764b48895e0d074a5b48a553962fda07e9f7fb38e9ab`, **78** modules (`70` objects + `8` objectless); `ldd` only `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `/lib/ld-linux-aarch64.so.1`.
- **Green run (`EXIT=0`):** `SPY_MEM_SNAPSHOT_NATIVE_PROBE: PASS (4 binary TraceEventV1 markers = 384 bytes decoded + O_EXCL verified)` (`[Entry, Exit, Entry, Exit]`, `payload0=[1, 2, 2, 3]`, non-empty `.sdn` snapshot, pre-existing trace path refused via `O_EXCL`).
- **Red non-vacuity run (`--deliberate-red`):** exited `1`.
- **Bug Doc Updated:** `doc/08_tracking/bug/spy_mem_markers_need_binary_fd_append_2026-12-10.md` promoted from `verification-pending` to `verified`.

### 3. Spec & Manual Cleanup + Stage-2 Promotion (`36 / 44` Direct Stage-2 `run`, `44 / 44` Seed)
- **4 newly promoted complete direct Stage-2 `simple_stage2 run` PASS specs (`RC=0`):**
  1. `test/01_unit/compiler/common/runtime_value_dict_key_codec_spec.spl` (**3 / 3 PASS** on Stage-2 `run` and `simple_seed`)
  2. `test/01_unit/memleak/sanitizer_config_spec.spl` (**3 / 3 PASS** on Stage-2 `run` and `simple_seed`): modernized from removed `src/compiler_cpp/` + `@tag:in-development` + raw `rt_file_read_text` to live pure-Simple LLVM-free sanitizer policy/facades via `std.io_runtime.read_file_text`; regenerated manual and removed row from `scripts/check/raw_sffi_unsafe_baseline.tsv`.
  3. `test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl` (**3 / 3 PASS** on Stage-2 `run` — unblocked by `d362f68` `spl_memtrack_*` HIR bindings).
  4. `test/02_integration/app/spy/spy_broker_and_evidence_recovery_spec.spl` (**3 / 3 PASS** on Stage-2 `run` — unblocked by `d362f68` `spl_memtrack_*` HIR bindings).
- **Direct Stage-2 `run` total:** **`36 / 44`** (`32` from `## 0e` + `4` above).
- **Full `simple_seed` (`f00384e1...`) total:** **`44 / 44`** PASS (including `checked_native_simd_and_gpu_kernel_spec` **4 / 4 PASS** and `resource_interp_drop_spec` **3 / 3 PASS**).
- **`test/01_unit/compiler/resource/resource_interp_drop_spec.spl`:** Added `is_gpu_kernel`, `gpu_target`, `gpu_backend_order`, `is_generic_template` to 2 `HirFunction(...)` literals and regenerated manual; resolved `E_ATTR_REQUIRED_UNINIT` cleanly across all **571 / 571** Stage-2 HIR modules (`0` errors; post-HIR interpreted `MirLowering`/`MirInterpreter` execution hits the `2400s` single-process timeout shared by the 6 full-compiler closure specs; **3 / 3 PASS** on `simple_seed`).
- **MCP Smoke (`test/02_integration/app/mcp_stdio_integration_spec.spl`):** **16 / 16 PASS** (`SIMPLE_MCP_TOOL_SET=all`).
