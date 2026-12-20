# SFFI authority verification

The Linux x86-64 working tree matched the audited sources in `1498a706c89ecba66083ea84889bbc3bae9c948e` for [PR #17063](https://github.com/ormastes/simple/pull/17063). Rebase produced `aeb884dd65c32a795a3e647764d6559a28eb7397` after an unrelated bootstrap memory check changed.

Command `sh scripts/check/check-sffi-v2-authority.shs` exited 0. The scan used the current 40-child list without a comparison baseline. All 40 passed after correcting two cache checks and the clock contract. The inventory limits were unchanged. This is source verification only.

Runner SHA-256 `36c35f3ceb88c957610f259c9f9f5227659407d9272f8a551ba74d872b279790`

```text
sffi-v2-authority: selftest 5 fixtures, ok
sffi-v2-authority: RUN scripts/audit/app-check-sffi-authority.shs
App check SFFI authority: PASS declarations=3 lexical_calls=5 bool_contract=preserved direct_call_shape=preserved artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/app-io-hub-sffi-authority.shs
app.io hub SFFI authority audit: PASS (dead env extern removed; 11/11 raw declarations tagged and lexically confined; 6 raw-pointer wrappers remain explicitly unsafe; direct wrappers retain no-lookup/no-allocation shape)
sffi-v2-authority: RUN scripts/audit/backend-compile-c-sffi-authority.shs
Backend C compile SFFI authority: PASS local_raw_read_declarations=0 result_lifts=1 lexical_raw_calls=2 artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/backend-exhaustiveness-sffi-authority.shs
Backend exhaustiveness validator SFFI authority: PASS declarations=1 lexical_calls=1 direct_call_shape=preserved artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/bench-report-sffi-authority.shs
Benchmark report SFFI authority: PASS local_raw_declarations=0 result_lifts=2 history_overwrite_on_read_failure=blocked artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/bootstrap-probe-args-sffi-authority.shs
PASS — 3 assertion(s) checked; declarations=1 lexical_calls=1 direct_call_shape=preserved artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/compiler-cache-admission-sffi-authority.shs
PASS — 11 assertion(s) checked; two inlined raw owners; nullable pin reads
sffi-v2-authority: RUN scripts/audit/compiler-cache-cas-store-sffi-authority.shs
CAS store SFFI authority: PASS (six inlined lexical raw owners)
sffi-v2-authority: RUN scripts/audit/compiler-cache-fast-gc-sffi-authority.shs
PASS — 16 assertion(s) checked; 8 inlined lexical raw owners
sffi-v2-authority: RUN scripts/audit/compiler-cache-lease-sffi-authority.shs
PASS — 6 assertion(s) checked; seven inlined raw owners; unreadable leases retained
sffi-v2-authority: RUN scripts/audit/compiler-cache-mark-sweep-sffi-authority.shs
PASS — 12 assertion(s) checked; five inlined raw owners; nullable reads
sffi-v2-authority: RUN scripts/audit/dashboard-remote-collector-sffi-authority.shs
PASS — 4 assertion(s) checked, dashboard remote collector SFFI authority (declarations=1 lexical_calls=1 direct_call_shape=preserved no_false_safe_absence=preserved artifact_admission=absent)
sffi-v2-authority: RUN scripts/audit/dashboard-schedule-collector-sffi-authority.shs
PASS — 4 assertion(s) checked, dashboard schedule collector SFFI authority (declarations=1 lexical_calls=2 direct_call_shape=preserved no_false_safe_absence=preserved artifact_admission=absent)
sffi-v2-authority: RUN scripts/audit/dashboard-scheduler-sffi-authority.shs
Dashboard scheduler SFFI authority: PASS local_raw_declarations=0 result_lifts=1 fail_closed_callers=2 artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/dashboard-stats-clock-sffi-authority.shs
Dashboard stats clock SFFI authority: PASS integer_cross_lane_abi=shared lexical_raw_calls=1 failure_sentinel=negative no_extra_clock_read=1
sffi-v2-authority: RUN scripts/audit/engine-math2d-sffi-authority.shs
Engine math SFFI authority: PASS declarations=6 lexical_hot_calls=6 direct_call_shape=preserved artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/gpu-engine3d-math-sffi-authority.shs
GPU Engine3D math SFFI authority: PASS declarations=5 lexical_hot_calls=5 direct_call_shape=preserved artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/io-sffi-authority.shs
I/O SFFI authority audit: PASS — 18 assertion(s) checked (34 declarations; 27 lexical owners; 19 unsafe ambiguous/raw-handle facades; 31 both/3 one/0 no-provider; direct paths mandatory-inline)
sffi-v2-authority: RUN scripts/audit/jwt-clock-sffi-authority.shs
JWT clock SFFI authority: PASS integer_cross_lane_abi=shared lexical_raw_calls=1 failure=typed_result no_extra_clock_read=1
sffi-v2-authority: RUN scripts/audit/legacy-actor-hook-sffi-authority.shs
legacy actor hook SFFI authority: PASS (invalid raw ABI removed)
sffi-v2-authority: RUN scripts/audit/lint-cross-ref-sffi-authority.shs
Cross-reference lint SFFI authority: PASS local_raw_declarations=0 result_lifts=2 read_error_diagnostics=2 artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/log-sffi-authority.shs
Logger SFFI authority: PASS — 10 assertion(s) checked (raw_declarations=2 lexical_raw_calls=2 env=owned-facade disabled_log_fast_path=unchanged)
sffi-v2-authority: RUN scripts/audit/parse-probe-all-sffi-authority.shs
Parse probe SFFI authority: PASS local_raw_declarations=0 result_lifts=2 parse_calls=1 fabricated_empty_source=absent artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/play-session-store-sffi-authority.shs
PASS — 4 assertion(s) checked, play session-store SFFI authority (local_raw_declarations=0 io_runtime_file_read_calls=2 artifact_admission=absent)
sffi-v2-authority: RUN scripts/audit/portal-server-sffi-authority.shs
PASS — 6 assertion(s) checked, portal server SFFI authority (local_raw_declarations=0 result_lifts=1 http_error_lifts=1 artifact_admission=absent)
sffi-v2-authority: RUN scripts/audit/portal-template-sffi-authority.shs
PASS — 4 assertion(s) checked, portal template SFFI authority (local_raw_declarations=0 io_runtime_file_read_calls=1 artifact_admission=absent)
sffi-v2-authority: RUN scripts/audit/redis-clock-sffi-authority.shs
Redis clock SFFI authority: PASS integer_cross_lane_abi=shared lexical_raw_calls=1 clock_failure=connection_close no_extra_clock_read=1
sffi-v2-authority: RUN scripts/audit/rt-time-contract.shs
rt time contract: PASS — 55 assertion(s) checked
sffi-v2-authority: RUN scripts/audit/scalar-math-sffi-authority.shs
Scalar math SFFI authority: PASS declarations=5 lexical_calls=12 direct_call_shape=preserved artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/sffi-unsafe-backlog.shs
PASS — 4 assertion(s) checked, SFFI unsafe backlog ledger emitted: rows=10256 source_only=true admission=absent inventory_rc=0
sffi-v2-authority: RUN scripts/audit/simd-text-sffi-authority.shs
SIMD text SFFI authority: PASS declarations=20 lexical_hot_calls=15 direct_call_shape=preserved artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/ssh-gcm-sffi-v2-authority.shs
PASS — 21 assertion(s) checked, SSH GCM SFFI v2 authority (tagged one-pass carrier; legacy interpreter dispatch removed)
sffi-v2-authority: RUN scripts/audit/ssh-unbacked-sffi-authority.shs
Unbacked SSH SFFI authority: PASS raw_declarations=23 lexical_raw_calls=23 public_wrappers=unsafe provider_admission=absent
sffi-v2-authority: RUN scripts/audit/test-codegen-quick-sffi-authority.shs
PASS — 5 assertion(s) checked, quick codegen file-read authority: local_raw_declarations=0 result_lifts=1 codegen_calls=1 fabricated_empty_source=absent artifact_admission=absent
sffi-v2-authority: RUN scripts/audit/test-runner-single-sffi-authority.shs
PASS — 8 assertion(s) checked, child test-runner SFFI authority (declarations=1 io_runtime_file_read_calls=12 lexical_raw_calls=3 direct_call_shape=preserved artifact_admission=absent)
sffi-v2-authority: RUN scripts/audit/tiered-jit-clock-sffi-authority.shs
Tiered JIT clock SFFI authority: PASS monotonic_integer_abi=shared reads_per_compile=2 failure_sentinel=negative total_excludes_failed_timing=1
sffi-v2-authority: RUN scripts/audit/time-utils-sffi-authority.shs
Time utility SFFI authority: PASS raw_declarations=9 lexical_raw_calls=7 negative_sentinel=retained explicit_alloc_lookup_lock=none
sffi-v2-authority: RUN scripts/audit/tls-oidc-clock-sffi-authority.shs
TLS/OIDC clock SFFI authority: PASS integer_cross_lane_abi=shared lexical_raw_calls=2 failure=tls_false_oidc_err no_extra_clock_read=1
sffi-v2-authority: RUN scripts/audit/torch-dyn-sffi-authority.shs
Torch dynamic SFFI authority: PASS owner_raw_calls=37 local_extern_decls=0 wrapper_unsafe_blocks=0 legacy_abi=fail_closed explicit_alloc_lookup_lock_loop=none
sffi-v2-authority: RUN scripts/audit/wm-lane-boundary-sffi-authority.shs
WM lane-boundary SFFI authority: PASS local_raw_declarations=0 result_lifts=2 fabricated_empty_wrapper=absent artifact_admission=absent
sffi_v2_authority_ok=true
sffi-v2-authority: PASS — all 40 guard(s) passed
```
