# Linux bootstrap Rust seed fails to link: process-bridge symbols without an owner

Canonical ID: `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08`

Status: fix-implemented-verification-pending (2026-11-22: partial evidence, a
Linux aarch64 local seed link; the x86_64 release.yml stage1 run is still required). Found while trying to verify
`release_stage1_native_build_worker_sigsegv_2026_10_20` natively; this bug is
upstream of it (no stage1 can be built until the seed links).

## Failure

release.yml run 42457312983 (workflow_dispatch on `release/1.0.0` @ 0ee4e247c0d,
GitHub-hosted `ubuntu-latest`), job 128659173410, step "Build native Linux
x86_64/arm64 binary via bootstrap-only Rust seed":

```
cargo build --profile bootstrap -p simple-driver
error: linking with `cc` failed: exit status: 1
rust-lld: error: undefined symbol: simple_process_stdout_take_v1
  >>> referenced by runtime_socket_nonblock.c (rt_local_unix_stage_stdout_v1)
rust-lld: error: undefined symbol: simple_process_byte_adopt_v1
  >>> referenced by runtime_socket_nonblock.c (rt_local_unix_adopt_byte_endpoint_v1)
rust-lld: error: undefined symbol: rt_process_stream_launch_not_started_v2
rust-lld: error: undefined symbol: rt_process_stream_publish_broker_v2
rust-lld: error: undefined symbol: rt_process_stream_claim_launch_v2
  >>> referenced by runtime_process_owned.c (rt_lg_launch_broker_mode_v2)
error: could not compile `simple-driver` (bin "simple-stub")
```

The same five symbols fail again for `-p simple-native-all --features driver-compat`.

## Root cause

The 2026-11-07 process/daemon commits on `release/1.0.0` (`0827b39023c`
"owned local gateway framing and byte endpoint transfer", `99a3ff374c6`
"owned Unix byte connections", and the `5f5fa3a95f3` process lineage) made two
seed-compiled translation units call into the piped-process registry:

- `runtime_socket_nonblock.c` includes `runtime_local_unix_v1.h` ->
  `runtime_local_unix_transfer_v1.h`, whose Linux branch calls
  `simple_process_stdout_take_v1` / `simple_process_byte_adopt_v1`.
- `runtime_process_owned.c` includes `runtime_linux_group_owner_impl.h` on
  Linux, whose `rt_lg_launch_broker_mode_v2` calls `rt_process_stream_*_v2`.

All five are defined only in `runtime_process.c` (the v1 pair via
`runtime_piped_byte_endpoint_v1_impl.h`, included at `runtime_process.c:4634`),
over its private `s_procs` / `s_proc_lock` registry. `runtime_process.c` is not
in the seed's `c_sources` (`src/compiler_rust/runtime/build.rs`) because it
collides with Rust-owned `rt_process_*` APIs, so the Linux seed has callers
without an owner. Windows is unaffected (both call sites are `__linux__`-only);
macOS is unaffected for the same reason. `main` does not carry these commits
(the files are 2,600 lines shorter there), so the regression is release-only.

## Fix

`src/runtime/runtime_bootstrap_process_bridge_unavailable.c`: a seed-only
Linux TU that defines the five bridges and answers exactly what the canonical
owner answers when no stream/endpoint slot exists — `-4` (unsupported lane) for
the v1 byte-endpoint bridges, `ESTALE` for the v2 stream bridges, `EINVAL` on
null out-pointers / non-positive broker pid — with every out-parameter cleared.
Nothing is reported as success. Registered in `build.rs` (`linux_uring` block,
plus `rerun-if-changed`) and in
`scripts/check/runtime_source_list_parity_baseline.txt` as `rust` only; the
full C runtime keeps linking `runtime_process.c` and never this file.

Prevention test: `src/runtime/test/bootstrap_process_bridge_unavailable_selfcheck.c`
links the provider with the consuming headers' prototypes (never
`runtime_process.c`) and asserts every bridge resolves and fails closed.
Existing gate that would have caught this with a Linux host:
`scripts/check/check-seed-builds-push.shs` (cargo check does not link; the
ratchet that does is the release.yml seed build itself).

## Verification needed

A release.yml run on `release/1.0.0` whose linux-x86_64 job passes the seed
build step and reaches stage1 (`Native-built Simple binary verified`). Then the
original bug's "Create distribution package" step becomes observable again.

## Partial evidence (2026-11-22, Linux aarch64) — NOT the acceptance criterion

The provider is gated on `target_os == "linux"` only (`build.rs:519-529`) and both
consumers on `__linux__`, so an aarch64 Linux host exercises the same link as the
x86_64 CI job. Seed built from `origin/release/1.0.0` @ `3c2e4556b6d` in a dedicated
worktree (clang 23.1.0 via `scripts/setup/llvm-toolchain-env.shs`,
mold), under `systemd-run --user --scope -p MemoryMax=8G`:

```
cd src/compiler_rust
cargo build -j2 --profile bootstrap -p simple-driver                              # RC=0
cargo build -j2 --profile bootstrap -p simple-native-all --features driver-compat # RC=0
```

- `target/bootstrap/simple` sha256 `c1ed0bb76d2651f7a412d5184d6a80cf9614ce9a529bc036087b8dadf24a9892` (runs, prints the seed-only banner)
- `target/bootstrap/simple-stub` (the bin that originally failed) sha256 `c1320b3ae7f32a2635f3cf692af2f4417eed2c2d3970af1cc1171325c7f47db5`
- `libsimple_native_all.a` sha256 `9edc44cac778a92eb9c43320c06f1245494a06c9af1b91798428a763df5176e8`; `llvm-nm` shows all five bridges defined (`T`) alongside their `U` references.

Negative control (same tree, the `runtime_bootstrap_process_bridge_unavailable.c` push removed from
`build.rs`, then restored): `cargo build -p simple-driver` fails, `linking with clang failed`, with mold
`undefined symbol: rt_process_stream_{launch_not_started,publish_broker,claim_launch}_v2` (the v1 pair is
not reported in this configuration, presumably dropped with its unreferenced callers). Selfcheck
`clang-23 -I src/runtime src/runtime/test/bootstrap_process_bridge_unavailable_selfcheck.c src/runtime/runtime_bootstrap_process_bridge_unavailable.c`
prints `PASS ... 5 seed bridges resolve and fail closed`; linking it without the provider gives 5
undefined symbols (a discrimination check on the test, not a seed reproduction).

This local build is not shown to match CI: it used `-j2`, mold as linker and clang 23.1.0 on aarch64,
not the GitHub-hosted ubuntu x86_64 toolchain. **Remaining check (acceptance):** a release.yml run on
`release/1.0.0` whose linux-x86_64 job passes the seed build step and reaches stage1
(`Native-built Simple binary verified`), per "Verification needed" above.

## Verification Update (2026-12-07, Batch A1-V3, Linux ARM64)

- **C runtime selfcheck:**
  - `clang -std=c11 -I src/runtime src/runtime/test/bootstrap_process_bridge_unavailable_selfcheck.c src/runtime/runtime_bootstrap_process_bridge_unavailable.c -o /tmp/test_bridge_selfcheck && /tmp/test_bridge_selfcheck` -> `PASS bootstrap_process_bridge_unavailable: 5 seed bridges resolve and fail closed` (`RC=0`)
- **CI check (`gh run list -w release.yml -b release/1.0.0 -L 5`):** Latest run `42459788913` (`2026-11-08T07:41:04Z`, `c4a6c6ac91f`) predates `0e33a39ed58`.
- **Disposition:** `waiting_verify` — remaining verification requires `"CI release.yml linux-x86_64 bootstrap-seed link and stage1 build on post-0e33a39ed58 commit"`.
