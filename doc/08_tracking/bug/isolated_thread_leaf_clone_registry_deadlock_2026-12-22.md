# Isolated-thread leaf clone deadlocks on its own registry shard

Status: closed (P2), fixed in `5efeb4a10b4945bc8da46778ee003007c17bfbfb`. Rust runtime only.

`clone_for_isolated_thread` built the copy of a text, float, u64 or wide i64
inside `with_typed_ptr`, which holds the source's registry shard lock. Registering
the copy locks the shard of the new address. There are 64 shards, so about 1 copy
in 64 landed on the same one and the spawner deadlocked against itself. Whether it
happened depended on allocation addresses.

- Before: a serial test that spawns with wide arguments hung in 4 of 25 processes.
  `isolated_thread_leaf_clone_never_allocates_under_the_registry_lock` timed out.
- After: that test passes (4,000 copies), and the crate suite passes.

The other `with_typed_ptr` callers I read (`transfer.rs`, `channels.rs`,
`file_io/path.rs`) copy out before allocating.

Remaining: Lean proofs were not rechecked (no `lake` on this host).

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 13, `source_sha=00279b0fb9386a68931319686e5c8c3165749879`, fix commit `5efeb4a10b4945bc8da46778ee003007c17bfbfb`):

- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib isolated_thread_leaf_clone_never_allocates_under_the_registry_lock`: 1/1 PASS (`rc=0`).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_barrier_spec.spl`: 3/3 PASS (`--mode=interpreter`).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_spawn_barrier_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- `test/01_unit/runtime/isolated_thread_leaf_clone_prevention_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane13_2026-12-22.md`.
