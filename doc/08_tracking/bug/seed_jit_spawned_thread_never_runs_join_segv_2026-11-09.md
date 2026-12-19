# seed_jit_spawned_thread_never_runs_join_segv_2026-11-09

- Bug ID: `seed_jit_spawned_thread_never_runs_join_segv_2026-11-09`
- Status: CLOSED
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/seed_jit_spawned_thread_never_runs_join_segv_2026-11-09.sdn](db/seed_jit_spawned_thread_never_runs_join_segv_2026-11-09.sdn)
- Source: [src/compiler_rust/runtime/src/executor.rs](../../../src/compiler_rust/runtime/src/executor.rs) (`native_callable`) and [src/runtime/runtime_thread.c](../../../src/runtime/runtime_thread.c) (`spl_worker_callable`).

## Summary

Under the Rust seed JIT, spawning a thread previously read a `HeapObjectType::Closure` header word as the function entry pointer, causing the worker body not to execute and subsequent `join` calls to segfault. PR #8082 fixed `native_callable` in `src/compiler_rust/runtime/src/executor.rs` (mirrored in `src/runtime/runtime_thread.c`) to dispatch via registry-validated closure function pointers.

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib test_isolated_thread`: `18 passed; 0 failed` (`sha256:f9c7f81b7d6a7a512769a02959cfd0f5b66d974599919eacdd4441d5502fb047`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test concurrent_providers_test native_thread_spawn_join`: `1 passed; 0 failed` (`sha256:9fa6cd99878a03148eef33dd257d077b904e2650d75cdecf80de871e171882bb`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/lib/nogc_async_mut/isolated_thread_barrier_spec.spl --mode=interpreter`: `3/3 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/lib/nogc_async_mut/isolated_thread_spawn_barrier_spec.spl --mode=interpreter`: `2/2 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- Live strict-JIT `std.concurrent.thread.thread_spawn` probe on HEAD seed (`sha256:6f266f64d0f08b2b7c702622484cc97f3737eff029c9a8fb28482e4a5a84b3e9`): `joined=Option::Some(42)` (`rc=0`).
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).
