# Wave 5F-94 Evidence: channel_send_drops_list_silently_2026-12-31

- Date: 2026-12-31
- Host: linux-x86_64
- Base commit (`origin/release/1.0.0`): `2ee0ae5c23da8091f321b91aa97c111ffa4b6c81`
- Rebuilt release seed binary: `src/compiler_rust/target/release/simple`
- Rebuilt release seed SHA-256: `0cbf554bb4d1b2a5e3f91296e3324ddcba2e0f0a5bdf4935d1160babba9e846e`

## Root Cause

1. In `src/compiler_rust/runtime/src/value/channels.rs`, `channel_packet_for_value` admitted only inline transfer scalars (`RuntimeTransferPacket::inline_copy`) and single heap leaves (`RuntimeEncodedCopy::from_value`: `Float`, `UInt`, `String`). Every container or composite heap value — lists (`HeapObjectType::Array`), dicts (`HeapObjectType::Dict`), tuples (`HeapObjectType::Tuple`), runtime objects (`HeapObjectType::Object`), Cranelift value structs (`rt_struct_alloc_typed` with `RT_BASIC_KIND_STRUCT`), enums/Options/Results (`HeapObjectType::Enum`), wide signed integers (`HeapObjectType::Int`), and boxed units (`HeapObjectType::Unit`) — returned `None`, causing `rt_channel_send_checked` to return `3` (`CHANNEL_SEND_UNSUPPORTED_TRANSFER`) and `rt_channel_send` to return `0`.
2. In `src/lib/nogc_sync_mut/concurrent/channel.spl`, `Channel.send` and `channel_send_by_id` called `rt_channel_send` and discarded its `0` return code, silently dropping any unsupported payload on an open channel while the comment documented only closed channels as ignored.
3. In `src/compiler_rust/runtime/src/value/channels.rs`, `rt_channel_recv`, `rt_channel_try_recv`, and `rt_channel_recv_timeout` checked `state.closed` before calling `guard.try_recv()`, causing buffered messages sent before `rt_channel_close` to be dropped in JIT mode instead of drained in FIFO order as in `channel_pop_checked`, the interpreter, and the C runtime.

## Fix Summary

1. Added `RuntimeChannelGraph` (`RuntimeChannelPacket::Graph`) in `src/compiler_rust/runtime/src/value/channels.rs` backed by a pure-Rust owned `ChannelGraphNode` tree with `RuntimeTransferEnvelopeV1` domain validation:
   - Deep-copies acyclic value graphs at `send` time into pure-Rust owned data containing no process-local heap pointers for mutable containers: lists (tagged, byte-packed, f64-packed, u64/i64 word-packed), nested lists, dicts (preserving insertion order via `dict_ordered_entries` in `dict.rs`), tuples, `RuntimeObject`, Cranelift value `struct`s (preserving nominal `type_id`, byte size, packed `layout_desc`, and recursively deep-copying tagged/char fields via `alloc_value_struct_raw` in `value_struct_layout.rs`), enums/Options/Results (preserving both `RT_ENUM_FLAG_RAW_F64_PAYLOAD` and registered `enum_payload_is_raw_f64`, plus `RT_ENUM_FLAG_NONE_VARIANT` / `RT_ENUM_FLAG_PER_CALL_OPTION`), strings, floats, uints, wide signed ints, units, and live channel handles (with ABA-safe `(raw, channel_id)` verification).
   - Enforces active-ancestor cycle detection (`visiting: HashSet<usize>`), max depth (`64`), max node budget (`1_000_000`), and max byte budget (`64 MiB`). Cycles, DAG bombs, closures, mutable reference classes (including `RT_BASIC_CLASS_HEADER` pointers inside `RT_SFIELD_AUTO` struct slots via `rt_struct_type_id_of(rv) != 0`), and forged heap pointers fail closed with `CHANNEL_SEND_UNSUPPORTED_TRANSFER` (`3`) without stack overflow or partial allocation leaks.
   - Uses lock-held `registered_heap_type` for `ValueStructFieldKind::Char` checks and tracks both `RuntimeValue` heap allocations and `rt_struct_alloc_typed` raw struct blocks in `MaterializedRollback` so partial materialization failure releases every allocated object cleanly (`free_transient_heap` + `rt_free`).
   - Added packed-array constructors `array_new_from_packed_bytes` and `array_new_from_packed_u64` in `src/compiler_rust/runtime/src/value/collections.rs`.
2. Hardened `rt_channel_close`, `rt_channel_send_checked`, `channel_pop_checked`, `rt_channel_recv`, `rt_channel_try_recv`, and `rt_channel_recv_timeout` in `src/compiler_rust/runtime/src/value/channels.rs`:
   - `rt_channel_close` drops `sender.take()` BEFORE setting `closed.store(true, Ordering::Release)` while holding `state.sender.lock()`, and `rt_channel_send_checked` checks `closed` under the same lock so every admitted send happens-before `closed = true`.
   - `channel_pop_checked`, `rt_channel_recv`, and `rt_channel_recv_timeout` perform a final `guard.try_recv()` after observing `closed == true` on an initial `Empty`, eliminating close-drain lost-message races.
3. Updated `Channel.send` and `channel_send_by_id` in `src/lib/nogc_sync_mut/concurrent/channel.spl` to call `rt_channel_send_checked` in compiled/JIT modes and panic on status `3` (`UnsupportedTransfer`) so non-transferable payloads on an open channel are never silently dropped, while preserving silent no-op behavior on closed channels (`status == 0`).

## Verification Results

### Rust Runtime Unit Tests (`simple-runtime`)
- Command: `systemd-run --user --scope -p MemoryMax=8G -- env CARGO_BUILD_JOBS=2 cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib -- value::channels value::transfer`
- Result: **33 passed, 0 failed** (**26** `value::channels` + **7** `value::transfer`), covering exact repro `[1, 2]` + `5`, empty/nested/text lists, non-cyclic DAGs, sender mutation isolation, dicts, tuples, `RuntimeObject`, Cranelift `ValueStruct`, `RT_SFIELD_AUTO` class-pointer rejection, `ChannelHandle` ABA rejection, registered `enum_payload_is_raw_f64` preservation, `ValueStruct` rollback on partial failure, byte/f64-packed arrays, wide `i64::MIN`/`i64::MAX`, cycle/depth rejection, 200-round concurrent send+close+recv zero-lost-message stress test, 10,000-iteration list send/recv loop, and unconsumed channel drop.

### Simple Specs (Rebuilt Release Seed `sha256:0cbf554bb4d1b2a5e3f91296e3324ddcba2e0f0a5bdf4935d1160babba9e846e`)
All specs executed sequentially under `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_RUST_SEED_WARNING=0 SIMPLE_SEED_BIN=<rebuilt-seed> <rebuilt-seed> test <spec>`:
- `test/01_unit/lib/nogc_sync_mut/concurrent/channel_send_list_repro_spec.spl`: **4 passed, 0 failed** (includes exact bug repro executed under both `SIMPLE_EXECUTION_MODE=interpreter` and `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` with identical output `first=1,2 / second=5 / try_send=true / recv=1,2 / status=Accepted`).
- `test/01_unit/lib/nogc_sync_mut/concurrent/channel_send_containers_prevention_spec.spl`: **8 passed, 0 failed** (covers empty/nested/text lists, dicts, tuples, structs, enums, Options, sender mutation isolation, cross-thread `thread_spawn` and `spawn` producer -> channel -> consumer with close drain, closed-channel semantics, 10,000-iteration list send/recv loop, strict JIT vs interpreter parity, and strict JIT non-silent panic on unsupported closure in `Channel.send`).
- `test/01_unit/lib/nogc_sync_mut/concurrent/channel_try_send_spec.spl`: **10 passed, 0 failed**.
- `test/01_unit/lib/nogc_sync_mut/concurrent/typed_channel_spec.spl`: **8 passed, 0 failed**.
- `test/03_system/lib/concurrent/channel_overload_spec.spl`: **3 passed, 0 failed**.
- `test/03_system/lib/concurrent/service_bounded_soak_spec.spl`: **2 passed, 0 failed**.
