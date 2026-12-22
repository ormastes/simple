# Isolated-thread leaf clone deadlocks on its own registry shard

Status: verification_pending (P2), fixed in `5efeb4a10b4945bc8da46778ee003007c17bfbfb`. Rust runtime only.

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
