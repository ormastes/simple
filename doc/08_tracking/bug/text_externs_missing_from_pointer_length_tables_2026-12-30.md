# Seven externs get a text object where they expect pointer and length

- **Id:** text_externs_missing_from_pointer_length_tables_2026-12-30
- **Severity:** P2
- **Status:** closed (verified on fresh Stage-2 `S2_V3` and fresh `SEED` `be92862981`, `linux-x86_64`)

A text argument of a C or Rust runtime function crosses as two words, pointer and length. The compilers know which
arguments those are from a table: `text_arg_indices` in the seed (one copy for Cranelift, one for LLVM) and
`src/compiler/50.mir/text_extern_abi.spl`. An extern that is not listed gets the text object as the pointer and the next
argument, or whatever the register holds, as the length.

Not listed: `rt_shared_parse_cell_read_v1` (seed only); `rt_cache_daemon_route_v1`, `rt_cache_daemon_serve_v1`,
`rt_counterpart_open`, `rt_counterpart_probe_abi`, `rt_counterpart_invoke` (seed and
self-hosted).

## Measured (a native program built by the seed, LLVM and Cranelift, aarch64 Linux)

| Call, all with valid arguments | Before | After |
|---|---|---|
| `rt_shared_parse_cell_read_v1` on a file with "hello" | empty: every lookup a miss | hello |
| `rt_counterpart_probe_abi` on the mock adapter | -2, not loadable | 1 |
| `rt_counterpart_open` on the mock adapter | segmentation fault | a handle |
| `rt_counterpart_invoke`, `mock.echo` | not reached | 0, the request comes back |
| `rt_cache_daemon_route_v1` on a private directory | not reached | 1, the daemon answers |
| `rt_cache_daemon_serve_v1` on a missing directory | not reached | -1 |

Not repaired: `rt_cache_host_gc_open_candidate_v2` is missing from both tables too. A valid call needs an open collection
window of the Rust runtime, so an entry for it would be untested; it was not run and is not added.

## Left as it is

`rt_dir_glob` is listed with two texts, directory and pattern; one declaration has one argument. The missing index is
ignored, so nothing changes at run time.

## Stage-2 Verification (Wave 6A-7, 2026-12-30, `linux-x86_64`)

Verified natively on both fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`) and fresh `SEED` (`be92862981`, sha256 `680f5c6581778a343c94b565108e0346a7124881eba0ec2efbe545ebbedc3b75`) against a freshly compiled `libsimple_counterpart_mock.so`: all 6 repaired externs (`rt_shared_parse_cell_read_v1`, `rt_counterpart_probe_abi`, `rt_counterpart_open`, `rt_counterpart_invoke`, `rt_cache_daemon_serve_v1`, `rt_cache_daemon_route_v1`) passed (`BUILD_RC=0`, `RUN_RC=0`, `cell=hello abi=1 h_pos=true inv=0 resp_has_ping=true cls=0 serve_missing=-1 route_priv=1`). Specs `text_extern_abi_ptr_len_registry_spec.spl` (6/6) and `text_extern_abi_seed_parity_spec.spl` (5/5) PASS on `SEED`. Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.
