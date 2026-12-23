# native-build --clean with an absent cache scope: check of the fix, 2026-12-24

Lane vpclean-l2, linux_aarch64. Row `native_build_clean_fails_when_cache_scope_absent_2026-12-24`. The fix is `52dc8ec5b74bac6004770027841aba80fa0015cd` of lane-a55:
the `--clean` step removes the scope only when it exists, and fails only when it is still there afterwards. This lane
had made an equal fix at the same time; it was dropped. Kept from it: the prevention spec, the native check and the reading.

**Why the caller and not the runtime.** No document states what `rt_dir_remove_all` answers for an absent root:

| Runtime | Absent root | Source |
|---|---|---|
| Rust seed, native and interpreter | false | `directory.rs`, `file_io.rs`: canonicalize fails |
| full C, Unix | false | `platform/unix_common.h:193`: nftw fails |
| full C, Windows | false | `platform/platform_win.h`, comment "retain full-runtime absent-path failure" |
| core-C, Unix and Windows | true | `runtime_legacy_core.c`; pinned by `rt_io_runtime_fs_shell_core_c_selfcheck.c` |

Both answers are there on purpose. Filed as `rt_dir_remove_all_absent_root_differs_between_runtimes_2026-12-24`.

**Native.** The fix relies on `rt_file_exists` being true for a directory; otherwise it would skip the removal and keep
stale objects. `exists_probe.spl`, compiled with Stage 2
`e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b`, LLVM, default runtime, exit 0:

```
dir exists=true removed=true after=false
absent exists=false removed=false
locked exists=true removed=false after=true
file exists=true removed=false after=true
```

The same program with `--runtime-bundle simple-core` does not link: `rt_dir_remove_all` and `rt_raw_bool_to_string` are
undefined there. So nothing is known for that runtime; the compiler itself is not linked with it here.

The driver itself has not been run natively with the fix. That needs a Stage 2 that contains it; the row has the command.

**Specs**, interpreter of the release seed (sha256 `3165b851551b9dd259f617314fd6e2aaaac9d4d7cf94415d54deef340207207d`,
source `4741e5d498210cf3829bc51e7d5a07866a07a9d1`), with the fix of lane-a55: the reproducer of lane-a55 2 of 2, the prevention spec 3 of 3.

**"no sealed ledger".** By reading, no second fault in the current source: `native_build_focused_capsule_shards_v1`
strips `--clean`, wipes the scopes and runs the pool; an empty result goes on in process; the refusal text is gone.
On that route a wipe that is not complete gives only a warning, not an error as here. Filed as
`native_build_pool_clean_wipe_incomplete_only_warns_2026-12-24`.

Logs are on the host in `~/.cache/vpclean-20261223/l2f/`, not in git: `probe2.out`, `exists_default.log`,
`exists_simple-core.log`, `landed_*.log`.
