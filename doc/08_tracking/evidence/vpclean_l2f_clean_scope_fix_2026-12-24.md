# native-build --clean with an absent cache scope: fix, 2026-12-24

Lane vpclean-l2, linux_aarch64. Row `native_build_clean_fails_when_cache_scope_absent_2026-12-24`. Fix commit `ad0b1438f16d40d40dd0a67191d639fe0d4f34a2`.

**Fix.** `driver_native_clean_cache_scope_v1` in `src/compiler/80.driver/driver_aot_native_output.spl` removes the
scope. A false answer from `rt_dir_remove_all` is an error only when a directory or a file is still at the path.
The `--clean` step of the driver is the only caller of `_sffi_dir_remove_all`. The driver always builds the scope
path itself, as `<cache dir>/s<32 hex>`; it had no check for a path outside the cache root, and none was added.

**Why the caller and not the runtime.** No document states what `rt_dir_remove_all` answers for an absent root:

| Runtime | Absent root | Source |
|---|---|---|
| Rust seed, native and interpreter | false | `directory.rs`, `file_io.rs`: canonicalize fails |
| full C, Unix | false | `platform/unix_common.h:193`: nftw fails |
| full C, Windows | false | `platform/platform_win.h`, comment "retain full-runtime absent-path failure" |
| core-C, Unix and Windows | true | `runtime_legacy_core.c`; pinned by `rt_io_runtime_fs_shell_core_c_selfcheck.c` |

Both answers are there on purpose. A change of either would reach every user of `dir_remove_all`. Filed as
`rt_dir_remove_all_absent_root_differs_between_runtimes_2026-12-24`.

**Specs**, interpreter of the release seed (sha256 `3165b851551b9dd259f617314fd6e2aaaac9d4d7cf94415d54deef340207207d`,
source `4741e5d498210cf3829bc51e7d5a07866a07a9d1`):

| Source | `native_build_clean_absent_scope_spec` | `native_build_clean_scope_removal_prevention_spec` |
|---|---|---|
| with the fix | 2 of 2 pass | 3 of 3 pass |
| helper with the old behaviour (false is an error) | 1 fails: absent directory | 3 of 3 pass |
| helper that is always true | not run | 2 fail: locked directory, file at the path |

The helper is new, so "before" is the helper with the old behaviour, not the old file.

**Native.** `clean_probe.spl` has the same logic over `std.io_runtime`. Compiled with Stage 2
`e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b`, LLVM, default route, exit 0:

```
absent raw=false helper=true
present helper=true left=false
file helper=false left=true
locked helper=false left=true
```

The first two attempts gave no verdict: the entry was outside the checkout, then a 280 s limit ended the build.
The driver itself has not been run natively with the fix. That needs a Stage 2 that contains it; the row has the command.

`driver_aot_runtime_facade_source_spec` fails with and without the fix, so it is an older failure.

**"no sealed ledger".** By reading, no second fault in the current source: `native_build_focused_capsule_shards_v1`
strips `--clean`, wipes the scopes and runs the pool; an empty result goes on in process; the refusal text is gone.
On that route a wipe that is not complete gives only a warning, not an error as here.

Logs are on the host in `~/.cache/vpclean-20261223/l2f/`, not in git: `after_*.log`, `mutold_*.log`, `muttrue_*.log`,
`probe_build.log` (sha256 `4c7324750b99a34aad1d76ab7718db64e66fe95d15f2ab1ac29b83922c274c66`), `probe.out`.
