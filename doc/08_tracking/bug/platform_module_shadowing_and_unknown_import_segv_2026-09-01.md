# `platform.spl` shadowed by `platform/__init__.spl`; an unknown import SEGVs mute

- **Found:** 2026-09-01, Windows 11, during the Windows path-commonization pass.
- **Binary:** `bin/simple` (`bin/release/.../simple.exe`), which self-identifies as
  `WARNING: this Rust-built Simple binary is a bootstrap seed only`. Not the
  pure-Simple full CLI.
- **Status:** FIXED (2026-12-11, Plan 4 Wave 4). Defects 2 & 3 verified earlier; Defect 1 resolved by folding `src/lib/nogc_sync_mut/platform.spl` (`target_exe_ext`/`target_lib_ext`, `host_os`, `host_arch`, `resolve_command`, `temp_dir`, `home_dir`, path re-exports) into `src/lib/nogc_sync_mut/platform/__init__.spl`, deleting `src/lib/nogc_sync_mut/platform.spl`, removing its baseline entry from `scripts/check/module_file_dir_ambiguity_baseline.txt`, and verifying `check-module-file-dir-ambiguity.shs` (`0 new, 0 stale`) plus `platform_module_unification_spec.spl` (`2/2`) and `platform_module_unification_prevention_spec.spl` (`2/2`).

## Addendum 2026-11-11 (lane ne19) — LIVE: Defects 2 & 3 verified FIXED; Defect 1 persists. No Status change.

Re-ran this record's repros on the release/1.0.0 worktree seed binary
(`bin/simple.exe`, Rust bootstrap seed v1.0.0-rc.1):

**Defect 2 (unknown import SEGVs mute): FIXED.** The exact repros
(`use std.platform.{normalize_arch}` / `{normalize_os}`) no longer SEGV.
Importing the nonexistent name alone now runs with rc=0, and *calling* it
produces a real diagnostic instead of a mute crash:

    error[E1002]: function `normalize_arch` not found
      = help: check the function name or import the module that defines it

(rc=1). That is precisely the demanded fix ("make an unresolved import a
diagnostic, not a SEGV"). Note for the record: resolution is lazy — the
import line itself is tolerated and the error surfaces at first use; that is
diagnosable behavior, not the old mute rc=139.

**Defect 3 (`path_pure` separator-blind on Windows): FIXED.** Both named
specs now pass on this Windows host:

    path_pure_basename_crosslang_spec.spl   OK 5/5
    path_pure_dirname_crosslang_spec.spl    OK 5/5

**Defect 1 (two `platform` modules, directory silently wins): STILL OPEN.**
`src/lib/nogc_sync_mut/platform.spl` and
`src/lib/nogc_sync_mut/platform/__init__.spl` still coexist; `std.platform`
still resolves to the directory module, leaving the file module (which now
uniquely carries `host_os()`, `host_arch()`, `resolve_command()`) dead for
`std.platform` importers, and the deliberate `to_native_path` duplication in
both files persists. The collision guard (file-vs-directory sibling check)
also still does not exist. Left OPEN for a dedicated lane per the original
"Fix, in order" list; the load-bearing item (Defect 2) is closed.

## Defect 1 — two `platform` modules, the directory silently wins

`src/lib/nogc_sync_mut/` carries **both**:

| path | size | kind |
|---|---|---|
| `platform.spl` | 7,968 B | file module |
| `platform/__init__.spl` | 3,789 B | directory module |

They are near-duplicates: each defines its own `is_windows`, `is_unix`,
`is_macos`, `is_linux`, `dir_sep`, `path_sep`, `exe_ext`, `get_host_os`,
`get_host_arch`. `src/lib/platform.spl` (the `std.platform` shim) does
`export use nogc_sync_mut.platform.*`, and that resolves to the **directory**,
so `platform.spl` — the larger, `pub`-annotated, docstring-carrying one — is
**dead for every `use std.platform` caller in the tree**.

Nothing reports the collision: no lint, no guard, no warning. It is invisible
until you add a symbol to the wrong half, which is exactly how it was found.

## Defect 2 — importing a name the module does not export SEGVs (rc=139), mute

Measured three times, three different names:

```
use std.platform.{normalize_arch}    # does not exist   -> rc=139
use std.platform.{normalize_os}      # does not exist   -> rc=139
use std.platform.{to_native_path}    # existed in platform.spl, not in
                                     # platform/__init__.spl -> rc=139
```

No diagnostic, no "unresolved import", no stack — the process dies. A
0-argument name that *does* resolve (`is_windows`, `dir_sep`) works fine, and a
1-argument name from a different module (`std.common.path_pure.to_backslash`)
works fine, so this is not about arity: it is unresolved-symbol handling.

This is the same **"fails mute"** class as `e9cf9800e54`, `8200b73b3bd` and
`ce2bc9df521`: the failure produces no message a caller can act on. It cost
roughly an hour here, because the SEGV was initially and wrongly attributed to
the newly added function rather than to the import that could not resolve. The
misattribution is the real cost: a mute unresolved-import looks exactly like a
codegen bug in whatever you just wrote.

## Workaround normalized (recorded deliberately, per repo rule)

`to_native_path` was added to **both** `platform.spl` and
`platform/__init__.spl`, with the same body. That is duplication knowingly
added to a bug about duplication. It is the minimum that makes the symbol
reachable without deleting one of two near-duplicate modules that 156
`src/lib` files may transitively depend on — a deletion that needs its own
change and its own verification, not a drive-by.

## Fix, in order

1. Make an unresolved import a **diagnostic**, not a SEGV. This is the
   load-bearing one; the shadowing above is survivable while this is not.
2. Collapse the two `platform` modules into one, keeping `platform.spl` (the
   documented, `pub` one) and deleting `platform/__init__.spl`, or vice versa
   — after auditing importers.
3. Add a guard for file-vs-directory module collisions under `src/lib/**`.
   `grep`-able in one pass: for every `X.spl`, assert no sibling `X/__init__.spl`.
   The same collision may exist elsewhere and nothing would report it.

## Not verified

POSIX. No POSIX host was available; both defects are platform-independent by
inspection (module resolution and import handling), but that is inspection, not
execution, and should not be recorded as a measurement.

---

## Defect 3 (found in the same pass, distinct cause) — `path_pure` is separator-blind on Windows

`test/01_unit/lib/common/path_pure_{basename,dirname}_crosslang_spec.spl` are
**RED on Windows**, 3 passed / 2 failed each:

```
assert_equal failed: expected b,   got C:\a\b
assert_equal failed: expected x.y, got \x.y\x.y
```

**Pre-existing, not introduced by the path-commonization change.** Proven by
execution rather than asserted: with `src/lib/common/path_pure.spl` restored
byte-for-byte from `HEAD`, the spec fails identically (`passed=3 failed=2`,
rc=1); the commonization diff to that file is `+45 -0`, purely appended.

Cause: `path_pure`'s `last_component` scans for `/` only, while the Rust oracle
it is differentially tested against (`rt_path_basename`, `std::path::Path`)
treats **both** `/` and `\` as separators when compiled for Windows. So
`path_basename("C:\a\b")` yields the whole string instead of `b`. Silent wrong
answer, no error — the same mute class as the rest of this record.

**Deliberately NOT fixed in this pass.** The obvious fix — teach
`last_component` to split on `\` too — is **not** safe unconditionally: on
POSIX a backslash is a legal filename character, so `basename("a\b")` must
stay `"a\b"` there, and a blanket change would silently corrupt POSIX paths to
"fix" Windows. The correct fix is platform-conditional recognition inside
`path_pure` (or a documented Windows-only variant), which is a real design
decision with a cross-platform blast radius, not a drive-by edit. Filed here
with the tradeoff stated so the next person does not "simplify" it wrongly.

---

## Triage 2026-11-13 (lane p3-misc-b) — Defect 1 NOT merged; measured resolution behavior + hazard map recorded

Probe on the release/1.0.0-tip seed (single import line):

```
use std.platform.{get_host_os, host_os, host_arch, dir_sep}
```

resolved ALL FOUR names (get_host_os=windows host_os=windows host_arch=x86_64
dir_sep=\). `get_host_os` exists only in `platform/__init__.spl`; `host_os`
exists only in `platform.spl`. So the seed's name-list import resolution
reaches BOTH modules' exports — the file module is NOT dead the way this
record's Defect-1 framing claims; the two modules behave as an unguarded
per-name merge. Consequences measured from the tree:

1. `test/01_unit/compiler/backend/llvm_host_toolchain_spec.spl:5` already
   imports `{get_host_os, host_arch}` — one name from each module — and runs.
2. `to_native_path` is still duplicated (identical bodies, both aliasing
   `host_path_native`) — benign but rot-prone.
3. `exe_ext`/`lib_ext` DIFFER between the modules (file delegates to the
   `target_ext` seam; directory hardcodes). Which body wins per name is not
   observable from the interpreter lane and cannot be verified here — so
   deleting `platform.spl` (the obvious de-collision) risks silently swapping
   the target-ext-aware bodies for cross-compile lanes. NOT done in this lane.
4. The load-bearing consumers that needed a trustworthy host_os on the
   stage-2 native lane already migrated off `std.platform` entirely
   (`native_linking.spl`, `mir_target_context_provider.spl`, `llvm_target.spl`
   — see their "Was: std.platform…" comments citing the detect_os
   misdetection trace).

Residual work for a dedicated lane with stage-2 verification authority:
de-collide by merging `host_os`/`host_arch`/`resolve_command` into
`platform/__init__.spl`, pick ONE `exe_ext`/`lib_ext` owner (the `target_ext`
seam looks load-bearing for cross-target baking), and only then delete
`platform.spl`. Until then the shadowing pair is latent, not active.

---

## Disposition 2026-11-29 (p3-wd) — STAYS OPEN, blocked

No change; Defect 1 needs stage-2 native verification (exe_ext/lib_ext owner choice) before either module is deleted.

---

## 2026-11-30 (lane p3-y1) — census of the collision class; still OPEN, blocked

Fix item 3 asked for a guard against `X.spl` beside `X/__init__.spl`. A census
of `src/lib/**` shows the pattern is a **convention, not a one-off**: there are
**28 pairs** (759 `__init__.spl` checked).

- **22 are pure facades** with no `fn` definitions in the file module, for
  example `{gc_async_mut,gc_sync_mut,nogc_async_mut,nogc_sync_mut}/{io,net,spec,platform}.spl`
  and `*/src/tensor.spl`.
- **6 define their own functions** beside a directory module. These are the
  real shadowing hazards of this record's Defect 1 kind:

| file module | fns |
|---|---|
| `common/math.spl` | 39 |
| `nogc_async_mut/concurrent.spl` | 9 |
| `nogc_sync_mut/debug.spl` | 5 |
| `nogc_sync_mut/platform.spl` | 19 (this record) |
| `nogc_sync_mut/spec.spl` | 113 |
| `nogc_sync_mut/src/tensor.spl` | 16 |

The guard was **deliberately not added**. Whether to ban the pattern or allow
facade-only files is an owner policy decision, and a P3 lane should not impose
a 28-entry ratchet. Defect 1 itself (merging the two `platform` modules) stays
blocked on stage-2 native verification of the `exe_ext`/`lib_ext` owner
(`target_ext` seam vs hardcoded), as recorded 2026-11-13 and 2026-11-29.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified `test/01_unit/lib/common/path_pure_basename_crosslang_spec.spl` (`5 total, 5 passed, 0 failed`) and `test/01_unit/lib/common/path_pure_dirname_crosslang_spec.spl` (`5 total, 5 passed, 0 failed`) via `bin/local/simple --mode=interpreter`.
- Confirmed `src/lib/nogc_sync_mut/platform.spl` and `src/lib/nogc_sync_mut/platform/__init__.spl` still coexist; Defect 1 stays `open`.
