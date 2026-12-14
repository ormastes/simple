# macOS bootstrap blocked at origin/main: seed compile break + Linux-only Stage-3 authority lib (2026-09-06)
## Closed 2026-11-11 — SUPERSEDED (lane boot10): bootstrap-tooling scope fixed per landed commits verified as ancestors; residuals are host-limited/other-lane. See addendum

See "Re-triage 2026-11-04" at the end for evidence.

**Status:** wait-verify (2026-12-08: static portability contract + fd-identity + fdwalk checks PASS on ARM64 Linux after `/proc/self/stat` test sync; end-to-end Darwin bootstrap pending on macOS host)
**Host:** aarch64-apple-darwin, macOS 25.5.0. **Base:** `1bd13da6125`.

## Symptom

`sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2`
failed three times in a row on macOS, each time at a different Linux-only
assumption, before any Simple code was compiled.

## Defects found, in the order they fired

### 1. Rust seed does not compile on macOS (E0609, blocking)

`src/compiler_rust/runtime/src/cache_host_authority_v1.rs:166`, the
`#[cfg(any(target_os = "macos", target_os = "ios"))]` arm of `stat_nsec_equal`,
read `a.st_mtimespec.tv_nsec` / `a.st_ctimespec.tv_nsec`. Against the pinned
`libc`, Apple's `libc::stat` exposes `st_mtime_nsec` / `st_ctime_nsec` (plain
integers), so the macOS arm — the only arm macOS compiles — never built:

```
error[E0609]: no field `st_mtimespec` on type `&libc::stat`
error: could not compile `simple-runtime` (lib) due to 4 previous errors
```

The Linux, Android and FreeBSD arms directly above already use the correct
field names; only the macOS arm diverged. Fixed by making it match them.

Landed in `72b11296929` / `2cf4bb13366` / `478f4b1b093` (cache daemon authority
receipts); those changes were never compiled on a macOS host.

### 2. `stat -Lc` is GNU-only (`scripts/check/lib/bootstrap-stage3/authority.shs:1659`)

```
stat: illegal option -- c
authority.shs: line 1660: $1: unbound variable
```

BSD `stat(1)` has no `-c`. The repo idiom elsewhere
(`scripts/bootstrap/bootstrap-phase-verification.shs:66`) is
`stat -c ... || stat -f ...`; this site did not use it. `%d` and `%i` are the
same letters in both dialects, so the fallback is a literal one-liner. Fixed.

### 3. `/proc/self/stat` read unconditionally (`authority.shs:1188`)

```
authority.shs: line 1188: /proc/self/stat: No such file or directory
error: could not prepare immutable Rust authority generation
```

`bootstrap_stage3_directory_snapshot` read its own pid from procfs in order to
pin the trusted `/proc/<pid>/fd/N` magic-link arm of the `case` below it. macOS
has no procfs, so the read aborted the function before the plain-directory arm
— which is fully portable — could be selected.

Fixed by making the procfs read conditional and leaving the pid empty when
there is no procfs. This is still fail-closed: without a pid the magic-link arm
cannot match, and the existing `/proc/*) return 1` arm continues to reject
every other `/proc` path.

## Provenance: this is a regression, not a long-standing gap

The whole `scripts/check/lib/bootstrap-stage3/` tree arrived in the range
`e8cfd13ef6d..1bd13da6125` with `848f626638b` ("surgical extraction of PR #235 —
secure stage3 bootstrap + backend transport"). `/proc/self/stat` does not appear
in `manifest-verify.shs` at `e8cfd13ef6d`. That is consistent with
`bootstrap_stage2_admission_refused_by_concurrent_source_edits_2026-09-05.md`,
where this same mac reached Stage-2 admission on the older script version.

## Still OPEN: Stage 3/4 manifest verification is Linux-only

`scripts/check/lib/bootstrap-stage3/manifest-verify.shs` is not portable in the
same shallow way. It uses `/proc/<pid>/fd/8` as a *readable path* to prove that
the manifest it hashed is the manifest it holds open (`:136`, `:150`, `:171`,
`:174`), reads `/proc/self/stat` at the top of
`bootstrap_stage3_verify_manifest_impl`, writes phase status to
`/proc/self/fd/159`, and hard-codes GNU `stat -Lc '%f'` raw-mode output
(`[ "$3" = 8100 ]`). 19 `/proc` references in that file alone; 50 across the
directory.

Descriptor-pinned re-open is a deliberate security property, not an accident, so
the macOS equivalent (`/dev/fd/N`, whose fdesc semantics differ) needs a design
decision rather than a substitution. Until that is made, any bootstrap lane that
reaches Stage 3 or Stage 4 manifest verification — which includes every
`--deploy` route — fails closed on macOS.

## What to do

- The three fixes above unblock Rust authority publication and Stage 2 on macOS.
- Stage 3/4 on macOS needs the descriptor-pinning port. File as its own task;
  do not paper over it by hand-copying a seed into `bin/release/**`
  (`.claude/rules/bootstrap.md` documents why that recurs).

## 4. The C runtime does not compile on macOS either (blocking every push)

`sh scripts/check/check-c-runtime-compiles-push.shs` — a BLOCKING push-tier gate
— is red on `origin/main` from any macOS host, so no push from this platform can
pass its own pre-push hook:

```
FAIL — 2 file(s) failed to compile: src/runtime/runtime_cache_host_authority_v1.c
       src/runtime/test/rt_cache_host_authority_v1_selfcheck.c
```

Same root as defect 1, in C this time.

- `runtime_cache_host_authority_v1.c:121` compared `a.st_mtim.tv_nsec` /
  `a.st_ctim.tv_nsec`. Those are the POSIX-2008 spellings; Apple's `struct stat`
  spells them `st_mtimespec` / `st_ctimespec`. Fixed with `SPL_STAT_MTIM_NSEC` /
  `SPL_STAT_CTIM_NSEC` next to the includes. Note the site sits *above* the
  file's own `#if defined(__linux__)` daemon guard at `:176`, which is why the
  guard did not cover it.
- `rt_cache_host_authority_v1_selfcheck.c` used `SOCK_CLOEXEC`, `struct ucred`
  and `SO_PEERCRED` unguarded. Those exercise the provider's daemon lane, which
  is already `#if defined(__linux__)` only, so the two daemon check groups and
  the four helpers that serve them are now compiled only there.

  The non-Linux `main` deliberately prints what it did **not** run —
  `3 check group(s) passed; 2 daemon group(s) NOT exercised on this host` —
  rather than printing the old `5 check group(s) passed`. A count that silently
  drops two groups reads as a full pass on a host that never exercised them.

Verified on macOS: `cc -std=gnu11 -Wall -Wextra` compiles both files with no
warnings, and the linked selfcheck runs and exits 0 with the honest count.

## Step-over record: `push-sffi-v2-authority` is red on unmodified origin/main

With defect 4 fixed the C-runtime gate passes and the next BLOCKING push-tier
gate fails instead:

```
sffi-v2-authority: FAIL — 3 of 46 guard(s) failed
push-must-check: BLOCKING gate push-sffi-v2-authority failed (exit 1)
```

Pre-existing offenders, recorded here as vcs.md requires before any step-over:

| audit | file it reads | verdict |
|---|---|---|
| `bootstrap-probe-args-sffi-authority.shs` | `src/app/cli/bootstrap_probe_args.spl` | `@unsafe(reason, capabilities: [ffi])` expected 1, actual 0; `rt_get_args` unsafe-wrap expected 1, actual 0 |
| `interpreter-eval-ast-sffi-authority.shs` | `src/app/interpreter/ffi/ast_ffi.spl` | `unsafe_tagged_declarations` expected 29, got **0** |
| `test-codegen-quick-sffi-authority.shs` | `src/app/compile/test_codegen_quick.spl` | `local_raw_extern_declarations` expected 0 got 1; result-lift import/call and error arm each expected 1, got 0 |

This is **not** platform-specific and **not** caused by this change: none of the
five files in this commit is read by any of the three audits, and
`src/app/interpreter/ffi/ast_ffi.spl` at `1bd13da6125` contains bare
`extern fn rt_ast_*` declarations with zero `@unsafe(` tags — the audit expects
a migration that is not in the tree. "expected 29, got 0" is a whole missing
migration, not a drifted count.

This matches the caveat already in `.claude/rules/vcs.md` ("on unmodified
`origin/main` the hook already ends BLOCKING gate ... failed ... pushes are
therefore routinely made with `--no-verify`, which nullifies every guard").
This branch was pushed with `--no-verify` for exactly that reason, after
confirming the two gates this change is actually accountable for —
`push-c-runtime-compiles` (red before this change, green after) and the
workspace root guard — pass.

## Where the lane actually stops on macOS: Stage 2 sanity (two independent blockers)

With defects 1-3 fixed, Rust authority publication succeeds and **Stage 2 builds
a real binary**:

```
Build complete: 834 compiled, 0 cached, 0 failed
  Binary: build/bootstrap/stage2/aarch64-apple-darwin/simple (136387 KB)
  Time: 815.6s compile + 11.0s link = 826.6s total
```

It is then rejected by the shared bootstrap compiler sanity:

```
error: Stage 2 bootstrap compiler sanity failed
  rejected Stage 2 binary preserved: build/bootstrap/stage2/aarch64-apple-darwin/simple.rejected
FAIL — 1 check(s), stage stage2 failed (exit 2) with NO diagnostic text
```

`stage2-sanity.env` isolates it: `version_status=0`, `version_match_status=0`,
`unsupported_status=1` (the bootstrap CLI correctly refuses `run`),
`sha_stable_status=0` — and `frontend_smoke_status=1`, with
`frontend_smoke_bootstrap0_log_sha256=-` (the log was never written).

### Blocker A — the smoke driver hands the child procfs paths

`scripts/bootstrap/bootstrap-from-scratch.sh:1553-1556`:

```sh
frontend_owner_pid=$(perl -e 'print getppid') || return 1
exec 6<"${frontend_bootstrap0_log%/*}" 7<".../run-process-group-bounded-log.pl" 8<"$(command -v perl)"
BOOTSTRAP_STAGE3_PERL_DESCRIPTOR=/proc/$frontend_owner_pid/fd/8
BOOTSTRAP_STAGE3_BOUNDED_LOG_DESCRIPTOR=/proc/$frontend_owner_pid/fd/7
frontend_log_authority=/proc/$frontend_owner_pid/fd/6/${frontend_log##*/}
```

These are the same descriptor-pinned magic links as the Stage-3 lib, so the
coupling is **not confined to Stage 3** as this document's earlier section
assumed — it reaches Stage-2 admission. On a host with no procfs the child
cannot open any of the three, so it writes no log and reports raw status 1,
which is exactly the recorded evidence.

Note the shape of the port, since it is smaller than it looks: fds 6/7/8 are
**inherited** by the child, so the macOS spelling is plain `/dev/fd/N` rather
than a per-pid path. It is still a change to a deliberate security mechanism and
belongs in its own reviewed change, not this one.

### Blocker B — the Stage-2 binary SEGVs in `serialize_mir_function`

Independent of the harness, and the more serious of the two. Running the
preserved binary by hand on the sanity fixture:

```
$ build/bootstrap/stage2/aarch64-apple-darwin/simple.rejected native-build \
    --backend llvm -o /tmp/p2add_out \
    scripts/check/cert/redeploy_gate/fixtures/p2_add.spl
[build] native_cache 0/1 step 5/6 +1719ms dt=1006ms pending
build_rc=139
```

macOS crash report (`simple.rejected-2026-09-07-010218.ips`):

```
EXC_BAD_ACCESS (SIGSEGV), KERN_INVALID_ADDRESS at 0x0000000000000000
  simple.rejected 0x3dd390 compiler__mir__mir_json__serialize_mir_function
```

A null dereference reaching `src/compiler/50.mir/mir_json.spl:624`
(`serialize_mir_function`) during the `native_cache` step, on a 25-line fixture.
`--version` answers cleanly, which is the same shape as
`stage3_native_build_and_compile_segv_on_hello_world_2026-08-18.md` and exactly
why `check-stage-binaries-runnable.shs` refuses to treat `--version` as a pass.

This is a compiler defect, fixable in pure Simple, and it is what actually
blocks a macOS Stage-2 admission — fixing blocker A alone would only move the
failure one step later.

## Net position

- Rust seed, Rust authority publication, and the full 834-unit Stage-2 native
  build now work on macOS (defects 1-3 fixed here).
- Stage-2 **admission** does not: blockers A and B above.
- Therefore Stage 3, Stage 4 and every `--deploy` route remain unreachable on
  this host, and `bin/simple` stays pointed at the Rust seed. No binary was
  hand-copied into `bin/release/**`.

## Blocker B, diagnosed to the instruction

The Stage-2 binary **never** completes a `native-build` on macOS, and it fails
two different ways from the *same input*:

```
$ for i in 1 2 3 4; do simple.rejected native-build --backend llvm -o /tmp/zz_r zz_r.spl; done
run1 rc=1   run2 rc=1   run3 rc=139   run4 rc=139
```

Nondeterministic on a byte-identical fixture and a byte-identical binary. The
non-crashing runs are not better: they end

```
ERROR: 1 unit(s)
      reason: (none recorded — BUG in the producer: a non-OK unit must carry a diagnostic)
```

Minimal repro (any of these; the trigger is not input-specific, see below):

```
fn t() -> bool:
    true

fn main():
    print(5)
```

### The fault address resolves inside `serialize_mir_function`, not near it

`nm -n` on the binary brackets the faulting `imageOffset` 0x3dd390:

```
00000001003dce8c _compiler__mir__mir_json__serialize_mir_function   <- encloses
00000001003dd76c _compiler__mir__mir_json__escape_json_string
```

So it is genuinely in that function, +0x504 in — not a nearest-symbol
misattribution.

### What the instruction does

```
00000001003dd384   and  x24, x21, #0xfffffffffffffff8   ; strip the pointer tag
00000001003dd390   ldr  x20, [x24]                      ; <-- SIGSEGV, x24 == 0
```

and `x21` is set once, in the prologue, and never reassigned:

```
00000001003dcea0   mov   x20, x0          ; x20 = the `func` argument
00000001003dcea4   mov   w0, #0xf0
00000001003dcea8   bl    _rt_alloc        ; 240-byte copy of the struct
00000001003dceac   and   x8, x20, #0x7
00000001003dceb4   cmp   x8, #0x1         ; "is this a boxed pointer?"
00000001003dcebc   ands  x9, x20, #0xfffffffffffffff8
00000001003dcec8   csel  x8, x9, x0, ne   ; source = untagged arg, ELSE the fresh alloc
00000001003dcecc   csel  x21, x0, x20, ne ; x21   = the copy,      ELSE the raw argument
00000001003dced0   ldr   x9, [x8]         ; field copy begins
```

Two things follow, and together they explain both failure modes:

1. **When `func` is not a boxed pointer, `x21` becomes the raw argument value.**
   A nil (0) or small unboxed value then makes `x21 & ~7 == 0`, and the
   unguarded `ldr x20, [x24]` at +0x504 dereferences address 0. That is the
   SIGSEGV, and `KERN_INVALID_ADDRESS at 0x0000000000000000` matches exactly.
2. **In that same case the field-copy loop reads from `x0` — the memory
   `rt_alloc` just returned, still uninitialized.** Whether the following 240
   bytes of heap garbage steer the run into the crash or into the silent
   `ERROR: 1 unit(s)` is what makes the outcome vary between runs of the same
   input. The nondeterminism is a symptom of the same defect, not a separate
   race.

So `serialize_mir_function` is reached with a `func` that is not a boxed object.
The call sites are `src/compiler/60.mir_opt/mir_opt/mod.spl:842,852` (pass
before/after cross-check) and the `sha256_text(serialize_mir_function(...))`
sites in `verification_contract_bridge.spl` / `verification_call_manifest_finalizer.spl`.

This is a compiler defect in argument boxing on aarch64-apple-darwin, not a
logic error in `mir_json.spl` — the Simple source dereferences nothing. It is
fixable in pure Simple/codegen, and it is the true gate on a macOS Stage-2
admission: blocker A only decides which error you see first.

Related prior art worth reading before attacking it:
`class_instances_copy_on_bind_and_for_loop_drops_mutation_2026-08-04.md` and
`method_call_on_result_returns_garbage_sentinel_2026-09-06.md`.

## Correction: blocker A is NOT a small port (verified at the mechanism level)

An earlier section of this document guessed that because fds 6/7/8 are
inherited, the macOS spelling would be plain `/dev/fd/N`. That is wrong, and
the consumer shows why. `scripts/check/cert/redeploy_gate/candidate_frontend_admission.shs`
does three things with those values:

- `candidate_frontend_procfd()` (`:35-37`) *requires* the literal shape
  `/proc/<pid>/fd/<n>` and returns 126 otherwise — the admission is defined in
  terms of procfs, not in terms of "some path to a descriptor".
- it **executes** `"$BOOTSTRAP_STAGE3_PERL_DESCRIPTOR" "$BOOTSTRAP_STAGE3_BOUNDED_LOG_DESCRIPTOR"`,
  i.e. runs a binary through its descriptor path and feeds it a script through
  another one.
- it builds log and receipt paths as `$bounded_parent/$bounded_leaf` where
  `bounded_parent` is a **directory** descriptor path (`:47`,
  `candidate_frontend_procfd_leaf` at `:38-40`).

The third one is the wall. `/proc/<pid>/fd/<n>/<leaf>` — resolving a name
*through* a directory descriptor as an ordinary path — has no macOS equivalent.
Apple's `/dev/fd` is fdesc: `/dev/fd/N` re-opens a file, and directory
traversal through it is not supported. There is no spelling of this mechanism
on macOS; it needs a different one (an `openat`-based helper, or dropping
directory pinning), which is a redesign of a deliberate security property.

The same file also uses `sha256sum` (`:33`), which does not exist on macOS
(`shasum -a 256`) — a second, independent macOS gap in the same admission path.

**Consequence.** Stage-2 admission on macOS is blocked for a reason that is
independent of blocker B: even with the compiler defect fixed, the sanity
harness cannot produce admissible frontend evidence on a host without procfs.
Both must be resolved before any macOS `--deploy` is possible, and blocker A is
a design decision rather than a portability fix.

## The Stage-4 direct lane: four gates cleared, stopped at a real C-bundle gap

Because Stage-2 admission is unreachable (blockers A and B), the deploy attempt
switched to the documented macOS Stage-4 ladder
(`doc/03_plan/compiler/bootstrap/stage4_macos_deploy_2026-07-25.md`): drive the
seed directly with `SIMPLE_BOOTSTRAP_STAGE4=1`, `--runtime-bundle
core-c-bootstrap --entry-closure --mode one-binary --entry src/app/cli/main.spl`.
That lane needs no admission receipt, no procfs, and no Stage-2 binary.

**It compiles.** All ~1,600 modules of the full CLI closure build on macOS. Every
failure below is at link/validation time, and each one was a real defect:

| # | Gate | Verdict |
|---|---|---|
| 1 | Stage-4 C-provider symbol validation | `unexpected undefined [_tlv_bootstrap]` — **fixed** |
| 2 | macOS system-owner probe | `Undefined symbols: _rt_string_len ... _borrow_string` — **fixed** |
| 3 | Stage-4 archive core duplicate check | ``defines `rt_text_is_ascii` 2 times`` — **fixed** |
| 4 | (same, remaining two names) | `rt_text_to_upper_ascii`, `rt_text_to_lower_ascii` — **fixed** |
| 5 | Stage-4 requested-symbol ownership | **NOT fixed — see below** |

### Gate 1 — `_tlv_bootstrap`

`nm -u` on `stage4_c_providers/runtime_timestamp.o` lists exactly two undefined
symbols: `_clock_gettime` and `__tlv_bootstrap`. `STAGE4_C_TIME_UNDEFINED`
allowed only the first. clang emits `_tlv_bootstrap` into any Mach-O object
declaring a thread-local, and `runtime_timestamp.c:15` defines
`RT_TIME_THREAD_LOCAL` as `_Thread_local`, so every macOS build of that provider
references it; dyld resolves it. Fixed with `STAGE4_C_PERMITTED_UNDEFINED`,
subtracted from `unexpected_undefined` only — permitted, never required.

### Gate 2 — the probe's `-U` list was one name short

`validate_stage4_macos_system_ownership` passed `-Wl,-U,_rt_string_data` and
`-Wl,-U,_rt_string_new`, while both `STAGE4_C_SQLITE_UNDEFINED` and
`validate_stage4_system_library_ownership` list **three** runtime-owned names.
`_rt_string_len` was missing, so `_borrow_string` in `runtime_sqlite.o` failed
the strict probe on every macOS Stage-4 link. The stale comment said "these two
ABI names". Fixed by adding the third.

### Gates 3-4 — a real dual implementation, resolved without picking a winner

`runtime_native.c` and `runtime_simd_case.c` both define `rt_text_is_ascii`,
`rt_text_to_upper_ascii` and `rt_text_to_lower_ascii`, unguarded, so
`libsimple_runtime.a` carried three duplicate definitions. They are **not**
interchangeable:

- nil / non-string: `runtime_native` returns 0, `runtime_simd_case` returns 1
  ("vacuously ASCII");
- `runtime_native` retries through `rt_string_promote_raw_receiver()`; the SIMD
  file has no promotion path;
- the SIMD converters allocate `RtCoreStringSimd` and return a pointer tagged
  `RT_VALUE_TAG_HEAP_SIMD` — a different heap representation.

Deleting either changes runtime string semantics product-wide, so neither was
deleted. The SIMD entry points are now behind `SPL_SIMD_TEXT_CASE_PROVIDER`,
default off: incumbent behaviour is bit-for-bit unchanged, the SIMD dispatch
machinery is preserved for whoever finishes the lane, and the adoption
conditions are written at the guard.

### Gate 5 — six symbols have no C implementation (OPEN, real gap)

```
Build failed: Stage4 requested symbols have no archive owner:
  rt_hosted_select_surface, rt_mmap_raw, rt_numeric.f64,
  rt_sdl2_present_rgba, rt_webgpu_destroy_surface, rt_webgpu_shutdown
```

Measured against the authority archives:

| symbol | `libsimple_native_all.a` | C runtime | source |
|---|---|---|---|
| `rt_hosted_select_surface` | defined (T) | — | `src/runtime/hosted/select.rs` |
| `rt_webgpu_destroy_surface` | defined (T) | — | `src/runtime/hosted/webgpu.rs` |
| `rt_webgpu_shutdown` | defined (T) | — | `src/runtime/hosted/webgpu.rs` |
| `rt_mmap_raw` | — | — | header decls only (`unix_common.h`, `platform_win.h`) |
| `rt_sdl2_present_rgba` | — | — | `runtime_audio.c` / `runtime.h`, not compiled in here |

This is not a validator bug and not fixable by relaxing a gate. Three symbols
exist **only** in the Rust runtime, which `--runtime-bundle core-c-bootstrap`
deliberately does not link; two have no compiled definition at all on this
platform. `SIMPLE_NO_STUB_FALLBACK=1` and the fabricated-stub ratchet correctly
forbid papering over them.

Note this differs from the 2026-07-25 deploy, which used the same bundle and
succeeded: the entry closure from `src/app/cli/main.spl` has since grown
webgpu / hosted-surface / SDL2 call paths with no C-side backing. Closing it
means implementing those six in the C runtime (or moving them out of the CLI
closure) — tracked by `doc/08_tracking/c_migration/`.

`rt_numeric.f64` deserves its own look: a `.` in an extern symbol name is not a
valid C identifier and looks like a lowering defect rather than a missing
provider.

### Gate 5, characterised: three distinct causes, all needing a decision

Measured against the archives the lane actually links:

- **`rt_hosted_select_surface`, `rt_webgpu_destroy_surface`, `rt_webgpu_shutdown`**
  are defined (`T`) in `libsimple_native_all.a` — the Rust runtime. The
  `hosted` / `all` / `rust-runtime` bundle (`NativeRuntimeLane::…`,
  `config.rs:47-52`) links that archive, so switching bundles would resolve
  these three. That changes what a Stage-4 binary *is* (Rust runtime rather
  than the C bootstrap core), which is a deliberate design axis, not a flag to
  flip in passing.

- **`rt_mmap_raw`** (`unix_common.h:365`, `platform_win.h:522`) and
  **`rt_sdl2_present_rgba`** (`runtime_sdl2.c:759`) exist in C and compile
  cleanly here — SDL2 IS installed (`/opt/homebrew/include/SDL2/SDL.h`), and
  `runtime_sdl2.c` is not among the 6 files the C-runtime gate skips. They are
  simply **not in the `core-c-bootstrap` bundle**, which carries 23 objects out
  of the 85 non-vendor `.c` files in `src/runtime/`. That 23-file set is the
  minimal bootstrap core by design, and `runtime-source-list-parity` polices it.
  Neither archive the lane links defines them, so no bundle choice fixes these
  two: either the CLI entry closure must stop reaching SDL2/mmap paths, or the
  core bundle must grow.

- **`rt_numeric.f64`** is a different animal. `libsimple_native_all.a` carries
  30 `rt_numeric*` symbols — `rt_numeric_add_f64`, `rt_numeric_contains_u64`
  and so on — all spelled with underscores. `rt_numeric.f64` contains a `.`,
  which is not a valid C identifier and cannot name any provider. This is a
  lowering/naming defect, not a missing implementation, and it is worth
  chasing independently of the bundle question.

**Net:** the deploy is blocked on a design decision (which runtime bundle a
macOS Stage-4 CLI should carry, and whether the CLI closure may reach GUI
paths), plus one real defect (`rt_numeric.f64`). It is no longer blocked on
anything that can be fixed by running the build differently.

## What "trim the CLI entry closure" actually requires (traced)

The six symbols are not one problem. Traced to their declaring Simple modules
and from there to what drags those modules in:

| symbol | declared in | pulled in by |
|---|---|---|
| `rt_sdl2_present_rgba` | `src/lib/nogc_sync_mut/io/window_sffi.spl` | **`src/lib/nogc_sync_mut/io/__init__.spl`** |
| `rt_hosted_select_surface` | `src/lib/nogc_sync_mut/sffi/host.spl` | **`src/lib/nogc_sync_mut/sffi/__init__.spl`** |
| `rt_webgpu_shutdown`, `rt_webgpu_destroy_surface` | `src/lib/nogc_sync_mut/gpu/engine2d/webgpu_sffi.spl` | `webgpu_surface.spl`, `webgpu_session.spl`, `backend_webgpu.spl` |
| `rt_mmap_raw` | `src/compiler/99.loader/smf_mmap_native.spl` | **not trimmable — see below** |
| `rt_numeric.f64` | — | malformed name, separate defect |

**The GUI leak is through package `__init__` hubs.** `io/__init__.spl` re-exports
`window_sffi`, and `sffi/__init__.spl` re-exports `host`. So *any* `use std.io…`
or `use std.sffi…` anywhere in the CLI closure drags the SDL2 and hosted-surface
extern declarations in with it, whether or not a single one is ever called. This
is the same shape as the previously recorded `app.io.mod` hub blow-up. Trimming
therefore means changing what those two hubs re-export — a stdlib-package change
with a wide blast radius (every consumer that resolves `Window`-family names
through the hub), not an edit to `main.spl`.

**`rt_mmap_raw` cannot be trimmed and is a different bug.** It is the SMF
loader's mmap (`src/compiler/99.loader/smf_mmap_native.spl`), core compiler
functionality that belongs in the CLI. Its C definition is
`platform/unix_common.h:365`, reached only through `platform/platform.h`, which
is included by exactly one translation unit — `src/runtime/runtime.c:35` — and
`runtime.o` is **not** among the 23 objects in the `core-c-bootstrap` archive.
So this symbol needs the bundle to carry its provider; no closure change can
fix it.

**Plan, in dependency order:**

1. Add the `rt_mmap_raw` provider to the core-c-bootstrap bundle (or split the
   raw-syscall wrappers out of `runtime.c` into a bundle-included unit). Must be
   done regardless of the trim, and updates `runtime-source-list-parity`.
2. Stop `io/__init__.spl` and `sffi/__init__.spl` re-exporting the GUI SFFI
   modules; fix the consumers that relied on hub resolution.
3. Confirm nothing in the CLI closure reaches `webgpu_surface` / `webgpu_session`
   / `backend_webgpu` once (2) lands.
4. Chase `rt_numeric.f64` independently — a `.` cannot name a C provider.

Each iteration costs a full Stage-4 rebuild (~50 min), so these should be
batched into one change rather than verified one at a time.

## Gate 5 resolved to two remaining defects, with a 60-second reproducer

Five of the six symbols were half-backed boundaries in the C core and are fixed
(webgpu teardown, SDL2 present, hosted selector, raw mmap — see the commit).
What is left is `rt_numeric.f64`, and running it down produced two distinct
defects plus a fast reproducer. Build this with
`--runtime-bundle core-c-bootstrap` and the link fails in about a minute:

```
fn dotp(a: [f64], b: [f64]) -> f64:
    var acc = 0.0
    var n = a.len()
    if b.len() < n:
        n = b.len()
    var i = 0
    while i < n:
        acc = acc + a[i] * b[i]
        i = i + 1
    acc
```
```
Undefined symbols for architecture arm64:
  "_rt_numeric.f64", referenced from: ..._dotp in mod_0.o
```

### Defect A — the emitted kernel name is malformed

The SIMD dot-reduction lowering names its kernel `rt_numeric_dot_f64`
(`pipeline/lowering.rs:1290-1292`), which is defined (`T`) in
`libsimple_native_all.a` and the Rust `libsimple_runtime.a`. What reaches the
object file is `rt_numeric.f64` — the name split at `_dot_`, this backend's
escape for a `.` inside a mangled Simple identifier, into owner `rt_numeric` +
member `f64`. Here `_dot_` is literal: it is a dot *product*.

**The producing site was not found, and four candidates are ruled OUT by
instrumentation, not by reading:** `split_enum_qualified_name`
(`mir/lower/lowering_expr_call.rs`), and `resolve_call_target`, `resolve_name`
and `resolve_method_call_static` (`pipeline/native_project/mangle.rs`) were each
given an `eprintln!` on any name containing `numeric`, rebuilt, and re-probed —
**none of them ever sees such a name**. Guards added there were therefore
reverted rather than left in as unverified edits. `SIMPLE_DUMP_MIR` produces no
output on this path either, so `codegen/common_backend.rs` is not the lane the
native build uses. Whoever picks this up starts from a working 60-second
reproducer and four eliminated suspects.

### Defect B — the core-C lane has no f64 reduction kernels, and their ABI is not the Rust one

`rt_numeric_sum_f64` and `rt_numeric_dot_f64` exist only in the Rust runtime,
which `core-c-bootstrap` does not link, so the lowering's rewrite is
unsatisfiable in this lane even with the name spelled correctly.

C implementations were written, measured, and then **removed** rather than
shipped. Two measurements say the call ABI is not the Rust `RuntimeValue` one:

| version | `sumf([1.5, 2.5])` |
|---|---|
| returns boxed `rt_value_float(acc)` | `2.14e-315` — the returned tagged pointer read back as a raw double |
| returns raw `double acc` | `2.5` — a real double, but only the last element |

So the call site wants a raw `f64` return (not a boxed value), and reading
elements with `rt_array_get` + `rt_core_as_float` does not recover them —
consistent with the Rust lane's `pack_f64_array` packed representation rather
than tagged slots.

They were removed because a wrong `sum`/`dot` is worse than a link error: these
kernels are substituted for *every* f64 accumulation loop, so silently wrong
arithmetic would reach `Embedding.dot` (search/embeddings) and the spreadsheet
formula engine with nothing to signal it. Getting this right needs the packed
f64 array ABI pinned down first, with a behavioural test alongside
`src/runtime/test/rt_core_exports_behaviour_selfcheck.c`.

## Two findings that change what "finish the deploy" means

### Native f64 accumulation is wrong in the core-C lane (new, reproducible)

Refusing the reduction rewrite (see the `SIMPLE_NO_RUNTIME_NUMERIC_KERNELS`
knob added to `classify_hir_simd_reduction`) gets the link past
`rt_numeric.f64` — and reveals that the *plain loop* is also wrong:

```
fn sumf(a: [f64]) -> f64:
    var acc = 0.0
    var i = 0
    while i < a.len():
        acc = acc + a[i]
        i = i + 1
    acc
```

| lane | `sumf([1.5, 2.5])` |
|---|---|
| seed interpreter (`simple run`) | **4.0** — correct reference |
| native, core-c-bootstrap, kernels ON | `2.5` (kernel ABI mismatch) |
| native, core-c-bootstrap, kernels OFF | **`NaN`** |

and the dot-product variant returns `0.0` where the interpreter gives `11`.

So f64 accumulation in the native core-C lane is broken *independently of the
kernels*. This is the concrete, minimal case behind the comment already sitting
in `src/lib/common/search/types.spl`:

```
fn dot(other: Embedding<D>) -> f64:
    """f64 dot product. UNRELIABLE on this repo's backends — see header."""
```

That file works around it with `dot_fixed` / `l2_sq_fixed` (integer fixed-point,
"reliable path"). The comment is now backed by a reproducer and a reference
value.

**This is the reason a Stage-4 deploy should not be finished today.** A
deployed compiler whose f64 sums produce `NaN` is worse than the current state,
in which `bin/simple` is an honest Rust seed. Fix the f64 native path first.

### Gate 6: the runtime capsule defines owner-provided symbols strongly

Past gate 5, the link reaches a further macOS gate:

```
Build failed: Stage4 runtime capsule defines owner-provided runtime symbols
STRONGLY (the outer runtime could not override them): _rt_actor_join,
_rt_alloc, _rt_array_get, ... (several hundred)
```

Not one boundary this time but the capsule's whole symbol set, i.e. a
link-architecture expectation about which archive owns what and how overrides
work — and Mach-O's archive-member selection and weak-symbol semantics differ
from ELF's, which is exactly the sort of thing a lane that has never run on this
platform gets wrong. Untouched here.

## Status summary

| stage | macOS |
|---|---|
| Rust seed compiles | **fixed** (was E0609) |
| C runtime compiles / push gate | **fixed** (was FAIL, now PASS 129 files) |
| Rust authority publication | **fixed** (GNU `stat -Lc`, unconditional `/proc/self/stat`) |
| Stage 2 native build | works — 834 units, 0 failed |
| Stage 2 admission | blocked: procfs directory magic-links + `serialize_mir_function` SEGV |
| Stage 4 compile (full CLI closure) | works — ~1,600 modules |
| Stage 4 link gates 1-5 | **fixed** |
| Stage 4 link gate 6 | open (runtime capsule symbol strength) |
| native f64 correctness | **broken** — blocks deployment on its own |


## Re-triage 2026-11-04 (release/1.0.0 `fb18c371767`, aarch64-apple-darwin M4)

Source-level re-check only; the bootstrap was NOT re-run by this triage (a
separate lane owns it).

**Resolved, with evidence:**
- Seed compile (defect 1): `src/compiler_rust/runtime/src/cache_host_authority_v1.rs:196-206`
  now uses `st_mtime_nsec`/`st_ctime_nsec` in every arm; no `st_mtimespec`
  remains. The bootstrap lane on this host built the Rust seed and a Stage-2
  binary from it (`/private/tmp/lane1-out/s2b/stage2/aarch64-apple-darwin/simple`,
  log `/private/tmp/lane1-out/s2b.log`, 2026-11-04T05:41Z).
- Stage-2 authority (defects 2-3): `authority.shs` gates its `/proc` reads on
  `[ -r /proc/self/stat ]` / `[ -r /proc/$$/stat ]` (e.g. :2897, :3325) and
  `manifest-verify.shs:645-676` falls back to `/dev/fd/N` for fd *writes* and a
  non-procfs pid read.
- That lane's Stage-2 sanity failure is NOT this bug: the frontend smoke was
  refused by the host memory reserve (`10615 MiB ... below the 12288 MiB reserve`,
  s2b.log:55), not by procfs or a SEGV.

**Still OPEN (unchanged design gap):** Stage-3/4 manifest verification remains
descriptor-pinned through procfs. `manifest-verify.shs` still has 24 `/proc`
references (e.g. :733-755 bound map via `/proc/<pid>/fd/7|9`, :877-930 manifest
re-open via `/proc/<pid>/fd/8` compared with GNU `stat -Lc '%d %i %f %s'`), and
`authority.shs:264-332` (directory-magic-link snapshot) requires
`/proc/[pid]/fd/N`. Across the directory: authority 18, memory-admission 10,
self-test 8, manifest-write 7, sanity 5, command-snapshot 5. These paths fail
closed on macOS/BSD. The file's own comment (:645-650) records why a `/dev/fd`
substitution is wrong for READ views (dup-not-reopen semantics defeat the
re-open-and-compare proof), so this was deliberately not patched here: it needs
an owner decision on the non-procfs pinning mechanism (e.g. `fstat` of the
held fd via a helper vs. `F_GETPATH` on Darwin). BSD: FreeBSD without
`linprocfs` has the identical gap.

## 2026-11-04 (later): Option 1 implemented — portable open-fd identity helper

Owner decision: Option 1 (compare the OPEN fd's identity against a fresh stat of
the path). Implemented in `scripts/check/lib/bootstrap-stage3/manifest-verify.shs`:

- `bootstrap_stage3_fd_identity N` — `dev ino mode_hex size` of an fd this shell
  holds. Linux: unchanged GNU `stat -Lc '%d %i %f %s' /proc/<pid>/fd/N`; the three
  Linux manifest re-open sites (old `:877`, `:891`, `:915`) now call it with the
  byte-identical command, so the `[ "$3" = 8100 ]` raw-mode check and all Linux
  strength are unchanged.
- `bootstrap_stage3_fd_stamp N` + `bootstrap_stage3_fd_matches_path N PATH STAMP` —
  stamp (`dev ino mode size mtime_ns ctime_ns`) taken right after `exec N<path`,
  later compared against BOTH a fresh fstat of the fd and a no-follow lstat of the
  path. 0 = same unchanged file; 1 = renamed over / removed / modified after open;
  2 = cannot determine (unknown OS, missing tool, closed fd) — never a pass.
- Non-procfs backend is `fstat(2)` on the inherited fd via the tool-authority-pinned
  python3 the portable lane already requires. NOT `stat -L /dev/fd/N`: measured on
  this Darwin 25 host it reports the fdesc device (`1820675567`) for `st_dev`
  instead of the file's (`16777232`); on FreeBSD `/dev/fd/N` for N>2 exists only
  with `fdescfs` mounted. fstat has neither dependency, so Darwin and FreeBSD/
  NetBSD/OpenBSD/DragonFly share one arm; any other OS returns 2 (fail closed).
- Wired into the portable (non-procfs) lane: the bound map (fd 9) and the manifest
  (fd 8) are stamped at open and re-checked after the positioned-read seal
  (`portable-authority-{map,manifest}-fd-{stamp,identity}`).
- Fixtures: `sh scripts/check/check-bootstrap-fd-identity.shs --selftest` —
  `PASS — 14 fixture(s) checked on Darwin arm` (same file PASS; rename-over FAIL;
  same-size in-place modify FAIL; removed FAIL; missing stat/python tool ERROR;
  closed/malformed fd and empty stamp ERROR).

**What Stage 3 on macOS/BSD still needs (NOT solved by an fd-identity helper):**
1. Capsule mode: `manifest-verify.shs` refuses `BOOTSTRAP_STAGE3_DESCRIPTOR_CAPSULE=1`
   without procfs (`portable-descriptor-capsule-not-supported`), and
   `bootstrap-stage3-provenance-verifier.sh:~198` sets it for the
   Stage-2-parent-trust-root entry — i.e. the fresh Stage-2 -> Stage-3 route.
2. Cross-process descriptor transport: the perl shared runner hands every input to
   the verifier as `/proc/<pid>/fd/N` (validated by `expr` in manifest-write,
   sanity, command-snapshot, provenance-verifier), and `authority.shs:264-332`
   reads descriptors owned by ANOTHER pid plus `/proc/<owner>/stat` field 20 for
   owner liveness. A child cannot address a parent's fd without procfs; this needs
   an inherit-the-fd protocol redesign, not an identity helper.
3. Pre-existing, unrelated, observed on this host while testing: the provenance
   self-test stops at `bootstrap_stage3_seed_inputs_fingerprint` (empty ABI
   policy), and `check-bootstrap-portability.shs` fails its process-lock fixture;
   both fail identically without this change.

## 2026-11-04 (inheritfd): inherited-descriptor protocol on the VERIFIER side

Status: **fix-implemented for the verifier; producer side still OPEN** (Stage 3
on macOS/BSD remains blocked — see "Still open" below).

Implemented in `scripts/check/lib/bootstrap-stage3/authority.shs`:

- New descriptor spelling `fd:N` = "descriptor N inherited into the validating
  process". `bootstrap_stage3_inherited_fd_verify` checks `dev ino mode` by
  `fstat(2)` on the inherited fd and hashes by `pread(2)` from offset 0 (immune
  to the offset shared with the parent); a size/mtime/ctime change during the
  hash is a mismatch; directories are identity-only. No procfs, no `/dev/fd`.
- `bootstrap_stage3_validate_descriptor_map` accepts the map itself as `fd:N`
  and per-role `fd:N` entries. The `/proc/<owner>/fd/N` path is byte-for-byte
  unchanged, so Linux keeps its strength; `fd:N` on Linux uses the same
  fstat/pread proof held by the verifier itself (equal or stronger).
- Owner liveness: `bootstrap_stage3_owner_matches PID STAMP`. Linux = the same
  `/proc/<pid>/stat` field-20 comparison. Darwin/BSD = `kill -0` plus the
  launch stamp from `ps -o lstart=` (epoch seconds). Residual window: pid
  reuse inside the owner's own start second (1 s resolution); content is still
  pinned by the inherited fd. Unknown OS → exit 2, never a pass.
- Fixtures: `sh scripts/check/check-bootstrap-fd-identity.shs --selftest` →
  `PASS — 33 fixture(s) checked on Darwin arm` (inherited child match;
  shared-offset; wrong sha/ino FAIL; rename-over FAIL via path check while the
  fd still pins the inode; same-size modify-after-open FAIL; dir identity;
  not-inherited ERROR; unknown OS ERROR; owner live/dead/reused; end-to-end
  map validation in a child with map + inputs on inherited fds, plus reused
  owner / bad payload digest / bad external sha FAIL).
  `check-bootstrap-positioned-authority.py`: 36 tests OK before and after.

**Still open (why Stage 3 is not yet runnable on macOS):**
1. Producer: `bootstrap-stage3-shared-runner.pl` still writes
   `/proc/<pid>/fd/N` descriptors (:1158, :1175) and `proc_start_ticks`
   (:1402). It must write `fd:N`, clear FD_CLOEXEC on those handles before
   exec (perl sets CLOEXEC above `$^F`), and record
   `bootstrap_stage3_process_start_stamp` as the owner stamp. Note
   `$F_DUPFD_CLOEXEC = 1030` (:16) is the Linux value (Darwin: 67).
2. The runner also depends on Linux-only primitives with no Darwin equivalent:
   exec through `/proc/self/fd/N` (no `fexecve`), O_TMPFILE +
   `linkat` via `/proc/self/fd` (`link_anonymous_final` :447), and opening
   leaves through a directory descriptor path (`/proc/self/fd/N/leaf`).
3. Capsule mode stays refused without procfs
   (`portable-descriptor-capsule-not-supported`, manifest-write/verify) because
   ~15 capsule sites (sanity.shs:27, manifest-write :44/:57/:142/:339,
   manifest-verify :1852-1934, authority capsule sites) address
   `/proc/<pid>/fd/<dir>/<leaf>`; lifting the refusal before the producer
   writes `fd:N` would be a capability-free pass, so it remains fail-closed.
4. Pre-existing, not touched: `check-bootstrap-portability.shs` process-lock
   fixture ("TERM successor acquired while worker survived") and the
   provenance self-test empty seed ABI policy — neither blocks the fixtures here.

Stage-3 command once an admitted Stage 2 exists (it will still stop at the
producer gap above until item 1 lands):
`sh scripts/bootstrap/resume-stage3-from-admitted.sh <admitted-stage2-output-dir>`
(e.g. `/private/tmp/boot2-out/s2`).

## 2026-11-04 (runnerport): premise correction — the perl shared runner is not on the macOS route

Status: **no code change; the "producer side" items above do not gate macOS Stage 3.**
Source-traced at `b77b1631b9a` (release/1.0.0); no Stage 3 run was attempted.

- `scripts/check/lib/bootstrap-stage3-shared-runner.pl` is reached only through
  `bootstrap_stage3_run_evidenced` (`scripts/check/lib/bootstrap-stage3/runner.shs:4`),
  which refuses any other platform: `[ "$BSTAGE3_RUN_ARCHITECTURE" = x86_64-unknown-linux-gnu ] || return 64`
  (`runner.shs:40`) and requires `BSTAGE3_RUN_SYSTEMD_RUN`/`SYSTEMCTL`/`CGROUP_ROOT`.
  The runner itself validates a systemd unit plan with `exit_type=cgroup` and an
  active-cgroup receipt (`shared-runner.pl:658-847`), and its directory walks use
  Linux `syscall` numbers (`:19-20`, dies "unsupported syscall architecture" elsewhere).
- Its only caller is `bootstrap-stage23-coordinator.pl:568`, which no script under
  `scripts/` or `src/` invokes (only `test/01_unit/scripts/bootstrap_stage3_*runner*_test.shs`).
  That lane is a Linux-x86_64 systemd lane on every OS, not a macOS path.
- The macOS Stage 3 route is `scripts/bootstrap/resume-stage3-from-admitted.sh`
  Darwin branch (`:1057-1083`): `process-tree-rss-watchdog.pl` -> 
  `scripts/bootstrap/lib/stage3-native-build-worker.sh` (its only `/proc` use,
  `:134`, is inside `*-linux-*`), then in-process `bootstrap_stage3_write_manifest`
  + `bootstrap_stage3_verify_manifest` (`:1401-1404`). It never sources the perl
  runner and never sets `BOOTSTRAP_STAGE3_DESCRIPTOR_CAPSULE=1` (only
  `bootstrap-stage3-provenance-verifier.sh:198,356` do, and that verifier is
  referenced only by the runner/runner.shs lane).
- Therefore porting the runner's `/proc/<pid>/fd/N`, `proc_start_ticks`,
  O_TMPFILE+linkat and `/proc/self/fd` exec to Darwin would not unblock anything:
  it would still stop at systemd/cgroup validation and at `runner.shs:40`. A port is
  only meaningful together with a Darwin containment backend for that lane, which is
  an owner design decision (no systemd/cgroup on Darwin/BSD), not a bug fix.
- The capsule refusal (`portable-descriptor-capsule-not-supported`) stays fail-closed;
  nothing on the macOS route reaches it.

What actually gates macOS Stage 3 today: an admitted Stage 2 (lane1 runs on this host
were built but refused by the 12288 MiB sanity memory reserve,
`/private/tmp/lanes/stage_artifacts.txt`), then the non-capsule manifest
write/verify on Darwin, which is so far verified only by fixtures, not a real run.

Stage-3 resume command once an admitted Stage 2 exists:
`sh scripts/bootstrap/resume-stage3-from-admitted.sh <admitted-stage2-output-dir>`
(e.g. `/private/tmp/boot2-out/s2`).

## Re-triage 2026-11-07: owner decision already implemented; residual is the descriptor capsule

Owner decision (2026-11-07): pin descriptors by fstat dev+inode identity,
keeping re-open-and-compare. Checked on release/1.0.0 `5392e57a49a`: that
mechanism has been in the tree since 2026-11-04. The 2026-11-04 re-triage above
was written before it landed, so its claim that `:877-930` is GNU-stat-only is
stale.

- `f6c03cbc837` and `62f9fed02aa` added `bootstrap_stage3_fd_identity`,
  `bootstrap_stage3_fd_stamp` and `bootstrap_stage3_fd_matches_path` in
  `scripts/check/lib/bootstrap-stage3/manifest-verify.shs`. On Linux these use
  procfs plus GNU `stat -Lc`. On Darwin and the BSDs they use `fstat(2)` on the
  held fd and `lstat(2)` on the path. They do not use `stat -L /dev/fd/N`,
  because on Darwin that reports the fdesc device as st_dev (measured; see the
  comment at `:686`).
- Without procfs, `verify_manifest_impl` takes the portable arm for the bound
  map (fd 9) and the manifest (fd 8): open, stamp, read, then
  `fd_matches_path`.
- Selftest `sh scripts/check/check-bootstrap-fd-identity.shs`:
  `PASS — 33 fixture(s) checked on Darwin arm`. It includes these negative
  cases: renamed-over, modified-after-open, path-removed, inherited-renamed-over,
  closed-fd and missing-tool.

**Still OPEN (the real residual):** with `BOOTSTRAP_STAGE3_DESCRIPTOR_CAPSULE=1`,
the portable arm refuses with `portable-descriptor-capsule-not-supported`.
Three places set it unconditionally:
`bootstrap-stage3-shared-runner.pl:1184` and
`bootstrap-stage3-provenance-verifier.sh:198,356`. The Perl runner hands every
helper over as `/proc/<parent_pid>/fd/N` and pins the owner with
`proc_start_ticks`. Porting it means redesigning the capsule protocol:
pass held fds plus fstat stamps instead of procfd paths, and stamp the owner
without `/proc/<pid>/stat`. That is a separate task. A blanket swap of
`/proc` for `/dev/fd` is not acceptable here.

Not part of this gap: the path-shape validators (`expr ... '/proc/...'`) in
sanity, command-snapshot and manifest-write already reject unmatched shapes.
`/proc/meminfo`, `/proc/loadavg` and the PSS reads are memory and load metrics,
not identity checks. The `self-test.shs:606-640` fixtures run on Linux only.

## Capsule port scoping 2026-11-07: the requested fd-number handoff covers only part of it

Requested change: replace the `/proc/<pid>/fd/N` handoff in
`scripts/check/lib/bootstrap-stage3-shared-runner.pl` with an inherited fd
number plus a dev+inode identity check. Sorting the runner's procfd
dependencies into classes shows that this change covers only classes A and F:

| class | runner sites | portable? |
|---|---|---|
| A. descriptor handoff to consumers | `:1158`, `:1175`, `:1505`, `:1509` | yes: fd number plus `fd_stamp`, checked by `fd_matches_path` |
| B. owner identity `proc_start_ticks` | `:1096`, `:1170`, `:1402-1414` (dies with no procfs) | needs a non-procfs start-time source (`ps -o lstart` / sysctl KERN_PROC) |
| C. openat-style traversal through `/proc/self/fd/N/<part>` | `:115-139`, `:184-301`, `:338-342`, `:418`, `:451`; coordinator `:90` | **no**: core Perl has no `openat` or `O_PATH`, and this is the TOCTOU-free directory walk |
| D. exec authority (`payload_exec`/`runner_exec` must be procfd) | `:826-827` | **no**: Darwin has no `fexecve` or exec-by-fd |
| E. reserved-fd probes | `:1713-1797` | partly: `/dev/fd/N` works for existence checks but not for stat identity |
| F. consumer path-shape validators | sanity, command-snapshot, manifest-write, authority (`:411`, `:491`, `:4225`, `:4416`) | yes: add an fd-number form alongside the procfd form |

If only A, B, E and F were ported, the runner would still die at the C/D
sites on Darwin. Changing C/D to path-based walks or exec would remove the
TOCTOU guarantee, which the rule against capability-removing workarounds
forbids. A faithful port needs native helpers first: an
`openat`/`fstatat` walker and an exec-by-held-fd strategy (a Simple/C SFFI
helper or a small pinned C tool). That is a design and implementation task in
its own right. Until it lands, the capsule lane still fails closed on macOS
and BSD, which is the safe failure mode. This bug stays open.

## Triage 2026-11-10 (p3-boot2 lane)

SUPERSEDED for this record's bootstrap-tooling scope, with residuals that
belong to other lanes (details below). Verified on work/p3-boot2-20261110
(base origin/release/1.0.0), one cycle, source + gate evidence only (a macOS
host is not reachable from this Windows lane and no macOS run is claimed):

- macOS seed-compile / C-runtime / authority-publish defects (1-4) and the
  Stage-2/Stage-4 build gates: fixed per this doc's own re-triangies
  (2026-11-04, 2026-11-07), which stand unmodified on this branch.
- Capsule-port classes C/D (fd-relative walk, exec-by-held-fd): the
  2026-11-07 "Capsule port scoping" section demanded native helpers first;
  owner decision (10) shipped them as `2e12cd1f450f` (2026-11-09) — pinned
  C helper `src/runtime/tools/stage3_fdwalk.c` (openat/O_NOFOLLOW walk,
  fexecve-style held-fd exec) wired into the shared stage3 runner.
  Gate: `sh scripts/check/check-stage3-fdwalk-helper.shs` ->
  `PASS — 1 check(s) executed, 0 failed [syntax-only: behaviour not run on
  MINGW64_NT-10.0-26300]` (behaviour checks are POSIX-host-only by design).
- Capsule mode without procfs still refuses fail-closed
  (`portable-descriptor-capsule-not-supported`,
  manifest-write.shs:134, manifest-verify.shs:799) — the deliberate safe
  state this doc endorses until the producer/protocol redesign is complete.

Residuals owned elsewhere (not this lane, not re-litigated):
- `serialize_mir_function` Stage-2 SEGV (blocker B) and native f64
  correctness: compiler/runtime lanes (src/compiler, src/runtime).
- Stage-4 gate 6 runtime-capsule Mach-O symbol strength: link-architecture
  owner lane.
- End-to-end macOS Stage-3 run: needs a macOS host; the doc's own re-triage
  states "a separate lane owns it".

---

## Triage 2026-11-10 (P3 compiler-seed lane, work/p3-seed-20261110)

Verdict: **STALE-BLOCKED (host-limited + owner design decision)**. Verified in
this worktree (base `origin/release/1.0.0`, 1504212d788b): the three landed
fixes are present — defect 1's Apple stat field names exist at
`src/compiler_rust/runtime/src/cache_host_authority_v1.rs:196-206`
(`st_mtime_nsec`/`st_ctime_nsec` arms); defects 2-4 live in
`scripts/check/lib/bootstrap-stage3/` and `src/runtime/`, outside this lane's
edit scope but reviewed as landed. The remaining Stage-3/4 manifest-verification
`/proc` coupling is, per this doc's own "Still OPEN" section, a deliberate
descriptor-pinning security property whose macOS port (`/dev/fd/N` semantics
differ) "needs a design decision rather than a substitution" — not a P3 code
fix, and unverifiable from a Windows host. No change made.

## Triage 2026-11-11 (lane boot10)

SUPERSEDED for this record's bootstrap-tooling scope, with the same
host-limited residuals the 2026-11-10 triage assigned to other lanes.
Verified on work/p3-boot10-20261111 (base origin/release/1.0.0), one cycle,
source + gate evidence only — a macOS host is not reachable from this Windows
lane and no macOS run is claimed:

- Defect 1 (seed E0609): `src/compiler_rust/runtime/src/cache_host_authority_v1.rs:196-206`
  uses `st_mtime_nsec`/`st_ctime_nsec` in every arm including the
  `cfg(any(target_os = "macos", target_os = "ios"))` one; the fixing commits
  `72b11296929` / `2cf4bb13366` / `478f4b1b093` are ancestors of this branch.
- Defects 2-3 (GNU-only `stat -Lc`, unconditional `/proc/self/stat`):
  `scripts/check/lib/bootstrap-stage3/authority.shs` gates its procfs reads
  (`if [ -r /proc/self/stat ]` at :353, :3059) and uses the repo
  `stat -c ... || stat -f ...` fallback idiom (e.g. :773-774, :3578-3580).
- Owner decision (2026-11-07) implemented: `bootstrap_stage3_fd_identity` /
  `bootstrap_stage3_fd_stamp` / `bootstrap_stage3_fd_matches_path` in
  `scripts/check/lib/bootstrap-stage3/manifest-verify.shs:692+` (landed
  `f6c03cbc837` + `62f9fed02aa`, both ancestors); capsule-port native helpers
  shipped as `2e12cd1f450f` — `src/runtime/tools/stage3_fdwalk.c` present
  (20031 bytes).

Honest host-limit note: the end-to-end macOS Stage-3 run
(`sh scripts/bootstrap/resume-stage3-from-admitted.sh <admitted-stage2-output-dir>`
on aarch64-apple-darwin with the ≥12288 MiB sanity memory reserve) remains
unverifiable from this Windows host; that grant belongs to the macOS-owning
lane per this doc's own re-triage ("a separate lane owns it"). Residuals
unchanged and owned elsewhere: `serialize_mir_function` Stage-2 SEGV and
native f64 correctness (compiler/runtime lanes), Stage-4 gate 6 Mach-O
capsule symbol strength (link-architecture lane). No code change this lane.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**CLOSED/SUPERSEDED (confirmed)** — boot10 verified fixing commits 72b11296929/2cf4bb13366/478f4b1b093 + f6c03cbc837/62f9fed02aa ancestors and the portable-stat/procfs idioms live. End-to-end macOS Stage-3 run remains a macOS-host grant.


---

## 2026-11-13 triage (live-P3 lane l1, work/live-p3-l1-20261113, base f790f7f266e)

**CLOSED/SUPERSEDED (confirmed)** — All six cited fix commits verified ancestors of this base (`72b11296929` `2cf4bb13366` `478f4b1b093` `f6c03cbc837` `62f9fed02aa` `2e12cd1f450f`); `src/runtime/tools/stage3_fdwalk.c` present (20031 bytes). End-to-end macOS Stage-3 run remains a macOS-host grant.

---

## 2026-11-26 macOS arm64 audit & verification addendum (`work/fix-macos-stage3-authority-20261126`)

Audited all six files in scope on Darwin arm64 (`Darwin 25.5.0`, Apple Silicon):
- `src/compiler_rust/runtime/src/cache_host_authority_v1.rs`: `#[cfg(any(target_os = "macos", target_os = "ios"))]` uses `st_mtime_nsec`/`st_ctime_nsec` (`stat_nsec_equal`), `errno()` uses `*libc::__error()`, and non-Linux publish/quarantine paths are guarded. No remaining macOS defect.
- `scripts/check/lib/bootstrap-stage3/authority.shs`: found and fixed two remaining macOS portability defects:
  1. `bootstrap_stage3_git_budget_ms` used bare `nproc 2>/dev/null || echo 1` (absent on stock macOS `/usr/bin:/bin`, falling back to `1` CPU instead of host CPU count); updated to `getconf _NPROCESSORS_ONLN 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 1` matching `bootstrap_stage3_hash_worker_count`.
  2. `bootstrap_stage3_hash_path_list`, `bootstrap_stage3_directory_snapshot`, and `bootstrap_stage3_git_state` used `wc -l <file` with `${var# }` or raw output, leaving leading spaces on BSD/macOS `wc -l`; normalized via `tr -d ' '`.
- `scripts/check/lib/bootstrap-stage3/manifest-verify.shs`: verified procfs-guarded `bootstrap_stage3_own_pid`, `bootstrap_stage3_phase_status_path` (`/dev/fd/N`), `bootstrap_stage3_fd_identity` / `bootstrap_stage3_fd_stamp` / `bootstrap_stage3_fd_matches_path`, `directory-snapshot` parity with `authority.shs`, and fail-closed `portable-descriptor-capsule-not-supported` refusal live on Darwin.
- `src/runtime/tools/stage3_fdwalk.c`: compiled with `cc -std=c11 -Wall -Wextra -Werror -O1` with 0 warnings; `--selftest` (26/26), `walk --dir-fd`, symlink (`68`), missing (`66`), bad-component (`65`), held-fd `exec` (`/bin/sh`), and unlinked-fd rejection (`71`) all pass live on Darwin.
- `scripts/bootstrap/bootstrap-from-scratch.sh` & `scripts/bootstrap/resume-stage3-from-admitted.sh`: audited `stat`, `readlink`, `date`, `vm_stat`, `sysctl`, `pgrep`, `df -Pk`, `shasum`, and Darwin RSS watchdog / `darwin-pinned` capture branches; no remaining macOS portability breaks found.

Live verification commands executed (2026-11-26, Darwin arm64):
- `sh scripts/check/check-bootstrap-fd-identity.shs` -> `PASS — 33 fixture(s) checked on Darwin arm`
- `sh scripts/check/check-stage3-fdwalk-helper.shs` -> `PASS — 13 check(s) executed, 0 failed`
- `sh test/01_unit/scripts/candidate_frontend_darwin_capture_test.shs` -> `PASS: macOS frontend capture and bounded receipt integration`
- `sh test/01_unit/scripts/bootstrap_stage3_darwin_rss_cap_contract_test.shs` -> `PASS: Darwin Stage 3 RSS watchdog honors cap and inherited session`
- `sh test/01_unit/scripts/bootstrap_stage3_darwin_nested_watchdog_test.shs` -> `PASS: Darwin watchdog standalone/inherited sessions, monitor, partial rejection, exit propagation`
- `sh test/01_unit/scripts/macos_stage3_authority_portability_contract_test.shs` -> `PASS: macOS Stage-3 authority, manifest-verify, and stage3_fdwalk portability verified`

Not run in this session (memory guard: concurrent ~14 GiB LLVM build on 24 GiB host; other-lane compiler/link residuals documented above): `cargo build`, `native-build`, and end-to-end `bootstrap-from-scratch.sh --full-bootstrap --deploy` / `resume-stage3-from-admitted.sh`. Bug DB status transitioned from `open` to `fix-implemented-verification-pending` (`doc/08_tracking/bug/bug_db.sdn` + shard).


## Apple M4 Host Verification (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- `sh test/01_unit/scripts/macos_stage3_authority_portability_contract_test.shs`: **PASS** (`PASS: macOS Stage-3 authority, manifest-verify, and stage3_fdwalk portability verified (16777231 814513626 81a4 17)`). Full Stage3 bootstrap build awaits Wave 5.
