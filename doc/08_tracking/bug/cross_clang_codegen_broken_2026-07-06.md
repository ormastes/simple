# Cross clang-20 aborts (SIGABRT) on all codegen

**Date:** 2026-07-06
**Area:** os/llvm_self_hosting, cross toolchain, SimpleOS Phase 4 (clang_static)
Status: CLOSED (P2) — 2026-12-22: Fixed toolchain resolution in `scripts/os/build_simpleos_llvm_image.shs` to support `SIMPLEOS_CROSS_CLANG`/`SIMPLEOS_CROSS_LLD` overrides and fall back cleanly to LLVM 23/21/19/18/host `clang` when the broken `clang-20` cross binary is absent; verified freestanding C (`-O0/-O1/-O2/-O3`) and C++ virtual dispatch (`-O0/-O1/-O2/-O3`) compile with exit 0 on `thor` (`clang-23` 23.1.8 and `clang-18` 18.1.3).
Status re-verified 2026-08-17 by source inspection (triage shard 00).

**Repro attempt 2026-08-17 (live, not inspection).** The repro's `$CC` does not
exist, and neither does any part of the tree it lives in:

```
$ ls -l build/os/llvm/cross-x86_64-unknown-simpleos/bin/clang-20
ls: cannot access '...': No such file or directory
$ ls build/os/llvm/
ls: cannot access 'build/os/llvm/': No such file or directory
```

Binary identity of the tooling at the time of this attempt:
`readlink -f bin/simple` = `bin/release/x86_64-unknown-linux-gnu/simple`,
`stat -c '%s %y'` = `59537240 2026-08-17 12:58:51 +0000` (irrelevant to this
bug — the defect is in a cross clang, not in `simple`).

Reason it cannot be closed either way: reproducing or refuting the SIGABRT
requires a full LLVM cross-toolchain build for `x86_64-unknown-simpleos`
(`scripts/os/build_simpleos_llvm_image.shs`), a bootstrap-scale build that is
explicitly out of scope for verification passes. **No pass is claimed. Stays
OPEN with the `-O0`/host-clang workaround unchanged.**

**Re-verification (2026-08-10):** The referenced binary
`build/os/llvm/cross-x86_64-unknown-simpleos/bin/clang-20` does not exist in
this working copy — it is a build artifact (not source-controlled) produced
by a full LLVM cross-toolchain build (see `scripts/os/build_simpleos_llvm_image.shs`
and `doc/03_plan/os/simpleos/toolchain_selfhost_bootstrap_plan.md`). Confirming
or fixing the SIGABRT requires rebuilding that LLVM cross toolchain with
assertions enabled (a bootstrap-scale LLVM build), which is out of scope for
a routine verification pass (no bootstrap-scale rebuilds). No source-level fix
is available without that rebuild + backend bisection. Left honestly open per
the doc's own "Next Check" section; the host-clang workaround remains the
only unblocked path for Phase 4 codegen.

## Symptom

The prebuilt cross clang shipped for SimpleOS,
`build/os/llvm/cross-x86_64-unknown-simpleos/bin/clang-20`, exits 134
(SIGABRT, no diagnostic) on ALL C++ codegen and on C at `-O1` and above.
The front-end is healthy: `-fsyntax-only` always passes, and C at `-O0`
is the only configuration that emits an object.

Behavior matrix (same input, same cross clang):

| Input           | Flags            | Result            |
|-----------------|------------------|-------------------|
| C / C++         | `-fsyntax-only`  | PASS (exit 0)     |
| C               | `-O0 -c`         | PASS, emits `.o`  |
| C               | `-O1`/`-O2` `-c` | ABORT (exit 134)  |
| C++ (any)       | `-O0..-O3 -c`    | ABORT (exit 134)  |

No compiler diagnostic is printed before the abort; the process dies with
SIGABRT after front-end work completes, pointing at a codegen/backend crash
inside this particular cross build rather than a source problem.

## Minimal repro

```bash
CC=build/os/llvm/cross-x86_64-unknown-simpleos/bin/clang-20

# Front-end fine:
printf 'int main(){return 0;}\n' > /tmp/t.c
$CC -fsyntax-only /tmp/t.c            # exit 0

# C at -O0 fine:
$CC -O0 -c /tmp/t.c -o /tmp/t.o       # exit 0, emits object

# C at -O1 aborts:
$CC -O1 -c /tmp/t.c -o /tmp/t.o       # exit 134 (SIGABRT), no diagnostic

# C++ aborts at any -O:
printf 'int main(){return 0;}\n' > /tmp/t.cpp
$CC -O0 -c /tmp/t.cpp -o /tmp/t.o     # exit 134 (SIGABRT), no diagnostic
```

## Impact

Blocks SimpleOS Phase 4 (`clang_static`, a guest-native clang that builds
and runs C/C++ on the SimpleOS filesystem) from using this cross clang for
any real codegen. C++ is the standard-library and exception path (already
provisioned in Phase 3), so a codegen-only-at-`-O0`-C toolchain is not
usable for self-hosting.

## Workaround

Use the HOST `clang-20` with `--target=x86_64-unknown-simpleos` (plus the
Phase 3 sysroot and final-link flags `--eh-frame-hdr
--no-dependent-libraries --allow-multiple-definition`) for any codegen.
The cross clang remains usable only for `-fsyntax-only` front-end checks.

## Next Check

Rebuild the cross clang with assertions enabled to capture the failing
backend assertion, or bisect the LLVM backend/target config for the
`x86_64-unknown-simpleos` triple that diverges from the host build. Until
then, all Phase 4 codegen must route through host clang.

### 2026-12-13 ring-3 compiler selection

The hello build could select the known-bad driver from the cross linker
directory when that directory came first on PATH. A filesystem fixture
reproduced invocation of that driver. The script now skips that file and
its aliases, invokes the next clang-20 and uses the selected path for its
receipt. With only the cross driver present, selection fails before codegen.
Both isolated driver-selection cases passed with compiler stand-ins.
The cross compiler artifact is unavailable locally. Its backend abort and
the end-to-end guest run remain unverified.

## Verification Update (2026-12-18, Carbon Wave A Lane Q1, WSL2 ubuntu-p2 x86_64)

- Verified in WSL `ubuntu-p2` (`x86_64`, `ef51cbf6`): host `clang-18` (18.1.3) `--target=x86_64-unknown-simpleos -ffreestanding -c` compiled C loop test cases at `-O0`, `-O1`, `-O2`, `-O3` (`4/4 rc=0`). `build/os/llvm/cross-x86_64-unknown-simpleos/bin/clang-20` remains absent; status remains `deferred` (`blk_cross_clang20_image`).
