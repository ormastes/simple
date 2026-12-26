# seed_rust_build_not_reproducible_2026-11-02

**Severity:** P3 (perf and reproducibility. Blocks the fixpoint/reproducible-bootstrap story.)
**Status: verification_pending** (2026-12-26: fixed and proven for builds started in `src/compiler_rust`; strengthened spec guards verified; pending two-build Windows seed digest compare, Stage 3 check, and eight root-directory workflow calls)

## Observation
I built `cargo build --profile bootstrap -p simple-driver --features llvm` twice from identical
`src/compiler_rust` trees (release 1.0.0, same worktree, same CARGO_TARGET_DIR, llvm-mingw, CC=clang-cl).
The two runs produced different `simple.exe` digests:
`36336a97feec…` and `34884dbd5a6c…`.

## Impact
The native-build object cache keys on the compiler binary. A rebuilt seed with
unchanged source therefore rebuilds all ~1540 stage2 objects (about 20 min) when it could reuse them.

## Next steps
- Diff the two binaries by section and find the source: embedded timestamps or paths, the build-script `env!`, LTO or CGU partition nondeterminism, or the `SOURCE_DATE_EPOCH` handling.
- Spec: `test/01_unit/compiler/bootstrap/seed_rust_build_reproducible_spec.spl` (pending until fixed).

## Addendum 2026-11-11 (lane boot23) — LIVE; routed to seed-fix lane (header OPEN -> LIVE)

Triage (no reproduction attempted in-lane): this record's defect is in the
cargo/Rust seed build itself — `cargo build --profile bootstrap -p
simple-driver --features llvm` of identical source producing different
`simple.exe` digests (embedded timestamps/paths, build-script `env!`, LTO/CGU
partition nondeterminism, or `SOURCE_DATE_EPOCH` handling). Per campaign
routing, cargo fixes belong to the seed-fix lane, and the probe (two ~10-min
identical builds plus a section-level binary diff) is neither cheap nor
permitted here (no cargo/rustc in-lane).

Disposition: **LIVE**, owner seed-fix lane. Next steps per the record: diff
the two binaries by section to find the nondeterminism source; then land the
reproducibility fix (e.g. pinned `SOURCE_DATE_EPOCH`, deterministic
`env!`/paths, stable CGU partitioning) and only then promote the pending spec
`test/01_unit/compiler/bootstrap/seed_rust_build_reproducible_spec.spl` from
pending to green. Impact statement stands: the native-build object cache keys
on the compiler binary, so a rebuilt seed with unchanged source rebuilds all
~1540 stage2 objects (~20 min) when it could reuse them.

## Triage 2026-11-13 (P3 tools lane)
No code change this lane; the 2026-11-11 (lane boot23) triage stands — LIVE
cargo/seed build-reproducibility defect routed to the seedfix lanes (seed-Rust
only, per the method's do-not-chase rule).


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur: cargo/seed build-reproducibility is routed to the seed-fix lane (cargo
fixes are outside P3 bug lanes); a two-build digest comparison is not a cheap
probe for this lane. No in-lane change.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — `/Brepro` and `/DEBUG:NONE` verified in source and `seed_rust_build_reproducible_spec.spl` 3/3 PASS; awaits full two-build digest compare and stage3 verification.

## 2026-12-23: second cause found and fixed (linux_aarch64)

The vendored mimalloc compiles `__DATE__` and `__TIME__` into its banner, so two builds of one commit differed in that
string and in the build ID. `SOURCE_DATE_EPOCH = "0"` under `[env]` in `src/compiler_rust/.cargo/config.toml` fixes it:
two clean builds of `fe4c5656b3438f52eafa26ecd4afc735981e8332` are byte-identical.

Limits:

- Cargo finds `.cargo/config.toml` by working directory. Eight calls build a seed with `--manifest-path` from the
  repository root and do not get the setting: `live-kms-security.yml` (4), `pure-simple-cross-host-qualification.yml` (3),
  `simple-strict-lints.yml` (1). They use the seed to run specs or lints. Release builds, `build-seed.shs` and the
  bootstrap do get it.
- Library builds from the repository root miss it too: `simple-runtime` in `rust-bootstrap-multiplatform.yml` (uploaded),
  `build-coherent-frozen-provider.shs`, `check-native-all-atomic-write-provider.shs`, `check-simpleos-qemu-host-gpu-2d.shs`.
- A `SOURCE_DATE_EPOCH` set by the caller wins.
- An existing target directory keeps the old time until a clean build.
- MSVC `cl.exe` ignores the variable. `clang-cl` was not tested.

Remaining: these eight calls and the library builds, the same two builds on Windows, and the Stage 3 check. Details: `doc/08_tracking/evidence/vpclean_l3b_2026-12-23.md`.
