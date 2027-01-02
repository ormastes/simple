# Wave T Lane 2 — Live Native Verification & Closure of TODO `#883` (`2027-01-02`)

## 1. Execution Provenance & Tool Identities

- **Lane / Branch:** `rel100-wT-lane2` (`work/rel100-wT-lane2`)
- **Worktree:** `/home/yoon/dev/wt-rel100-wT-lane2`
- **Base Commit (`origin/release/1.0.0`):** `570b1bfbdc6c9c88bf25263cb21b2879ed4e23c2`
- **Environment ID:** `linux_x86_64`
- **Admitted Pure-Simple Stage-2 LLVM Compiler (`S2_WO`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-coord/build/stage2_wO_out/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple`
  - Version: `Simple v1.0.2`
  - Source SHA (`bootstrap-preflight.env` `git_head`): `f72882f35e1772c6a65ef5bf35cd1a4632d9c55a`
  - Candidate SHA-256 (`sha256sum`): `c1aa9ce1a1f0de8058d7b86233cf169be6a9b29d7610d8bc4be837472f4c09f2`
  - Admission Identity (`admission.env`): `f2056ebdb27abec157a666dff9870745730dd0a281381059b750afb01b71a426` (`status=admitted`, `stage2-sanity.env` `status=pass`)
- **Rust Bootstrap Seed (`SEED`, unit spec harness host only):**
  - Path: `/home/yoon/dev/wt-rel100-wA-coord/build/stage2_wO_out/rust-cargo-target-e08db560b6d2/x86_64-unknown-linux-gnu/bootstrap/simple`
  - SHA-256 (`sha256sum`): `265b2a6bda7a30e70189f4800369222729193e8449a6d5b218e38fcd49614a7c`
- **Pinned Fixture SHA-256:**
  - `test/fixtures/compiler/text_accum_release_native.spl`: `bec9c09a3da3fb127aabf61739eafef90b737d40a490ab6af3fc7da581aad4c5`

---

## 2. Executive Summary & Disposition

| TODO | Priority | Previous Status | New Status | Verdict |
|---:|---|---|---|---|
| **`#883`** | `P2` | `verification_pending` | **`closed`** (`completed`) | **ALL CRITERIA PASS** live on admitted Pure-Simple Stage-2 compiler `S2_WO` (`c1aa9ce1...`, LLVM + Cranelift, plain + `MALLOC_PERTURB_=165`): exact stdout `len=808000 cond=12000 alias=true`, exit `0`, Peak RSS **`4,856 KiB`** (`~4.74 MiB`, LLVM plain) / **`4,868 KiB`** (`~4.75 MiB`, LLVM `MALLOC_PERTURB_=165`) / **`4,868 KiB`** (Cranelift plain) / **`4,656 KiB`** (Cranelift `MALLOC_PERTURB_=165`) — **~10.5× below the 50 MB (`51,200 KiB`) cap** and **~1,050× below the pre-fix `5,110,816 KiB` (~4.87 GiB) quadratic leak**. All 3 MIR unit & native RSS prevention specs pass (`18/18 PASS`). |

---

## 3. Live Native Verification on `S2_WO` (Default `file -> obj` Mode)

### 3.1 LLVM Backend (`--backend llvm`)

- **Build Command:**
  ```bash
  SIMPLE_LIB="$PWD/src" "$S2_WO" native-build \
    --backend llvm --source src \
    --entry test/fixtures/compiler/text_accum_release_native.spl \
    -o build/tmp_883/text_accum_release_native \
    --cache-dir build/tmp_883/cache --mode one-binary --verbose
  ```
- **Build Result:** Exit `0` (`[build] phase=link state=succeeded`, `[native-build] Artifact published: build/tmp_883/text_accum_release_native`)
- **Compiled Binary SHA-256:** `1953037124b42374a4558238e9da63854a27b6e9111603d92bdccd493120a492`

- **Run 1 — Plain (`/usr/bin/time -v ./build/tmp_883/text_accum_release_native`):**
  ```text
  len=808000 cond=12000 alias=true
  	User time (seconds): 0.30
  	System time (seconds): 0.32
  	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.62
  	Maximum resident set size (kbytes): 4856
  	Major (requiring I/O) page faults: 0
  	Exit status: 0
  ```

- **Run 2 — Heap-Poisoned (`MALLOC_PERTURB_=165 /usr/bin/time -v ./build/tmp_883/text_accum_release_native`):**
  ```text
  len=808000 cond=12000 alias=true
  	User time (seconds): 0.34
  	System time (seconds): 0.35
  	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.70
  	Maximum resident set size (kbytes): 4868
  	Major (requiring I/O) page faults: 0
  	Exit status: 0
  ```
  Clean execution with exact stdout under `MALLOC_PERTURB_=165` proves zero use-after-free in `text_accum_release_v1` frees (including conditional appends and escaped alias preservation in `alias_kept()`).

### 3.2 Cranelift Backend (`--backend cranelift`)

- **Build Command:**
  ```bash
  SIMPLE_LIB="$PWD/src" "$S2_WO" native-build \
    --backend cranelift --source src \
    --entry test/fixtures/compiler/text_accum_release_native.spl \
    -o build/tmp_883/text_accum_release_native_cranelift \
    --cache-dir build/tmp_883/cache_cl --mode one-binary
  ```
- **Build Result:** Exit `0`
- **Compiled Binary SHA-256:** `da67c6b70e5919def3def179ec7667499a4104bf9f1906b7c6ba5fc609b9cf63`
- **Plain (`/usr/bin/time -v`):** stdout `len=808000 cond=12000 alias=true`, exit `0`, elapsed `0:00.76`, Peak RSS **`4,868 kB`** (`~4.75 MiB`).
- **Heap-Poisoned (`MALLOC_PERTURB_=165 /usr/bin/time -v`):** stdout `len=808000 cond=12000 alias=true`, exit `0`, elapsed `0:00.78`, Peak RSS **`4,656 kB`** (`~4.55 MiB`).

---

## 4. Unit & Native RSS Prevention Specs (`18/18 PASS`)

Executed on `$SEED` (`265b2a6b...`) against `SIMPLE_LIB="$PWD/src"`:

| Spec | Outcome | Executed / Passed / Failed | Notes |
|---|---|---:|---|
| `test/01_unit/compiler/mir/text_accum_release_spec.spl` | `OK` | `15 / 15 / 0` | MIR + LLVM IR release emission across loop, `+=`, conditional, nested block, interpolation, escape, hoisted, and class-method cases |
| `test/01_unit/compiler/mir/text_accum_release_cfg_invariance_prevention_spec.spl` | `OK` | `2 / 2 / 0` | CFG successor-list immutability across diamond/cyclic/reset-pruned queries |
| `test/01_unit/compiler/mir/text_accum_release_native_rss_prevention_spec.spl` *(new)* | `OK` | `1 / 1 / 0` | Compiles `test/fixtures/compiler/text_accum_release_native.spl` via `native_program_build` (with `mallopt(M_PERTURB, 165)` in shim), runs under `/usr/bin/time -f %M`, and enforces exact stdout `len=808000 cond=12000 alias=true` + Peak RSS `< 51200` KiB (`44355ms`) |

---

## 5. Closure Decision

- `#14154` / TODO `#510` (`text_accum_release_v1`) is live-verified natively on admitted Pure-Simple Stage-2 compiler `S2_WO` (`c1aa9ce1...`) across both LLVM and Cranelift backends, both plain and under `MALLOC_PERTURB_=165`, with exact output `len=808000 cond=12000 alias=true`, exit `0`, and Peak RSS `4,656–4,868 KiB` (`< 5 MiB << 50 MB`).
- Added automated native output + RSS bound prevention spec `test/01_unit/compiler/mir/text_accum_release_native_rss_prevention_spec.spl` (`1/1 PASS`).
- Closed `#883` in `doc/08_tracking/todo/todo_db.sdn` (`completed`), removed `blk_883_stage4_p4_native_rss`, and resealed `doc/08_tracking/todo/todo_db.sdn` CRC32.
