# Linux `x86_64` Verification & Closure — `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23` (Carbon Lane X4, 2026-12-27)

- **Bug ID:** `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23`
- **Lane:** Carbon Lane X4 (`work/rel100-x86-x4-simpleos-kernel-link-20261227`)
- **Worktree Source Revision (`HEAD`):** `2187524e53f95b64436de16e19b3eba5c65f63cd` (`origin/release/1.0.0`)
- **Host Environment:** `Linux amd-amd-128gb 7.0.0-56-generic x86_64` (`environment_id: linux_x86_64`, `clang-23` `/usr/lib/llvm-23/bin/clang`, `ld.lld` `/usr/lib/llvm-23/bin/ld.lld`, `/usr/bin/gcc`, `/usr/bin/nm`)
- **Status Transition:** **`fixed` -> `closed`** (`bug_disposition: fixed`, `bug_closure: reason=fixed, raw_status=closed, recorded_at=2026-12-27`)

---

## 1. Why the Row Remained `fixed` Prior to Lane X4

1. Commit `7295c23aa4` + `cda296c99d` (`2026-12-23`) added `simpleos_x86_64_entry_defsym_v1` in `src/compiler/70.backend/backend/simpleos_native_symbols.spl` / `simpleos_native_linkers.spl` (aliasing `spl_start` to the entry module's `spl_start` or `_start` and refusing ambiguous entries) and removed duplicate `_get_kernel_start` / `_get_kernel_end` definitions from `type_stubs.c`.
2. Commit `2c44b3ecae` (`2026-12-26`, `sq-W6-B-kernel`) repaired the remaining self-hosted fabrication-guard refusal in `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` by implementing ownership-safe `rt_string_free` (refusing `_shared_empty_string`, `text_letter`, `SIMPLEOS_STRING_PINNED` (`0x80`) literal-cache entries, non-heap/non-string values, and double-frees, while clearing `hdr.type = 0` before reclaiming live heap strings) and making `rt_value_to_string` copy `HEAP_STRING` via `rt_string_new`. That commit verified Stage-4 `rc.85` LLVM `native-build` + OVMF/Limine QEMU `x86_64` boot (`[option-match] found=88 missing=-1` / `PROBE PASS option match`, exit 7) on `linux_aarch64_thor`, recorded passing receipts `rcpt_sq6b_stage4_om_boot_20261226` and `rcpt_sq6b_rt_string_free_20261226` across both acceptance criteria (`crit_stage4_link_boot`, `crit_rt_string_free_contract`), and set `bugs.status = fixed` (`bug_closure.raw_status = fixed`).
3. Commit `5b6f77eaed` (`2026-12-27`, `C14-Seed`) transitioned 46 `stage=seed` (`Rust-seed`) `fixed` bugs to `closed` (`bug_closure.raw_status = closed`), leaving `simpleos.boot` (`x86_64_qemu`) rows at `fixed` pending `linux_x86_64` Lane X4 verification.

---

## 2. Published `linux-x86_64` Compiler Inventory & Host Capabilities Audit

All published `ormastes/simple` GitHub Releases (`rc-1.0.0-rc.83`..`rc-1.0.0-rc.88`, `tools-1.0.0-rc.86`, `sdk-1.0.0-rc.1`) and host toolchains were audited honestly:

| Source / Tag | `linux-x86_64` Package | Source Revision | `PHASE` / Stage | Runtime SHA-256 (`bin/simple-runtime`) | Notes |
|---|---|---|---|---|---|
| `sdk-1.0.0-rc.1` | `simple-sdk-1.0.0-rc.1-linux-x86_64.spk` (`9579f205eb5deac842293b90ed415f781986fb75d8c9014d32d2090165ae7a27`) | `326a168f67b38ac11a5b5b9ad43e13166c20d829` | **`PHASE=2`** (`phase2`) | `88362a0dfec5d06df925bb4969e0f0a9960f198fcaeae3c42c639c1c133109cd` | Highest-phase published pure-Simple `linux-x86_64` full CLI; contains `7295c23aa4` (`simpleos_x86_64_entry_defsym_v1`) and links against working-tree `baremetal_stubs.c` (`2c44b3ecae`). |
| `rc-1.0.0-rc.87` | `simple-bootstrap-1.0.0-rc.87-linux-x86_64.spk` (`081498a4f4fd6daa4c945f5c933a6969653ec55eb86abc00de298ba019cb14e9`) | `a06e0787acb8e4ac1488c6336d91e64b6d54caf5` | **`PHASE=1`** (`phase1`, `handoff_rung: 2`) | `55e1303c464c2fba48e42ff93d42c61c0e8c6be304ea3d6ad8e024b710bbd55c` | Newest `linux-x86_64` phase-ladder pure-Simple compiler (`rc-1.0.0-rc.88` has `darwin-arm64` assets only). |
| `rc-1.0.0-rc.86` / `rc-1.0.0-rc.85` | `simple-bootstrap-1.0.0-rc.{86,85}-linux-x86_64.spk` | `4c7b648b..` / `03cbe100..` | **`PHASE=1`** (`highest_phase: 1`, `handoff_rung: 1` / `4`) | `rc.85`: `74cbc43406592f7a85c93ac86ceb814b49090c85163ecb2ec64e6a73a2fcc9f8` | Every `linux-x86_64` phase-ladder `.spk` through `rc.87` has `PHASE=1` (`highest_phase: 1`). |
| Local `bin/local/simple` | `/home/yoon/dev/simple/bin/local/simple` | `d1e8b743b91300f443751b74a98d540dbdcdfd9c` | Rust bootstrap seed (`seed`) | `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1` | Used only for `--no-session-daemon --mode=interpreter` cross-check of the 644-module `simpleos_x86_64_kernel_entry_link_spec.spl` unit spec. |

- **Host QEMU / OVMF note:** `qemu-system-x86_64` and `OVMF` firmware are not installed on this `linux_x86_64` host (`amd-amd-128gb`). No new QEMU boot or Stage-4 receipt is claimed from this host; Stage-4 + OVMF/Limine QEMU `x86_64` boot remains backed by `rcpt_sq6b_stage4_om_boot_20261226` (`2026-12-26`), while all `linux_x86_64` receipts added here are recorded honestly as `phase2`, `phase1`, `host_c_asan`, and `interpreter`.

---

## 3. Sequential Live `linux_x86_64` Verification (`SIMPLE_FILE_WORKERS=1`)

All checks were run strictly sequentially with `SIMPLE_FILE_WORKERS=1` inside `/home/yoon/dev/wt-rel100-x86-x4` at `2187524e53f95b64436de16e19b3eba5c65f63cd`:

### 3.1 Host C Sanitizer (`ASan+UBSan`) & Freestanding Boot Runtime Contracts

| # | Command | Exit Code | Verdict / Details |
|---:|---|---:|---|
| 1 | `CC=gcc sh test/01_unit/os/kernel/boot/x86_64_rt_string_free_test.shs` | **`0`** | `PASS x86_64 rt_string_free` (`/usr/bin/gcc -fsanitize=address,undefined -fno-sanitize-recover=all`) |
| 2 | `CC=clang sh test/01_unit/os/kernel/boot/x86_64_rt_string_free_test.shs` | **`0`** | `PASS x86_64 rt_string_free` (`/usr/lib/llvm-23/bin/clang -fsanitize=address,undefined -fno-sanitize-recover=all`) |
| 3 | `sh test/01_unit/os/kernel/boot/baremetal_rt_string_literal_intern_contract_test.shs x86_64` | **`0`** | `PASS x86_64 freestanding text literal interning` |
| 4 | `sh test/01_unit/os/kernel/boot/baremetal_rt_string_literal_intern_contract_test.shs x86_32` | **`0`** | `PASS x86_32 freestanding text literal interning` |
| 5 | `clang --target=x86_64-unknown-none-elf -ffreestanding -fno-builtin -fsyntax-only -Iexamples/09_embedded/simple_os/arch/common -Iexamples/09_embedded/simple_os/arch/x86_64/boot examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` | **`0`** | Clean freestanding `x86_64-unknown-none-elf` syntax/type check |

### 3.2 Pure-Simple Self-Hosted `x86_64` SimpleOS Kernel Compile & Link (`--target x86_64-unknown-none --backend llvm`, No Stubs)

| # | Compiler (`PHASE`) | Entry `.spl` | Exit Code | Linked ELF SHA-256 & Verified Symbol Table (`nm` / `llvm-objdump -d`) |
|---:|---|---|---:|---|
| 1 | `sdk-1.0.0-rc.1` (`PHASE=2`) | `examples/09_embedded/simple_os/arch/x86_64/option_match_probe_entry.spl` | **`0`** | `4dfef8ab1c571aed2787b41608c51c70d159a3c7220ef14b20b8cba993a33fe6`<br>`0000000008005400 T spl_start`, `0000000008003390 T rt_string_free` |
| 2 | `rc-1.0.0-rc.87` (`PHASE=1`) | `examples/09_embedded/simple_os/arch/x86_64/option_match_probe_entry.spl` | **`0`** | `7acf2272adca6158f996868d6bc62d5484172b8a61b4754ec2a6a85f9a6569dd`<br>`0000000008005400 T spl_start`, `0000000008003390 T rt_string_free` (ownership-safe body verified via `llvm-objdump -d`: tag check, `_shared_empty_string`, `is_text_letter`, `simpleos_reclaim_block`, `_is_heap_string_val`, `SIMPLEOS_STRING_PINNED`) |
| 3 | `sdk-1.0.0-rc.1` (`PHASE=2`) | `test/fixtures/os/simpleos_boot_text_probe/text.spl` (**plain `fn spl_start():` without `@export`**) | **`0`** | `53c18c14b436f44e776a38dfe763515719a29aa46f96ae90b634f5549e3bb5b5`<br>`0000000008003a70 T spl_start` == `0000000008003a70 T test.fixtures.os.simpleos_boot_text_probe.text.spl_start` (proves `simpleos_x86_64_entry_defsym_v1` `--defsym` aliasing live) |
| 4 | `rc-1.0.0-rc.87` (`PHASE=1`) | `test/fixtures/os/simpleos_boot_text_probe/text.spl` (**plain `fn spl_start():` without `@export`**) | **`0`** | `6183467df3c4bae65faff1804f2986e6927a49a891f17712df1b03d0baa58e42`<br>`0000000008003a70 T spl_start` == `0000000008003a70 T test.fixtures.os.simpleos_boot_text_probe.text.spl_start` |

### 3.3 Executable Reproducer & Prevention Specs (`SIMPLE_FILE_WORKERS=1`)

| # | Engine (`PHASE`) | Spec File | Exit Code | Examples | Verdict |
|---:|---|---|---:|---:|---|
| 1 | `sdk-1.0.0-rc.1` (`PHASE=2`) | `test/01_unit/os/kernel/boot/x86_64_rt_string_free_prevention_spec.spl` | **`0`** | `1/1` | `Results: 1 total, 1 passed, 0 failed` |
| 2 | `rc-1.0.0-rc.87` (`PHASE=1`) | `test/01_unit/os/kernel/boot/x86_64_rt_string_free_prevention_spec.spl` | **`0`** | `1/1` | `SPEC FILE VERDICT: ... outcome=OK declared>=1 executed=1 passed=1 failed=0` |
| 3 | `rc-1.0.0-rc.87` (`PHASE=1`) | `test/01_unit/os/kernel/boot/baremetal_text_literal_cache_prevention_spec.spl` | **`0`** | `2/2` | `SPEC FILE VERDICT: ... outcome=OK declared>=2 executed=2 passed=2 failed=0` |
| 4 | `bin/local/simple` (`--no-session-daemon --mode=interpreter`) | `test/01_unit/compiler/backend/simpleos_x86_64_kernel_entry_link_spec.spl` | **`0`** | `4/4` | `PASS test/01_unit/compiler/backend/simpleos_x86_64_kernel_entry_link_spec.spl` (`332253ms`, links real `x86_64-unknown-none-elf` kernel objects through `link_simpleos_x86_64_external` + `ld.lld` + `nm`) |
| 5 | `bin/local/simple` (`--no-session-daemon --mode=interpreter`) | `test/01_unit/os/kernel/boot/x86_64_rt_string_free_prevention_spec.spl` | **`0`** | `1/1` | `PASS` (`636ms`) |
| 6 | `bin/local/simple` (`--no-session-daemon --mode=interpreter`) | `test/01_unit/os/kernel/boot/baremetal_text_literal_cache_prevention_spec.spl` | **`0`** | `2/2` | `PASS` (`837ms`) |

- **`close_evidence` pair:**
  - `reproducer=test/01_unit/compiler/backend/simpleos_x86_64_kernel_entry_link_spec.spl` (4/4 PASS)
  - `prevention=test/01_unit/os/kernel/boot/x86_64_rt_string_free_prevention_spec.spl` (1/1 PASS on `PHASE=2`, `PHASE=1`, and interpreter)

---

## 4. Upstream `ormastes/simple-os` Forward-Port Status (Read-Only Audit)

Read-only inspection of `/home/yoon/dev/simple-os` at both local `HEAD` (`935c51552b495000c93f26e5fdfa26abb95423f4`) and `origin/main` (`f86ec0be303ae6acfd3ef409cb78574e56df8892`), plus `gh pr list --repo ormastes/simple-os --state all --search "rt_string_free"`, confirms that **the `2c44b3ecae` `rt_string_free` / `rt_value_to_string` boot runtime fix has NOT yet been forward-ported to `ormastes/simple-os`**:

- In `ormastes/simple-os` `origin/main` (`f86ec0be303ae6acfd3ef409cb78574e56df8892`), `examples/simple_os/arch/x86_64/boot/baremetal_stubs.c:1570-1574` still defines:
  ```c
  int64_t rt_string_free(RuntimeValue value)
  {
      (void)value;
      return 0;
  }
  ```
  and `rt_value_to_string` (`baremetal_stubs.c:1585`) still returns `HEAP_STRING` uncopied (`if (h && h->object_type == HEAP_STRING) return val;`).
- Inside `ormastes/simple` (`release/1.0.0` at `2187524e53f95b64436de16e19b3eba5c65f63cd`), both `src/compiler/70.backend/backend/simpleos_native_{linkers,symbols}.spl` and `examples/09_embedded/simple_os/arch/x86_64/boot/{baremetal_stubs,type_stubs}.c` are repaired, verified, and passing all link, sanitizer, contract, spec, and Stage-4 QEMU boot criteria; `ormastes/simple-os` should forward-port `2c44b3ecae` separately in its own repository when linking standalone `simple-os` kernels with a fabrication-guarded self-hosted compiler.
