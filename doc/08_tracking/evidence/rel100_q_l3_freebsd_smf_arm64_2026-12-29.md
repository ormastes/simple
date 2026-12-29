# Lane 3 (L3-freebsd-smf-arm64): FreeBSD 14.4 ARM64 SMF Verification (2026-12-29)

- **Lane:** `L3-freebsd-smf-arm64` (`work/rel100-q-l3-freebsd-smf-arm64-20261229`)
- **Base commit (`source_sha`):** `5a71a1847f1fe3b7fcbd0630b417725ff68811bf`
- **Bug:** `smf_aarch64_elf_relocations_dropped_2026-11-13`
- **Blocker cleared:** `blk_freebsd_arm64_smf_exec`
- **Verdict:** **PASS — bug closed** (`compile` rc=0, `run` rc=0, stdout=`sum=45`, zero SIGBUS)

## 1. Host & QEMU Environment (Honest Accelerator Record)

- **Host:** `thor` (`Linux thor 6.8.12-1021-tegra #1 SMP PREEMPT aarch64`, 14 CPUs, 122 GiB RAM / 112 GiB available, 359 GiB disk free on `/`).
- **KVM access on `thor`:** `/dev/kvm` has ACL `user:gdm:rw-`, `group:kvm:rw-`, `other:---`. User `yoon` is not in group `kvm` (`kvm:x:994:` empty) and `sudo -n` requires a password. QEMU therefore ran honestly under **`accel=tcg,thread=multi`** (`-machine virt -accel tcg,thread=multi -cpu max -bios /usr/share/qemu-efi-aarch64/QEMU_EFI.fd`, 16 GiB RAM, 6 vCPUs, 48G sparse overlay, port 2222).
- **Tools:** `/home/yoon/.local/simpleos-tools/bin` (`qemu-system-aarch64`, `qemu-img`, `genisoimage`), UEFI `/usr/share/qemu-efi-aarch64/QEMU_EFI.fd`, SSH key `~/.ssh/id_ed25519_fbsd_qemu`.
- **Admitted FreeBSD 14.4 arm64 base image** (fetched and verified via `scripts/qemu/fetch-freebsd-media.shs --fetch arm64`):
  - Path: `~/.simple/qemu/images/freebsd/FreeBSD-14.4-RELEASE-arm64-aarch64-BASIC-CLOUDINIT-ufs.qcow2`
  - Size: `2309095424` bytes
  - SHA-256 (verified match against FreeBSD `CHECKSUM.SHA256` and `.sha256` sidecar): `33160f9c6a3047ce57d3f38ffd4e12bfd32866f89c230b2e22ba8eb95981831b`
- **Canonical smoke test:** `scripts/check/check-freebsd-bootstrap-qemu.shs --smoke --preflight` (`27/27`, `pass`) and `--smoke` (`PASS`, `accel=tcg`, SSH connected in `70s`, root SSH `0s`, clang + trivial C compile ok, total `2m8s`).

## 2. Guest Provisioning & Seed Build

- **Guest OS:** `FreeBSD freebsd-bootstrap 14.4-RELEASE FreeBSD 14.4-RELEASE releng/14.4-n273675-a456f852d145 GENERIC arm64` (`freebsd-version -kru`: `14.4-RELEASE` × 3).
- **Packages installed from FreeBSD `latest` repo:** `rust`, `llvm23`, `git`, `rsync`, `gmake`, `pkgconf`, `libffi`, `zstd`, `perl5`, `coreutils`, `python3`.
  - `rustc 1.99.1 (58cf8f9c3 2026-10-13) (built from a source tarball)`
  - `cargo 1.99.1 (5f94df478 2026-08-27) (built from a source tarball)`
  - `/usr/local/llvm23/bin/llvm-config --version`: `23.1.7`
- **Synced into `/home/freebsd/simple`:** `VERSION`, `src/compiler_rust` (excluding `target*`), `src/runtime`, `src/lib`, `src/compiler/70.backend/backend_plugin/abi`, `tools/counterpart/sdk/c`, and `test/fixtures/repro/vpclean_ci/smf_sum.spl`.
  - Note: `src/compiler/70.backend/backend_plugin/abi` and `tools/counterpart/sdk/c` are included by `src/runtime/runtime_backend_plugin.c` and `src/runtime/counterpart_abi_runtime.c`.
- **Rust seed build:**
  - Command: `env PATH=/usr/local/llvm23/bin:/usr/local/bin:/usr/bin:/bin:/sbin:/usr/sbin LLVM_SYS_231_PREFIX=/usr/local/llvm23 LIBRARY_PATH=/usr/local/lib PKG_CONFIG_PATH=/usr/local/libdata/pkgconfig cargo build --release --manifest-path src/compiler_rust/Cargo.toml --bin simple -j 2`
  - First `-j 4` attempt hit FreeBSD OOM right at the final emit of `simple-compiler` (`pid 2808: failed to reclaim memory`, guest had only 1.0 GiB swap). Added a temporary 8 GiB swapfile (`/dev/md0` -> `/usr/swap0`, total 9 GiB swap) and built cleanly at `-j 2` (`BUILD_RC=0`, `Finished release profile [optimized] target(s) in 136m 43s`, peak swap used 1.2 MiB). Removed the temporary swapfile after verification so the preserved overlay stays clean for Lane 6 reuse.
- **Built FreeBSD arm64 seed artifact:**
  - Guest path: `/home/freebsd/simple/src/compiler_rust/target/release/simple` (`59M`, `ELF 64-bit LSB pie executable, ARM aarch64, version 1 (FreeBSD), dynamically linked, for FreeBSD 14.4, with debug_info, not stripped`)
  - SHA-256: `b344afdf4fec671f881c4db08e6a000c148b1eafd997d4f9c03d6f4480ac8e98`
  - `--version`: `Simple Language v1.0.2` (`build-commit: unknown`)
  - Host-preserved copy: `/tmp/rel100-q-l3/freebsd-arm64-seed/simple` (with `SHA256SUMS`, `smf_sum.smf`, and `cargo-seed-build-3.log`)
  - Preserved VM overlay (cleanly shut down for Lane 6 reuse): `/tmp/rel100-q-l3/smf-vm/smf.overlay.qcow2`

## 3. Exact FreeBSD 14.4 ARM64 SMF Verification Output

Commands run inside `/home/freebsd/simple` on the FreeBSD 14.4 arm64 guest:

```sh
BIN=./src/compiler_rust/target/release/simple
"$BIN" compile test/fixtures/repro/vpclean_ci/smf_sum.spl -o /tmp/smf_sum.smf
"$BIN" run /tmp/smf_sum.smf
```

Output:

```text
=== COMPILE SMF ===
WARNING: this Rust-built Simple binary is a bootstrap seed only; do not use it as the normal tool.
Build and use the pure-Simple bin/simple instead.
Compiled test/fixtures/repro/vpclean_ci/smf_sum.spl -> /tmp/smf_sum.smf
COMPILE_RC=0
-rw-r--r--  1 root wheel   11K Dec 29 16:00 /tmp/smf_sum.smf
SHA256 (/tmp/smf_sum.smf) = 450be02cccd041a7436d2bb4bcaf82fea01cc1644f1a30db4516327807bb07d0
=== RUN SMF ===
WARNING: this Rust-built Simple binary is a bootstrap seed only; do not use it as the normal tool.
Build and use the pure-Simple bin/simple instead.
RUN_RC=0
RUN_OUT=<sum=45>
=== DONE ===
```

Both `compile` and `run` exited `0` with stdout `sum=45` and zero `SIGBUS`, matching Linux aarch64 and clearing `blk_freebsd_arm64_smf_exec`.
