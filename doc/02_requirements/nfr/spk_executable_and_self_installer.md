# Non-Functional Requirements: Executable and Self-Installing SPK

Date: 2026-12-07 · Branch: `release/1.0.0`

| ID | NFR Target | Verification Mechanism |
|---|---|---|
| NFR-SPK-001 | Bounded streaming verification and hashing (`64 KiB` chunks) so release SHA-512/SHA-256 verification does not require buffering full SDK images in memory. | `DualArchiveHasherV2`, `StreamingReleaseDigest512`, `/usr/bin/time -v` peak RSS benchmark |
| NFR-SPK-002 | Fail-closed pre-allocation bounds on SPK1 trailers, manifest sections, RLE streams, and resource directories (aggregate expanded-size cap, exact lengths, no integer overflow). | `test/01_unit/lib/common/spk/spk_format_spec.spl`, `spk_rle_spec.spl` |
| NFR-SPK-003 | Deterministic unsigned `build_spk_bytes` output across repeated runs for identical inputs. | `test/01_unit/lib/common/spk/spk_reader_writer_spec.spl` |
| NFR-SPK-004 | Separate cold-launch and first-resource-access timing measurements; lazy single-resource decompression instead of eager unpack of all resources. | `read_spk_resource_bytes`, clean-host ARM64 benchmark |
| NFR-SPK-005 | Full clean-host portability across relocation, spaces and Unicode in executable/prefix paths, read-only media (`chmod 0555`), and empty `SIMPLE_LIB` / non-Git cwd. | Clean-host `env -i` test in `test/03_system/app/pkg/feature/spk_executable_and_self_installer_spec.spl` |
| NFR-SPK-006 | Zero `pass_todo`, zero weak stubs, zero unguarded raw `rt_env_get`/`rt_process_run*`, zero `.spl` files under `doc/06_spec`, and CI guard against untagged v2 digests or discarded crypto verification. | `scripts/audit/direct-env-runtime-guard.shs`, `scripts/audit/spk-crypto-policy-guard.shs` |
