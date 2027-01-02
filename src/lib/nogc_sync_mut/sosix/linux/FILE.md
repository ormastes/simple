# linux — platform variant (src/lib/nogc_sync_mut/sosix)

Linux platform variant per doc/04_architecture/platform/platform_variant_directory_rule.md
(OS -> ABI -> arch). Implements unprivileged Linux pure-Simple container isolation over
Landlock + delegated cgroup v2, returning typed unimplemented refusals off-Linux.

## Entries

- **FILE.md** — this manifest.
- **contained_write_v1.spl** — Linux contained write (`0700` empty non-world-writable dir lock) and read (non-symlink tree read-only seal) grants; off-Linux returns `contained-{write,read}-unimplemented-linux`.
- **app_container_v1.spl** — Linux app sandbox using Landlock read+write allowlist (plus TCP bind/connect denial on Landlock ABI >= 4), clean environment, and wall-clock timeout; off-Linux returns `app-sandbox-unimplemented-linux`.
- **containment_v1.spl** — live unprivileged Linux SOSIX containment with honest dynamic capability probing (`linux-landlock+cgroup2` / fallback), multi-slot lease table, Landlock write confinement, delegated cgroup v2 (`memory.max`, `pids.max`, `cpu.max`, `cgroup.kill`, `memory.peak`), 9-canary `sosix_contain_qualify_v1` (`contain_canary_probe_linux.spl`), and `sosix_contain_memory_cap_evidence_v1`.
- **isolation_axes_v1.spl** — typed refusal when host policy forbids unprivileged user namespaces, and the five isolation canaries (host file read, network, process, root, capability), each with an uncontained control run.

## Child Manifests

| Path | Description |
|---|---|
| `x86/FILE.md` | linux/x86 variant |
| `x86_64/FILE.md` | linux/x86_64 variant |
| `arm/FILE.md` | linux/arm variant |
| `aarch64/FILE.md` | linux/aarch64 variant |
| `riscv32/FILE.md` | linux/riscv32 variant |
| `riscv64/FILE.md` | linux/riscv64 variant |
