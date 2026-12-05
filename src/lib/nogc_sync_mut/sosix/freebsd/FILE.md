# freebsd — platform variant (src/lib/nogc_sync_mut/sosix)

FreeBSD SOSIX containment, contained write/read grants, and one-shot app sandbox
implementations (OS -> arch layout per `doc/04_architecture/platform/platform_variant_directory_rule.md`).
Off-FreeBSD callers receive exact typed refusals without touching host state.

## Entries

- **FILE.md** — this manifest.
- **contained_write_v1.spl** — FreeBSD contained write (`0700` lockdown, empty/non-symlink/non-world-writable validation) and read-only (`0444`/`0555`/`uchg`) grant enforcement; typed refusal off-FreeBSD.
- **app_container_v1.spl** — FreeBSD one-shot confined app sandbox (ephemeral restricted jail or `procctl`/session-reaper sandbox); typed refusal off-FreeBSD.
- **containment_v1.spl** — FreeBSD SOSIX containment (`procctl` reaper + `rlimit` unprivileged mode and delegated `jail` + `rctl` + `nullfs` mode, multi-slot lease tracking, qualify & memory-cap probes); typed refusal off-FreeBSD.

## Child Manifests

| Path | Description |
|---|---|
| `x86_64/FILE.md` | freebsd/x86_64 containment ABI constants & pure helpers |
| `aarch64/FILE.md` | freebsd/aarch64 variant |
| `riscv64/FILE.md` | freebsd/riscv64 variant |
