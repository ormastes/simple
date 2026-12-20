# simpleos — platform variant (src/lib/nogc_sync_mut/sosix)

Platform variant directory per doc/04_architecture/platform/platform_variant_directory_rule.md
(OS -> ABI -> arch). Never imports `src/os/` (architecture §4.2).

SimpleOS kernel/service code (`src/os/sosix/containment_v1.spl`) registers live
provider hooks at runtime. Every entry point gates dispatch on `host_is_simpleos()`
AND an active provider, preserving fail-closed typed refusals on non-SimpleOS
hosts and before registration.

## Entries

- **FILE.md** — this manifest.
- **contained_write_v1.spl** — SimpleOS provider-hook dispatch for contained write/read grants (falls back to `contained-write-unimplemented-simpleos` / `contained-read-unimplemented-simpleos`).
- **app_container_v1.spl** — SimpleOS provider-hook dispatch for the app sandbox (falls back to `app-sandbox-unimplemented-simpleos`).
- **containment_v1.spl** — SimpleOS provider-hook dispatch for SOSIX containment (falls back to `containment-unimplemented-simpleos`).

## Child Manifests

| Path | Description |
|---|---|
| `x86_64/FILE.md` | simpleos/x86_64 variant |
| `aarch64/FILE.md` | simpleos/aarch64 variant |
| `riscv32/FILE.md` | simpleos/riscv32 variant |
| `riscv64/FILE.md` | simpleos/riscv64 variant |
