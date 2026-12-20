# macos — platform variant (src/lib/nogc_sync_mut/sosix)

Platform variant directory per doc/04_architecture/platform/platform_variant_directory_rule.md
(OS -> ABI -> arch). Delegates macOS containment and contained grants to
`src/lib/nogc_sync_mut/io/darwin_seatbelt_contain_owner_v1.spl`.

## Entries

- **FILE.md** — this manifest.
- **contained_write_v1.spl** — contained write/read grant validation delegating to `darwin_seatbelt_contain_owner_v1.spl` on macOS (`contained-write-unimplemented-macos` / `contained-read-unimplemented-macos` off macOS).
- **app_container_v1.spl** — typed refusal for the app sandbox (`app-sandbox-unimplemented-macos`).
- **containment_v1.spl** — SOSIX containment surface delegating to `darwin_seatbelt_contain_owner_v1.spl` on macOS (write confinement, network isolation, process-group kill via `/usr/bin/sandbox-exec`; `containment-unimplemented-macos` off macOS).

## Child Manifests

| Path | Description |
|---|---|
| `x86_64/FILE.md` | macos/x86_64 variant |
| `aarch64/FILE.md` | macos/aarch64 variant |
