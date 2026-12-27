# GH RC Local Deploy Agent — Pure-Simple Compiler, Build Runner & Test Runner

**Use when:** Setting up or refreshing local `bin/release/<triple>/` binaries for fast native `file -> obj` compilation and test execution instead of slow Rust-seed fallback or full local bootstrap rebuilds.
**Skills:** `/gh-rc-local-deploy`, `/gh-tools-release`, `/bootstrap`

## Managed Binaries (`bin/release/<triple>/`)

1. **`simple{.exe}`** — Full-CLI Stage-4 pure-Simple compiler (`rc-*` / `compiler-v*` releases).
2. **`simple_build_runner{.exe}`** — Native parallel `file -> obj` build runner (`tools-*` / `tools-v*` releases).
3. **`simple_test_runner{.exe}`** — Native test runner (`tools-*` / `tools-v*` releases).

## Workflow

```sh
# 1. Run offline self-tests first
sh scripts/release/deploy-gh-rc-local.shs --selftest

# 2. Preview detected host platform, triple, and destination
sh scripts/release/deploy-gh-rc-local.shs --dry-run

# 3. Deploy newest SHA-256-verified pure-Simple RC binaries locally
sh scripts/release/deploy-gh-rc-local.shs

# Optional: override Windows ABI (mingw vs msvc), repo root, or local fallback dir
SIMPLE_WINDOWS_ABI=msvc sh scripts/release/deploy-gh-rc-local.shs --require-all --fallback-dir <essentials-dir>
```

## Mandatory Guardrails

- **Never deploy Rust seed (`WARNING: Bootstrap binary` / `Rust seed`)** or a `PHASE=1..3` `simple-bootstrap` SPK binary onto `bin/release/<triple>/simple{.exe}`; `deploy-gh-rc-local.shs` rejects them automatically and scans earlier `rc-*` tags until a verified Stage-4 full-CLI binary passes `--version` and `-c 'print "gh-rc-deploy-ok"'`.
- **Verify SHA-256 + archive safety** before extracting/copying into `bin/release/<triple>/`.
- **Audit provenance receipt:** check `bin/release/<triple>/GH_RC_DEPLOY.sdn` after deployment to confirm all 3 binaries, source RC tags, and SHA-256 digests.
- **Partial `tools-*` releases:** `deploy-gh-rc-local.shs` scans earlier `tools-*` releases automatically if the newest `tools-*` release omitted `simple_build_runner` or `simple_test_runner`. Pass `--fallback-dir <dir>` only with an identically verified Phase-4 essentials output directory when no published `tools-*` tag carries a binary yet.
- **Default `file -> obj` rule:** Deployed `simple` + `simple_build_runner` (and even the Rust seed) run strictly in `file -> obj` mode (`--compile-mode=file`, `SIMPLE_FILE_WORKERS=1`). Never enable phased/shard HIR/MIR/OBJ builds unless the user explicitly allows it (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`; non-boolean `SIMPLE_FILE_WORKERS` like `=2` is always rejected).
