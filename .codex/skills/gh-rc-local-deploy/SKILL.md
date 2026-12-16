---
name: gh-rc-local-deploy
description: Deploy prebuilt pure-Simple simple compiler, simple_build_runner, and simple_test_runner from GitHub RC releases into local bin/release/<triple>/ for native performance.
---

# GH RC Local Performance Deploy

Deploy prebuilt pure-Simple **`simple`**, **`simple_build_runner`**, and **`simple_test_runner`** binaries from GitHub RC releases (`rc-*` / `compiler-v*` and `tools-*` / `tools-v*`) into `<root>/bin/release/<triple>/`.

`bin/simple.cmd` and POSIX launchers resolve `<root>/bin/release/<triple>/simple{.exe}` before the slower Rust seed (`bin/simple{.exe}`), giving full native `file -> obj` and test-runner performance without rebuilding Phase 1–4 locally.

## Commands

```sh
# 1. Verify offline fail-closed self-tests
sh scripts/release/deploy-gh-rc-local.shs --selftest

# 2. List ranked Compiler RC and Tools RC candidates
sh scripts/release/deploy-gh-rc-local.shs --list

# 3. Preview detected platform, triple, and deploy target
sh scripts/release/deploy-gh-rc-local.shs --dry-run

# 4. Deploy into current repo (bin/release/<triple>/)
sh scripts/release/deploy-gh-rc-local.shs

# 5. Deploy MSVC variant explicitly or into another repo/worktree root
sh scripts/release/deploy-gh-rc-local.shs --platform windows-x86_64-msvc --root /path/to/repo

# 6. Fail closed unless all 3 binaries are deployed (optionally supplying verified Phase-4 essentials fallback)
sh scripts/release/deploy-gh-rc-local.shs --require-all --fallback-dir build/ladder-out/windows-x86_64-msvc-p4/essentials
```

## Safety & Verification Rules

1. **SHA-256 & Archive Integrity:** Every artifact must pass matching `.sha256` verification via `host_sha256_file` and tarball safety checks (no `..`, absolute paths, symlinks, or hardlinks).
2. **Full-CLI Compiler Gate (`simple`):** `deploy-gh-rc-local.shs` rejects Rust-seed banners (`WARNING: Bootstrap binary` / `Rust seed`) and `PHASE=1..3` bootstrap-only `.spk` binaries; it automatically scans earlier `rc-*` releases until a Stage-4 compiler passes `--version` and `-c 'print "gh-rc-deploy-ok"'`.
3. **Partial Tools Fallback:** If the newest `tools-*` release is partial (e.g. `simple_test_runner` only), `deploy-gh-rc-local.shs` continues scanning earlier `tools-*` tags for `simple_build_runner`.
4. **Provenance Receipt:** Inspect `bin/release/<triple>/GH_RC_DEPLOY.sdn` to verify installed versions and hashes.
5. **`file -> obj` Default:** Use the deployed `simple` + `simple_build_runner` in default `file -> obj` mode; never pass `--build-mode=phased` / `--compile-mode=shard` unless debugging with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`.
