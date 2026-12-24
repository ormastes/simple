# Simple 1.0 Clean-Host Install, Build, Deploy, and Rollback Guide

**Release Line:** `release/1.0.0` (`1.0.0-rc.1`)  
**Version Authority:** [release/version.sdn](../../../release/version.sdn)  
**Channel Support Policy:** [release/support.sdn](../../../release/support.sdn)  
**CI Platform Tiers:** [config/ci_platform_tiers.sdn](../../../config/ci_platform_tiers.sdn)  
**Runtime Family Matrix:** [runtime_family_support_matrix.md](../../04_architecture/runtime/runtime_family_support_matrix.md)

---

## 1. Release Product Roles

Simple publishes four distinct release roles so application teams know the exact guarantee of each downloaded artifact:

| Product Role | Artifact Scope | Supported Commands |
|---|---|---|
| `bootstrap_compiler` | Staged Stage 3 bootstrap compiler (`simple-bootstrap`) | `compile --format=smf`, `native-build` |
| `hosted_sdk` | Full Phase 4+ compiler + standard library for a qualified triple/ABI/runtime family | `build`, `run`, `test`, `check`, `compile`, `native-build`, `pkg`, `install` |
| `developer_tools` | Independently tagged CLI/editor/debug bundle matched to an exact compiler digest | `fmt`, `lint`, `lsp`, `dap`, `mcp`, `repl`, `spipe-docgen` |
| `optional_product` | Narrowly scoped profiles (JIT, embedded/RTOS, GUI, web, hardware/Trace32) | Declared per-product receipt |

---

## 2. Host Prerequisites (CI-Stable Triples)

| Target Triple | Required Host Toolchain | Notes |
|---|---|---|
| `x86_64-unknown-linux-gnu` | glibc host, LLVM/Clang or admitted linker (`lld`/`mold`), `sh`, `sha256sum` | Primary stable-channel qualifying host |
| `aarch64-unknown-linux-gnu` | glibc ARM64 host, admitted LLVM/Clang + `mold`/`lld` | Native ARM64 execution requires admitted codegen tools |
| `aarch64-apple-darwin` | Xcode Command Line Tools (`clang`, `ld`) | Relocated dynamic library discovery verified |
| `x86_64-pc-windows-gnu` | Repo-managed `llvm-mingw` UCRT toolchain | Verify DLL closure and paths with spaces/Unicode |
| `x86_64-pc-windows-msvc` | Visual Studio Build Tools / Windows SDK + LLVM `clang-cl` | Run outside build shell after qualification |

---

## 3. Clean-Host Installation & Verification

1. **Install into an isolated user prefix** (without a compiler source checkout):
   ```bash
   mkdir -p "$HOME/.local/simple/1.0.0-rc.1"
   tar -xzf simple-sdk-1.0.0-rc.1-<triple>.spk -C "$HOME/.local/simple/1.0.0-rc.1"
   export PATH="$HOME/.local/simple/1.0.0-rc.1/bin:$PATH"
   ```
2. **Verify artifact identity and role:**
   ```bash
   sha256sum simple-sdk-1.0.0-rc.1-<triple>.spk
   simple --version
   simple --help
   ```
3. **Build, test, and run a standalone application:**
   ```bash
   simple check src/
   simple test
   simple native-build --entry src/main.spl --output ./my_app
   ./my_app
   ```
   Up to rc.82 these commands do not work for every project. See
   [Current limits](#current-limits-of-an-installed-package).
4. **Portable deployment:** copy `./my_app` and any declared shared runtime dependencies from the release manifest to a clean target host that has no Simple source checkout, then run `./my_app`.

---

### Current limits of an installed package

Measured with the rc.82 Linux ARM64 `simple-bootstrap` package on 2026-12-23,
with only its `bin/` on `PATH`. That package has no `simple test` and no
`simple lint`.

- **The project must be a Git repository.** `compile` and `native-build` read
  the project through Git. In a plain directory they stop with
  `source-inventory-root-not-git`. Run `git init`, add your sources and commit.
- **Name the source directory.** Without `--source`, `native-build` stops with
  `SOURCE_ROOT_MAPPING_MISSING: src/app`.
- **A program that imports `std` needs a copy of the library in the project.**
  Without it the import is unresolved. Copy the two directories from the
  package and commit them:

  ```bash
  cd my_project                      # a Git repository with src/main.spl
  pkg=<unpacked package directory>
  mkdir -p src/lib src/compiler
  cp -R "$pkg/src/lib/common" src/lib/
  cp -R "$pkg/src/compiler/00.common" src/compiler/
  git add -A && git commit -m "Copy the Simple library"
  simple native-build --source src --entry src/main.spl --output ./my_app
  ./my_app
  ```

  Measured with a program that imports `std.common.ascii_pure`. For
  other modules, such as `std.spec`, copy all of `src/lib` (not measured). Delete the old copy
  and copy again when you change the compiler version.
- **Do not link to `bin/simple`.** Put the directory on `PATH` instead: a link
  to the launcher fails with `simple-runtime: not found`.

Fixed in source after rc.82, not yet in a published package: `run` finds the
library without a copy, `native-build` of a program that imports `std` works without
one too, links to the launcher work, and `--source` is optional.
Record: [released_compiler_unusable_in_user_git_project](../../08_tracking/bug/released_compiler_unusable_in_user_git_project_2026-12-23.md).

---

## 4. Offline Frozen-Lock Packages & Rollback

- **Freeze & export offline inputs:** resolve dependencies on a connected machine, commit the lockfile, and export the offline registry snapshot (`src/app/pkg/registry_offline.spl`, `src/app/pkg/registry_graph_replay.spl`).
- **Disconnected rebuild:** install with `--frozen --offline` against the validated snapshot. Expired metadata or lock drift fails closed before activation.
- **Deterministic rollback:** keep the previous versioned prefix (`$HOME/.local/simple/<prev-version>`) intact until the new generation passes health checks; switching the active symlink/PATH back to `<prev-version>` restores the previous working toolchain immediately.

---

## 5. Developer Tools & Editor Integration

Commands are projected from the canonical CLI registry (`src/app/cli/dispatch/table.spl`):
- **LSP:** `simple lsp` (stdio JSON-RPC 2.0; see [lsp_revision_bound_code_actions.md](../tooling/lsp_revision_bound_code_actions.md))
- **DAP:** `simple dap` (local interpreter adapter supports breakpoints, stepping, reset/reload; unsupported reverse-step/watchpoint/address-breakpoint capabilities are explicitly disabled)
- **REPL:** `simple repl` (persistent effect-isolated session; `:reset` or `:clear` resets bindings)
- **MCP:** `simple mcp` / `@simple-lang/mcp-server` (see [ai_cli_registration.md](../app/llm/ai_cli_registration.md))

---

## 6. Windows (spm SDK install)

1. **Get spm:** download `simple-spm-<ver>-<platform>.msi` from the GitHub release and run it.
2. **Install the SDK:** `spm simple install --profile=sdk` (add `--channel=rc` for release candidates).
3. **MSVC vs GNU:** the default is the GNU-ABI build (`windows-x86_64`). The MSVC build (`windows-x86_64-msvc`) is chosen automatically when `VCINSTALLDIR` or `VSINSTALLDIR` is set (a Visual Studio developer prompt), or explicitly with `SIMPLE_WINDOWS_ABI=msvc`. An explicit `SIMPLE_WINDOWS_ABI` (e.g. `gnu`) always wins over auto-detection.
4. **Install dir:** `%APPDATA%\simple\sdk`; override with `SIMPLE_SDK_DIR`.
5. **PATH:** spm does not edit PATH. After install it prints the exact commands; for the default dir:
   - PowerShell, this session: `$env:Path = "$env:APPDATA\simple\sdk\bin;$env:Path"`
   - PowerShell, persistent: `[Environment]::SetEnvironmentVariable('Path', "$env:APPDATA\simple\sdk\bin;" + [Environment]::GetEnvironmentVariable('Path','User'), 'User')`

   On Linux/macOS the equivalent is `export PATH="<sdk dir>/bin:$PATH"`.
