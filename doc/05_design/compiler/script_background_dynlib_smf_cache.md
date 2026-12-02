# Background Script Compilation & Packed Library Cache Config Design

Status: design + config policy, 2026-12-02.

## 1. Purpose

Unified configuration and format-selection policy for background script
compilation and packed library caching across Simple hosts and SimpleOS. The
policy chooses between packed `.lsm` / `.smf` module archives, host native
shared libraries (`lib<pkg>.{so,dylib,dll}`), and sandboxed JIR/SMF artifacts
while enforcing fail-closed isolation for untrusted web page scripts.

## 2. Layering & Owned Files

| Layer | Module / File | Responsibility |
|---|---|---|
| Repo defaults | `config/script_compile.sdn` | Canonical repository default policy under `script_compile:` |
| Pure common policy | `src/lib/common/script_host/script_compile_config.spl` | SDN parser, validation, format resolution, background thresholds, env/CLI merge, deterministic `v1` cache key (zero OS/IO/env imports) |
| Host loader | `src/lib/nogc_sync_mut/script_cache/config_loader.spl` | Reads repo + user SDN files via `std.io_runtime`, merges env vars and CLI flags, preserves provenance (`source`) |

## 3. Configuration Precedence & Provenance

Layers apply from lowest to highest precedence, preserving provenance in
`ScriptCompileConfig.source`:

1. `"default"` — compiled defaults (`script_compile_config_default()`)
2. `"repo_config"` — `config/script_compile.sdn` (when present)
3. `"user_config"` — `~/.config/simple/script_compile.sdn` (optional partial override layered per-key onto repo config)
4. `"env"` — `SIMPLE_SCRIPT_FORMAT` (`auto|smf|dynlib`), `SIMPLE_SCRIPT_BG_COMPILE` (`true|false|1|0`), `SIMPLE_SCRIPT_PACK_LIBS` (`true|false|1|0`)
5. `"cli"` — `--script-format=auto|smf|dynlib`, `--no-script-bg-compile`, `--script-bg-compile`, `--script-pack-libs=true|false`

Invalid syntax, unknown keys in `script_compile:`, non-positive integers
(`leaf_script_bg_min_runs < 1` or `max_bg_workers < 1`), empty `cache_dir`, or
unknown enum/boolean values fail closed with `Err(...)`.

## 4. `auto` | `smf` | `dynlib` Format Switching & Granularity

`script_compile_resolve_format(cfg, kind, host_os, is_simpleos)` selects the
target cache artifact format:

| `ScriptCompileTargetKind` | `auto` Policy | Explicit `smf` | Explicit `dynlib` | Granularity |
|---|---|---|---|---|
| `TrustedLibrary` | `"dynlib"` on hosted OS when `pack_libraries: true`; `"smf"` on SimpleOS or when `pack_libraries: false` | `"smf"` | `"dynlib"` | Packed per-package (`lib<pkg>.{so,dylib,dll}` or `.lsm`) |
| `TrustedLeafScript` | `"smf"` | `"smf"` | `"dynlib"` | Per-leaf script unit |
| `HostileWebPage` | **`"jir_smf"` (forced)** | **`"jir_smf"` (forced)** | **`"jir_smf"` (forced)** | Sandboxed JIR/SMF hotspot entry |

Host shared library extensions (`script_compile_dynlib_ext(host_os)`):

- `linux`, `freebsd`, `bsd` variants -> `.so`
- `macos`, `darwin` -> `.dylib`
- `windows` (`win32`, `win64`, `mingw`) -> `.dll`

## 5. Security Invariant: Fail-Closed `HostileWebPage -> "jir_smf"`

Untrusted page scripts (`ScriptCompileTargetKind.HostileWebPage`) MUST NEVER
be compiled to or loaded as host `dynlib` or unsandboxed native `smf`:

1. **Config parse gate:** `script_compile_config_parse_sdn` and
   `script_compile_config_apply_sdn` reject ANY `web_hostile_format != "jir_smf"`
   (including `"dynlib"`, `"smf"`, `"auto"`, `"JIR_SMF"`, or empty).
2. **Resolution gate:** `script_compile_resolve_format` checks
   `HostileWebPage` first and unconditionally returns `"jir_smf"`, regardless of
   `artifact_format`, `pack_libraries`, `host_os`, env vars, or CLI flags.

## 6. Background Compile Threshold & Worker Budget

`script_compile_should_bg_build(cfg, kind, observed_runs, elapsed_ms)`:

- When `cfg.background == false`, returns `false` for all targets.
- When `cfg.background == true`:
  - `TrustedLibrary`: always `true` (pre-pack and warm library bundles in background).
  - `TrustedLeafScript`: `observed_runs >= cfg.leaf_script_bg_min_runs` (default `2`) **or** `elapsed_ms >= 50` (skip background builds for trivial one-shot scripts).
  - `HostileWebPage`: `true` (hotspot JIR/SMF cache only; never host `dynlib`).

`max_bg_workers` (default `2`, validated `>= 1`) bounds concurrent background
compile jobs spawned by the cache builder.

## 7. Cache Key & Atomic Publish Contract

`script_compile_cache_key_v1(kind, resolved_format, source_sha256, dep_digest, target_triple, abi_version)`
produces a deterministic, length-delimited, filesystem-safe key (`scv1_<hex32>`)
from two domain-separated FNV-1a64 digests over all six compile axes. Changing any
axis or field boundary invalidates the key.

Downstream cache builders publishing into `cfg.cache_dir` (default
`.build/script_cache`) follow the repository's atomic publish discipline:

1. Write artifact bytes to a temporary sibling path inside `cfg.cache_dir`.
2. Verify format magic/integrity and digest before exposure.
3. Atomically rename (`tmp -> final`) so concurrent readers never observe torn
   `.lsm`, `.smf`, `.jir_smf`, or `lib<pkg>.{so,dylib,dll}` files.
