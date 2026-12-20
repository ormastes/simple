# SmfManifest written but never verified on load
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Filed:** 2026-08-17
**Status:** fix-implemented-verification-pending (source_hash check 2026-08-17; options/config check 2026-12-11 — see end)
**Area:** compiler / cache consistency

## Claim audit vs `.claude/rules/commands.md`

| documented claim | status 2026-08-17 |
|---|---|
| `interface_digest_of` has zero callers | **HOLDS in `src/`** — `src/compiler/80.driver/cache/action_key.spl:199` is the only definition and the only `src/` occurrence besides two doc comments. It IS exercised by `test/01_unit/compiler/cache/action_key_spec.spl`, so "never computed" is true of the product but not of the test tree. |
| `DependencyEntry.needs_recompile` is one-hop and never called | **HOLDS**; line number moved to `driver_build/incremental.spl:280`. Other `needs_recompile` hits are unrelated symbols in `incremental.spl`, `incremental_builder.spl`, and the Rust seed. |
| `action_key.spl` / `cas_store.spl` not exported from `cache/__init__.spl` | **HOLDS** — `__init__.spl` exports only `cache_types`, `cache_validator`, `compile_options_hash`, `lazy_section`. |
| path `driver_build/cache/action_key.spl` | **CHANGED** — the cache package is `src/compiler/80.driver/cache/`, not under `driver_build/`. |
| `SmfManifestEntry` carries `source_hash`, no interface digest | **HOLDS**. |
| "`SmfManifest` is written but never verified on load" | **CHANGED, and understated.** A validator *is* called — but not on the manifest. |

## What was actually wrong

`driver_api_interpret.try_load_smf_cached` is the only consumer. It loaded
`build/smf/manifest.sdn`, found the row for the source, and used **only
`smf_path`** from it. Every other recorded field — `source_hash`, `backend`,
`opt_level`, `release`, `debug_info`, `gc_off`, `profile`, `allowed_families` —
was parsed by `parse_manifest_entry_line` and discarded. The only freshness
evidence was `validate_smf`, which checks the hash stored *inside* the .smf that
the possibly-stale manifest row pointed at.

Two consequences:

1. **The manifest row itself was unverified.** A row is trusted to name the
   right artifact, and the artifact then vouches for itself.
2. **The recorded build configuration is never compared.** The call passes
   `compile_options_hash_zero()`, and `validate_smf` skips its Level-3 options
   comparison entirely when the supplied hash is zero. An SMF compiled
   `--release` on the LLVM backend is executed unchanged for a plain interpret
   run.

Also fixed in passing: `var smf_entry = manifest.entries[0]` — an integer index
into a `Dict<text, SmfManifestEntry>`, evaluated unconditionally as a placeholder
before the real lookup was assigned over it.

## Why this is reachable, not theoretical

`rt_hash_text` returns 0 for every input on the JIT/native path (see
`rt_hash_text_returns_zero_under_jit_cache_freshness_vacuous_2026-08-17.md`),
which makes `validate_smf`'s source-hash comparison vacuously true. With the
manifest unverified and the artifact's self-check degenerate, **nothing at all
stood between a stale .smf and execution**.

## Fix landed

`smf_manifest_entry_matches_source(entry, source_text)` in
`src/compiler/80.driver/watcher/smf_manifest.spl` — fail-closed:

- `entry.source_hash == 0` (the sentinel both writers record when the source
  could not be read) is never trusted;
- empty/unreadable live source is never trusted;
- any mismatch rejects.

`try_load_smf_cached` now reads the live source and rejects the cache hit unless
the manifest row verifies, falling back to a full interpret.

Runnable check (verdict is the last stdout line, exit 0 = PASS):

```
bin/simple run scripts/check/check-smf-manifest-source-hash-verification.spl
```
Measured 2026-08-17: `PASS — 4 case(s) checked, 0 failed`.
Spec: `test/01_unit/compiler/cache/smf_manifest_source_hash_verification_spec.spl`.

## Still open

- The recorded build configuration (`backend`, `opt_level`, `release`,
  `debug_info`, `gc_off`, `profile`, `allowed_families`) is still never compared
  at load. Closing it means plumbing the requested `CompileOptions` into
  `try_load_smf_cached` and passing a real `CompileOptionsHash` to
  `validate_smf` instead of `compile_options_hash_zero()`.
- Writer/reader path mismatch: `driver_aot_pipeline.spl:166` records the
  manifest at `<native_build_cache_dir>/manifest.sdn`, while the reader always
  loads `SMF_MANIFEST_DEFAULT_PATH` = `build/smf/manifest.sdn`. Only the
  watcher lane's entries are ever seen.
- Dependency-aware / partial rebuild (`interface_digest_of`, `simple.sdn`
  traversal) remains out of scope and unimplemented.


---

## Triage 2026-11-13 (lane p3-misc-b) — remaining items deliberately NOT pursued here

Re-read `src/compiler/80.driver/driver_api_interpret.spl:56-110` at
release/1.0.0 tip: the source-hash row verification, fail-closed sentinel,
interface-digest gate, and host-ABI gate are all in place and wired
(`try_load_smf_cached` rejects on `smf_manifest_entry_matches_source` mismatch
and on iface/ABI gate non-admission). The still-open items stand:

1. Passing a real `CompileOptionsHash` instead of `compile_options_hash_zero()`
   is a NO-OP on every current execution lane: `rt_hash_text` returns 0 for all
   inputs under JIT/native (bug `rt_hash_text_returns_zero_under_jit_cache_freshness_vacuous_2026-08-17`),
   so any options hash computed today equals the zero sentinel and
   `validate_smf` keeps skipping Level-3 comparison. The change only becomes
   load-bearing after the rt_hash_text fix lands — it belongs in that lane,
   not here, where it would be unverifiable dead code in Tier-1 driver/cache
   admission path (blast radius: every cached interpret load).
2. Writer/reader path mismatch (`driver_aot_pipeline.spl` records at
   `<native_build_cache_dir>/manifest.sdn` vs reader pinned to
   `build/smf/manifest.sdn`) needs an owner decision on the canonical manifest
   location; not a bounded side-fix.
3. Dependency-aware rebuild stays out of scope per the record.

No code change this lane; recorded for the owning cache lane.

---

## Options/config check implemented 2026-12-11 (lane sub4-smf-bugs)

**Status: fix-implemented-verification-pending.**

The 2026-11-13 reason for not doing this ("a NO-OP while `rt_hash_text`
returns 0") no longer holds: that bug is RESOLVED, and `try_load_smf_cached`
no longer calls `validate_smf` at all, so there is no options hash to pass.
Unit identity already compares iface/ABI/target/profile/families between the
row and the SMF image, but nothing compared the row with the *run*.

- `smf_manifest_entry_matches_build_config` (`watcher/smf_manifest.spl`),
  fail-closed: `gc_off`, `release`, `debug_info`, `opt_level`, `profile`
  must equal; `allowed_families` compare as sets; a requested backend of
  `auto`/`""` does not constrain, an explicit one must equal (an empty
  recorded backend never matches it).
- `smf_cached_entry_matches_run_options` (`driver_api_interpret.spl`) applies
  it with the fallback interpret's own options
  (`driver_interpret_compile_options_v1`, opt level via
  `compileoptions_effective_mir_opt_level`, the same normalisation the
  `compile_to_smf` writer records). `try_load_smf_cached` calls it after the
  source-hash check and before reading the SMF; a mismatch is a miss.
- A watcher-default row (`watcher_config_default`: auto/0/false/true/false/dev/[])
  still matches a plain interpret run.

Spec `test/01_unit/compiler/80.driver/smf_manifest_build_config_verification_spec.spl`:
red 0/10 (functions not found; wiring check `expected -1 to be greater than ...`),
green 10/10. Neighbours: `rb_load_cached_admission_spec` 4/4,
`smf_unit_identity_roundtrip_spec` 4/4,
`smf_manifest_source_hash_verification_spec` 6/7 before and after (the failing
example calls `smf_manifest_entry_new_with_iface_and_mcdc`, which does not
exist in src — pre-existing, not this change).

Still open, unchanged: writer/reader manifest path mismatch (owner decision),
dependency-aware rebuild (out of scope).

Evidence binary /home/yoon/dev/simple/bin/local/simple (55214880 bytes, mtime 2026-12-07 14:41:41, --version: Rust bootstrap seed warning banner).

### Follow-up 2026-12-11: default writer rows must hit (Fable review)

Probed the defaults a plain `native-build hello.spl --emit-smf` resolves
(`cli_native_build_resolve_mode_v1` + `focused_native_build_target_profile_v1`
on the evidence binary): `release=false backend=llvm opt=2
debug_info=line-tables (true) profile=dev`, families `[]`. The first gate
compared opt_level against the plain run's effective level 0, so that row
could never hit. opt_level is a speed knob: it is now compared only when the
run requests one (`CompileOptions.opt_level` is `Some`); release/debug_info/
gc_off/profile/families stay strict.

Found while building the hit harness: **no row could ever be a full hit
before this lane either** — `try_load_smf_cached` reached
`validate_dependencies`, which was private in `cache/cache_validator.spl`, and
died with a semantic visibility error. It is now `pub`.

`try_load_smf_cached` is split into `smf_cached_admit_path` (every admission
check, no execution; `Ok(Some(smf_path))` / `Ok(None)` / `Err`) plus the run.
`rb_load_cached_admission_spec` gains fully admissible artifacts (source hash,
dependency, unit identity): default native-build row and default watcher row
are admitted, `--release` and no-debug-info rows miss. Red: with the old
opt rule restored by mutation, `expected <miss> to equal
build/smf/rbload_<pid>_nbdefault.smf` (7/8); first attempt before the split
also hit the `validate_dependencies` visibility error. Green 8/8;
build-config spec 11/11; unit identity roundtrip 4/4.

Not admission, recorded for the seed owner: executing an admitted stub SMF on
the 2026-12-07 seed throws `unknown extern function: rt_file_view_map_ro_open_v1`
on the first execution in a process (the name is absent from that binary,
present in the seed source), which is why the harness asserts admission
rather than execution.
