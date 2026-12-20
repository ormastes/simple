# Lane 6 Qualification: Loader RSS, Disk-Cache p50, Linker Size Policy & `spm` App Hints

> Qualifies the four Lane 6 deliverables on `release/1.0.0`: 1. Single-pass `SharedExecMapper.unmap_symbols`, `release_retained_generations()`, and `JitInstantiator.destroy()` teardown ordering so retained RX mappings and caches release cleanly without `+23.1%` peak RSS regression or O(K*N) dict rebuilds. 2. Disk-cache steady-state `.idx` scan skipping in `_dcb_cleanup_by_source_indexes` and `.used` marker cleanup reuse of `live_entries` while preserving `.idx.lock` sidecar semantics and eviction-triggered orphan reaping. 3. Widened `llvm_native_prefers_size_linker_v1` policy for multi-object size/prod Linux `core-c-bootstrap` builds while keeping debug/cross/override/Stage4 builds intact. 4. Backward-compatible `SpmManifest` `app_profile:` / `build_hints:` parsing/writing and `spm init` / `spm create` / `spm new` profile-tailored scaffolding.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Lane 6 Qualification: Loader RSS, Disk-Cache p50, Linker Size Policy & `spm` App Hints

Qualifies the four Lane 6 deliverables on `release/1.0.0`: 1. Single-pass `SharedExecMapper.unmap_symbols`, `release_retained_generations()`, and `JitInstantiator.destroy()` teardown ordering so retained RX mappings and caches release cleanly without `+23.1%` peak RSS regression or O(K*N) dict rebuilds. 2. Disk-cache steady-state `.idx` scan skipping in `_dcb_cleanup_by_source_indexes` and `.used` marker cleanup reuse of `live_entries` while preserving `.idx.lock` sidecar semantics and eviction-triggered orphan reaping. 3. Widened `llvm_native_prefers_size_linker_v1` policy for multi-object size/prod Linux `core-c-bootstrap` builds while keeping debug/cross/override/Stage4 builds intact. 4. Backward-compatible `SpmManifest` `app_profile:` / `build_hints:` parsing/writing and `spm init` / `spm create` / `spm new` profile-tailored scaffolding.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PERF-Q4-LDR-SPM-BUILD |
| Category | Performance / Memory / Storage / Tooling |
| Difficulty | 4/5 |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/compiler/perf/simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md |
| Design | doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md |
| Source | `test/05_perf/qualification/loader_cache_and_spm_hints_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Qualifies the four Lane 6 deliverables on `release/1.0.0`:
1. Single-pass `SharedExecMapper.unmap_symbols`, `release_retained_generations()`, and
   `JitInstantiator.destroy()` teardown ordering so retained RX mappings and caches
   release cleanly without `+23.1%` peak RSS regression or O(K*N) dict rebuilds.
2. Disk-cache steady-state `.idx` scan skipping in `_dcb_cleanup_by_source_indexes`
   and `.used` marker cleanup reuse of `live_entries` while preserving `.idx.lock`
   sidecar semantics and eviction-triggered orphan reaping.
3. Widened `llvm_native_prefers_size_linker_v1` policy for multi-object size/prod
   Linux `core-c-bootstrap` builds while keeping debug/cross/override/Stage4 builds intact.
4. Backward-compatible `SpmManifest` `app_profile:` / `build_hints:` parsing/writing
   and `spm init` / `spm create` / `spm new` profile-tailored scaffolding.

## Scenarios

### Lane 6: Loader RSS, Disk-Cache p50, Linker Size Policy & spm App Hints

#### unmaps symbol batches in one pass and frees retained RX mappings on JitInstantiator.destroy

- Map 40 symbols across 4 owners via SharedExecMapper and batch-unmap half in one pass
   - Expected: mapped.is_ok() is true
   - Expected: mapper.stats().mapped_symbols equals `40`
   - Expected: mapper.stats().owner_count equals `4`
   - Expected: native_exec_memory_count() equals `base_count + 40`
   - Expected: mapper.retain_symbol("l6_sym_0", keep_addr) is true
   - Expected: unmapped equals `19`
   - Expected: mapper.stats().mapped_symbols equals `21`
   - Expected: mapper.lookup("l6_sym_0").is_some() is true
   - Expected: mapper.lookup("l6_sym_2").is_none() is true
   - Expected: native_exec_memory_count() equals `base_count + 21`
- Release retained generations explicitly and clear remaining RX slabs
   - Expected: mapper.has_retained_owners() is false
   - Expected: mapper.stats().mapped_symbols equals `0`
   - Expected: mapper.stats().owner_count equals `0`
   - Expected: mapper.stats().total_bytes equals `0`
   - Expected: native_exec_memory_count() equals `base_count`
   - Expected: native_exec_memory_total() equals `base_bytes`
- Verify JitInstantiator.destroy() frees retained JIT RX mappings and clears tables first
   - Expected: r1.is_success() is true
   - Expected: r2.is_success() is true
   - Expected: invalidated.len() equals `2`
   - Expected: jit.cached_count equals `0`
   - Expected: jit.exec_mapper.stats().mapped_symbols equals `0`
   - Expected: jit.exec_mapper.has_retained_owners() is false
   - Expected: native_exec_memory_count() equals `base_count`
   - Expected: native_exec_memory_total() equals `base_bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 67 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Map 40 symbols across 4 owners via SharedExecMapper and batch-unmap half in one pass")
val base_count = native_exec_memory_count()
val base_bytes = native_exec_memory_total()
var mapper = SharedExecMapper.new(SharedExecMapperConfig.default())
val code_stub: [u8] = [0x1Fu8, 0x20u8, 0x03u8, 0xD5u8, 0xC0u8, 0x03u8, 0x5Fu8, 0xD6u8]
var drop_set: Dict<text, bool> = {}
var i: i64 = 0
while i < 40:
    val sym = "l6_sym_{i}"
    val owner = "owner_{i % 4}.smf"
    val mapped = mapper.map_symbol(owner, sym, code_stub, false)
    expect(mapped.is_ok()).to_equal(true)
    if i % 2 == 0:
        drop_set[sym] = true
    i = i + 1
expect(mapper.stats().mapped_symbols).to_equal(40)
expect(mapper.stats().owner_count).to_equal(4)
expect(native_exec_memory_count()).to_equal(base_count + 40)

# Retain one symbol in drop_set to ensure unmap_symbols honors retention policy
val keep_addr = mapper.lookup("l6_sym_0").unwrap()
expect(mapper.retain_symbol("l6_sym_0", keep_addr)).to_equal(true)

val unmapped = mapper.unmap_symbols(drop_set)
expect(unmapped).to_equal(19)
expect(mapper.stats().mapped_symbols).to_equal(21)
expect(mapper.lookup("l6_sym_0").is_some()).to_equal(true)
expect(mapper.lookup("l6_sym_2").is_none()).to_equal(true)
expect(native_exec_memory_count()).to_equal(base_count + 21)

step("Release retained generations explicitly and clear remaining RX slabs")
mapper.release_retained_generations()
expect(mapper.has_retained_owners()).to_equal(false)
mapper.clear()
expect(mapper.stats().mapped_symbols).to_equal(0)
expect(mapper.stats().owner_count).to_equal(0)
expect(mapper.stats().total_bytes).to_equal(0)
expect(native_exec_memory_count()).to_equal(base_count)
expect(native_exec_memory_total()).to_equal(base_bytes)

step("Verify JitInstantiator.destroy() frees retained JIT RX mappings and clears tables first")
var jit = JitInstantiator.new(JitInstantiatorConfig(
    update_smf: false, max_depth: 50, enabled: true, verbose: false
))
jit.set_metadata_for_test("lane6_mod.smf", LoadedMetadata(
    possible: [
        PossibleInstantiation(template_name: "Vec", type_args: "i64", mangled_name: "Vec$i64"),
        PossibleInstantiation(template_name: "Vec", type_args: "text", mangled_name: "Vec$text")
    ],
    instantiations: []
))
jit.set_smf_semantic_keys("lane6_mod.smf", ["abi_v1"])
val r1 = jit.try_jit_instantiate("Vec$i64")
val r2 = jit.try_jit_instantiate("Vec$text")
expect(r1.is_success()).to_equal(true)
expect(r2.is_success()).to_equal(true)
expect(native_exec_memory_count()).to_be_greater_than(base_count)

# Invalidate one semantic key cohort (hits unmap_symbols path) then destroy
val invalidated = jit.invalidate_by_semantic_key("abi_v1")
expect(invalidated.len()).to_equal(2)
expect(jit.cached_count).to_equal(0)
jit.destroy()
expect(jit.exec_mapper.stats().mapped_symbols).to_equal(0)
expect(jit.exec_mapper.has_retained_owners()).to_equal(false)
expect(native_exec_memory_count()).to_equal(base_count)
expect(native_exec_memory_total()).to_equal(base_bytes)
```

</details>

#### skips redundant .idx reads when clean and reaps dead .idx and stale locks on eviction

- Record 12 live sources and verify clean reap pass deletes 0 live indexes
   - Expected: disk_cache_reap_orphans_at_v1(dir, now_s) equals `0`
   - Expected: disk_cache_reap_orphans_at_v1(dir, now_s) equals `0`
   - Expected: file_exists("{dir}/.by-source/src_0.idx") is true
   - Expected: file_exists("{dir}/.used/m_0.hir") is true
- Admit over storage cap to trigger sweep eviction, then reap dead indexes and stale locks
   - Expected: adm.admitted is true
   - Expected: reaped_idx equals `adm.evicted`
   - Expected: reaped_locks equals `adm.evicted`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Record 12 live sources and verify clean reap pass deletes 0 live indexes")
val dir = _lane6_temp_dir("dcb")
val limits = _lane6_cache_limits(2, 1000000)
var i: i64 = 0
while i < 12:
    val name = "m_{i}.hir"
    val _w = file_write("{dir}/{name}", "0123456789")
    disk_bound_mark_used(dir, "{dir}/{name}")
    val _ev = disk_cache_source_record_v1(dir, "src_{i}", name, limits)
    i = i + 1

val now_s = time_now_seconds()
expect(disk_cache_reap_orphans_at_v1(dir, now_s)).to_equal(0)
expect(disk_cache_reap_orphans_at_v1(dir, now_s)).to_equal(0)
expect(file_exists("{dir}/.by-source/src_0.idx")).to_equal(true)
expect(file_exists("{dir}/.used/m_0.hir")).to_equal(true)

step("Admit over storage cap to trigger sweep eviction, then reap dead indexes and stale locks")
val small_limits = _lane6_cache_limits(2, 60)
val adm = disk_cache_admit_v1(dir, 15, 120, small_limits)
expect(adm.admitted).to_equal(true)
expect(adm.evicted).to_be_greater_than(0)
val reaped_idx = disk_cache_reap_orphans_at_v1(dir, now_s)
expect(reaped_idx).to_equal(adm.evicted)
val reaped_locks = disk_cache_reap_orphans_at_v1(dir, now_s + 7200)
expect(reaped_locks).to_equal(adm.evicted)
val _rm = dir_remove_all(dir)
```

</details>

#### widens LLD size-linker preference for Linux core-c-bootstrap size/prod builds without breaking contracts

- Verify opt_level == 1 always selects size linker
   - Expected: llvm_native_prefers_size_linker_v1(opt1, 16) is true
- Single-object and multi-object prod/stripped/no-ext core-c-bootstrap prefer LLD
   - Expected: llvm_native_prefers_size_linker_v1(prod, 1) is true
   - Expected: llvm_native_prefers_size_linker_v1(prod, 12) is true
   - Expected: llvm_native_prefers_size_linker_v1(stripped_dbg, 8) is true
   - Expected: llvm_native_prefers_size_linker_v1(no_ext, 8) is true
- Multi-object debug, cross-target, bare-metal, Stage4, and explicit override stay on default policy
   - Expected: llvm_native_prefers_size_linker_v1(dev_dbg, 8) is false
   - Expected: llvm_native_prefers_size_linker_v1(cross_win, 8) is false
   - Expected: llvm_native_prefers_size_linker_v1(bare, 8) is false
   - Expected: llvm_native_prefers_size_linker_v1(prod, 8) is false
   - Expected: llvm_native_prefers_size_linker_v1(prod, 8) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 65 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify opt_level == 1 always selects size linker")
var opt1 = NativeLinkOptions.default()
opt1.opt_level = 1
expect(llvm_native_prefers_size_linker_v1(opt1, 16)).to_equal(true)

if host_os() == "linux":
    val saved_linker = env_get("SIMPLE_LINKER") ?? ""
    val saved_stage4 = env_get("SIMPLE_BOOTSTRAP_STAGE4") ?? ""
    val saved_bundle = env_get("SIMPLE_NATIVE_RUNTIME_BUNDLE") ?? ""
    env_unset("SIMPLE_LINKER")
    env_unset("SIMPLE_BOOTSTRAP_STAGE4")
    env_unset("SIMPLE_NATIVE_RUNTIME_BUNDLE")

    step("Single-object and multi-object prod/stripped/no-ext core-c-bootstrap prefer LLD")
    var prod = NativeLinkOptions.default()
    prod.runtime_bundle = "core-c-bootstrap"
    prod.opt_level = 3
    prod.debug = false
    expect(llvm_native_prefers_size_linker_v1(prod, 1)).to_equal(true)
    expect(llvm_native_prefers_size_linker_v1(prod, 12)).to_equal(true)

    var stripped_dbg = NativeLinkOptions.default()
    stripped_dbg.runtime_bundle = "core-c-bootstrap"
    stripped_dbg.opt_level = 0
    stripped_dbg.debug = true
    stripped_dbg.strip_output = true
    expect(llvm_native_prefers_size_linker_v1(stripped_dbg, 8)).to_equal(true)

    var no_ext = NativeLinkOptions.default()
    no_ext.runtime_bundle = "core-c-bootstrap"
    no_ext.opt_level = 0
    no_ext.debug = true
    no_ext.startup_extensions = HostedStartupExtensionPolicy.Disabled
    expect(llvm_native_prefers_size_linker_v1(no_ext, 8)).to_equal(true)

    step("Multi-object debug, cross-target, bare-metal, Stage4, and explicit override stay on default policy")
    var dev_dbg = NativeLinkOptions.default()
    dev_dbg.runtime_bundle = "core-c-bootstrap"
    dev_dbg.opt_level = 0
    dev_dbg.debug = true
    dev_dbg.strip_output = false
    expect(llvm_native_prefers_size_linker_v1(dev_dbg, 8)).to_equal(false)

    var cross_win = prod
    cross_win.target_triple = "x86_64-pc-windows-gnu"
    expect(llvm_native_prefers_size_linker_v1(cross_win, 8)).to_equal(false)

    var bare = prod
    bare.bare_metal = true
    expect(llvm_native_prefers_size_linker_v1(bare, 8)).to_equal(false)

    val _s1 = env_set("SIMPLE_LINKER", "mold")
    expect(llvm_native_prefers_size_linker_v1(prod, 8)).to_equal(false)
    env_unset("SIMPLE_LINKER")

    val _s2 = env_set("SIMPLE_BOOTSTRAP_STAGE4", "1")
    expect(llvm_native_prefers_size_linker_v1(prod, 8)).to_equal(false)
    env_unset("SIMPLE_BOOTSTRAP_STAGE4")

    if saved_linker != "":
        val _r1 = env_set("SIMPLE_LINKER", saved_linker)
    if saved_stage4 != "":
        val _r2 = env_set("SIMPLE_BOOTSTRAP_STAGE4", saved_stage4)
    if saved_bundle != "":
        val _r3 = env_set("SIMPLE_NATIVE_RUNTIME_BUNDLE", saved_bundle)
```

</details>

#### parses and writes SpmManifest app_profile and build_hints backward-compatibly

- Verify legacy package.sdn parses with defaults and omits app_profile/build_hints on write
   - Expected: parsed_legacy.is_ok() is true
   - Expected: leg.name equals `legacy-pkg`
   - Expected: leg.profile equals ``
   - Expected: leg.uses_args is false
   - Expected: leg.uses_file_mmap is false
   - Expected: leg.startup_extensions is true
   - Expected: leg.ui_tier equals `none`
   - Expected: leg.gc_mode equals `nogc`
   - Expected: leg.strip is false
   - Expected: leg.linker_policy equals `auto`
   - Expected: legacy_written does not contain `app_profile:`
   - Expected: legacy_written does not contain `build_hints:`
- Verify every valid app profile applies hints and round-trips through package.sdn
   - Expected: is_valid_app_profile(prof) is true
   - Expected: applied.is_ok() is true
   - Expected: roundtrip.is_ok() is true
   - Expected: rt.profile equals `prof`
   - Expected: rt.uses_args equals `updated.uses_args`
   - Expected: rt.uses_file_mmap equals `updated.uses_file_mmap`
   - Expected: rt.startup_extensions equals `updated.startup_extensions`
   - Expected: rt.ui_tier equals `updated.ui_tier`
   - Expected: rt.gc_mode equals `updated.gc_mode`
   - Expected: rt.strip equals `updated.strip`
   - Expected: rt.linker_policy equals `updated.linker_policy`
   - Expected: is_valid_app_profile("nonexistent") is false
   - Expected: apply_profile_hints(SpmManifest.empty(), "nonexistent").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 53 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify legacy package.sdn parses with defaults and omits app_profile/build_hints on write")
val dir = _lane6_temp_dir("spm_manifest")
val legacy_path = "{dir}/legacy.sdn"
val legacy_text = "package:\n    name: \"legacy-pkg\"\n    version: \"1.2.3\"\n    license: MIT\n"
val _wl = file_write(legacy_path, legacy_text)
val parsed_legacy = parse_manifest(legacy_path)
expect(parsed_legacy.is_ok()).to_equal(true)
val leg = parsed_legacy.unwrap()
expect(leg.name).to_equal("legacy-pkg")
expect(leg.profile).to_equal("")
expect(leg.uses_args).to_equal(false)
expect(leg.uses_file_mmap).to_equal(false)
expect(leg.startup_extensions).to_equal(true)
expect(leg.ui_tier).to_equal("none")
expect(leg.gc_mode).to_equal("nogc")
expect(leg.strip).to_equal(false)
expect(leg.linker_policy).to_equal("auto")

val legacy_out = "{dir}/legacy_out.sdn"
write_manifest(leg, legacy_out)
val legacy_written = file_read(legacy_out)
expect(legacy_written.contains("app_profile:")).to_equal(false)
expect(legacy_written.contains("build_hints:")).to_equal(false)

step("Verify every valid app profile applies hints and round-trips through package.sdn")
val profiles = [
    "exit", "hello", "hello-args", "hello-file",
    "tui-core", "gui-core", "tui-heavy", "gui-heavy", "server", "lib"
]
for prof in profiles:
    expect(is_valid_app_profile(prof)).to_equal(true)
    var m = SpmManifest.empty()
    m.name = "app-{prof}"
    val applied = apply_profile_hints(m, prof)
    expect(applied.is_ok()).to_equal(true)
    val updated = applied.unwrap()
    val prof_path = "{dir}/{prof}.sdn"
    write_manifest(updated, prof_path)
    val roundtrip = parse_manifest(prof_path)
    expect(roundtrip.is_ok()).to_equal(true)
    val rt = roundtrip.unwrap()
    expect(rt.profile).to_equal(prof)
    expect(rt.uses_args).to_equal(updated.uses_args)
    expect(rt.uses_file_mmap).to_equal(updated.uses_file_mmap)
    expect(rt.startup_extensions).to_equal(updated.startup_extensions)
    expect(rt.ui_tier).to_equal(updated.ui_tier)
    expect(rt.gc_mode).to_equal(updated.gc_mode)
    expect(rt.strip).to_equal(updated.strip)
    expect(rt.linker_policy).to_equal(updated.linker_policy)

expect(is_valid_app_profile("nonexistent")).to_equal(false)
expect(apply_profile_hints(SpmManifest.empty(), "nonexistent").is_err()).to_equal(true)
val _rm = dir_remove_all(dir)
```

</details>

#### scaffolds profile-tailored src/main.spl, test/, and package.sdn via spm init and spm create

- Run spm init --profile exit --dir <dir> -y
   - Expected: rc_init equals `0`
   - Expected: file_exists("{init_dir}/package.sdn") is true
   - Expected: file_exists("{init_dir}/src/main.spl") is true
   - Expected: file_exists("{init_dir}/test/main_spec.spl") is true
   - Expected: exit_manifest.name equals `tiny_exit`
   - Expected: exit_manifest.profile equals `exit`
   - Expected: exit_manifest.uses_args is false
   - Expected: exit_manifest.uses_file_mmap is false
   - Expected: exit_manifest.startup_extensions is false
   - Expected: exit_manifest.strip is true
   - Expected: exit_manifest.linker_policy equals `size`
- Run spm create across hello-args, hello-file, and tui-core profiles
   - Expected: cmd_create_run(cfg, ["cli_echo", "--profile", "hello-args", "--dir", dir]) equals `0`
   - Expected: args_m.profile equals `hello-args`
   - Expected: args_m.uses_args is true
   - Expected: args_m.uses_file_mmap is false
   - Expected: cmd_create_run(cfg, ["file_reader", "--profile=hello-file", "--dir={dir}"]) equals `0`
   - Expected: file_m.profile equals `hello-file`
   - Expected: file_m.uses_file_mmap is true
   - Expected: cmd_create_run(cfg, ["term_ui", "--profile", "tui-core", "--dir", dir]) equals `0`
   - Expected: tui_m.ui_tier equals `core`
   - Expected: tui_m.startup_extensions is false
- Reject missing project name and unknown profile cleanly
   - Expected: cmd_create_run(cfg, []) equals `1`
   - Expected: cmd_create_run(cfg, ["bad_app", "--profile", "bogus", "--dir", dir]) equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 43 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run spm init --profile exit --dir <dir> -y")
val dir = _lane6_temp_dir("spm_scaffold")
val cfg = default_config()
val init_dir = "{dir}/tiny_exit"
val rc_init = cmd_init_run(cfg, ["--profile", "exit", "--dir", init_dir, "-y"])
expect(rc_init).to_equal(0)
expect(file_exists("{init_dir}/package.sdn")).to_equal(true)
expect(file_exists("{init_dir}/src/main.spl")).to_equal(true)
expect(file_exists("{init_dir}/test/main_spec.spl")).to_equal(true)
expect(file_read("{init_dir}/src/main.spl")).to_contain("fn main() -> i64:\n    0")
val exit_manifest = parse_manifest("{init_dir}/package.sdn").unwrap()
expect(exit_manifest.name).to_equal("tiny_exit")
expect(exit_manifest.profile).to_equal("exit")
expect(exit_manifest.uses_args).to_equal(false)
expect(exit_manifest.uses_file_mmap).to_equal(false)
expect(exit_manifest.startup_extensions).to_equal(false)
expect(exit_manifest.strip).to_equal(true)
expect(exit_manifest.linker_policy).to_equal("size")

step("Run spm create across hello-args, hello-file, and tui-core profiles")
expect(cmd_create_run(cfg, ["cli_echo", "--profile", "hello-args", "--dir", dir])).to_equal(0)
expect(file_read("{dir}/cli_echo/src/main.spl")).to_contain("get_args()")
val args_m = parse_manifest("{dir}/cli_echo/package.sdn").unwrap()
expect(args_m.profile).to_equal("hello-args")
expect(args_m.uses_args).to_equal(true)
expect(args_m.uses_file_mmap).to_equal(false)

expect(cmd_create_run(cfg, ["file_reader", "--profile=hello-file", "--dir={dir}"])).to_equal(0)
expect(file_read("{dir}/file_reader/src/main.spl")).to_contain("file_read")
val file_m = parse_manifest("{dir}/file_reader/package.sdn").unwrap()
expect(file_m.profile).to_equal("hello-file")
expect(file_m.uses_file_mmap).to_equal(true)

expect(cmd_create_run(cfg, ["term_ui", "--profile", "tui-core", "--dir", dir])).to_equal(0)
expect(file_read("{dir}/term_ui/src/main.spl")).to_contain("[tui-core]")
val tui_m = parse_manifest("{dir}/term_ui/package.sdn").unwrap()
expect(tui_m.ui_tier).to_equal("core")
expect(tui_m.startup_extensions).to_equal(false)

step("Reject missing project name and unknown profile cleanly")
expect(cmd_create_run(cfg, [])).to_equal(1)
expect(cmd_create_run(cfg, ["bad_app", "--profile", "bogus", "--dir", dir])).to_equal(1)
val _rm = dir_remove_all(dir)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/compiler/perf/simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md`
- **Design:** `doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md`


</details>
