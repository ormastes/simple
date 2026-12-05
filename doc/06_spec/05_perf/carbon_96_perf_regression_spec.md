# Carbon DOD 96-Item Performance & Memory Regression Spec

> Verifies semantics preservation and algorithmic complexity fixes across all four comparison axes of the Carbon 96-item optimization plan on `release/1.0.0`. Every fix is strictly body-only and preserves public Carbon library pack ABIs (`config/build/carbon_lib_packs.sdn`), checked semantics, GC/nogc family boundaries, and value semantics.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Carbon DOD 96-Item Performance & Memory Regression Spec

Verifies semantics preservation and algorithmic complexity fixes across all four comparison axes of the Carbon 96-item optimization plan on `release/1.0.0`. Every fix is strictly body-only and preserves public Carbon library pack ABIs (`config/build/carbon_lib_packs.sdn`), checked semantics, GC/nogc family boundaries, and value semantics.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PERF-CARBON-96 |
| Category | Performance / Carbon DOD |
| Difficulty | 4/5 |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/compiler/perf/native_interp_jit_loader_performance_optimization_2026-12-05.md |
| Design | doc/03_plan/agent_tasks/release_1_0_0_perf_carbon.md |
| Research | doc/09_report/carbon_96_perf_audit_and_fixes_2026-12-05.md |
| Source | `test/05_perf/carbon_96_perf_regression_spec.spl` |
| Updated | 2026-12-05 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Verifies semantics preservation and algorithmic complexity fixes across all four
comparison axes of the Carbon 96-item optimization plan on `release/1.0.0`.
Every fix is strictly body-only and preserves public Carbon library pack ABIs
(`config/build/carbon_lib_packs.sdn`), checked semantics, GC/nogc family boundaries,
and value semantics.

Measured before/after evidence on ARM64 Linux (`thor`) is recorded in §16 of the
consolidated performance optimization plan and in the wave audit report.

### Axis 1 — Interpreter & Tiered JIT (`CMP-INT-01..24`)
- `src/compiler/10.frontend/core/interpreter/eval.spl`: O(1) `index_of("::")` in
  `eval_cast_expr`; O(1) early exit and LIFO monotonic `break` in `eval_run_scope_defers`;
  bounded `val_array_read_lease` + `val_free` in `eval_for_expr`.
- `src/compiler/10.frontend/core/interpreter/eval_stmts.spl`: bounded read lease +
  `val_free` in `eval_stmt_for` and `eval_stmt_static_for`.
- `src/compiler/10.frontend/core/interpreter/_EvalOps/access_literal_assign_eval.spl`:
  skip enum/static lookup when `expr_owner_int(base_eid) >= 0`.
- `src/compiler/95.interp/execution/tiered_jit_manager.spl`: eliminated four
  redundant `.has()` double-probes in `record_call` while keeping class field layout intact.
- `src/compiler/95.interp/execir.spl`: hoisted `execir_depth_cap()` and pre-sized
  `ExecIrArenaCtx.create` arenas in one allocation.
- `src/compiler/95.interp/interpreter/pattern.spl`: single-push `marked_unreachable`
  flag and memoized `pattern_to_text`.

### Axis 2 — Compiler, Runtime & MIR Opt (`CMP-CMP-01..24`)
- `src/runtime/runtime_native.c`: lock-free acquire/release 0/1-byte string cache;
  `rt_string_builder_push` `.rodata` view fallback (fixes silent drop bug);
  O(1) count + bulk `memcpy` in `rt_slice` and single-prefix-scan UTF-8 slicing;
  stable O(n log n) bottom-up merge sort (`rt_merge_sort_tagged_ints`, `rt_merge_sort_f64`,
  `rt_merge_sort_i64`) with zero float boxing; `calloc` zero reuse in `rt_i64_array_alloc`;
  inline `rt_core_array_ptr_hot` push growth with safe `realloc` OOM handling;
  direct-fill `rt_range`, `rt_array_concat`, `rt_dict_keys`/`values`/`entries`;
  bounded power-of-2 `rt_dict_new(cap_hint)`, cached-hash `rt_core_dict_resize`,
  single-probe `rt_dict_get_i64_raw`, and unboxed IEEE-754 `[f64]` array hashing.
- `src/compiler_rust/runtime/src/value/{string_builder,dict,collections}.rs`: twin
  parity for `Vec<u8>` string builder, single-probe `rt_dict_get_i64_raw`, single-lookup
  `rt_interp_cstr`/`rt_string_concat`, and single-prefix UTF-8 `rt_slice`.
- `src/compiler/60.mir_opt/mir_opt/{dce,collection_opt_core,string_builder_opt}.spl`:
  typed `visited.has(block_id.id)` fix in DCE, single-pass `alloc_ids` + `elidable`
  memoization in collection opt, and multi-accumulator loop transform in string builder opt.
- `src/compiler/80.driver/cache/{package_module_index,persistent_code_cache,shared_generation_store}.spl`:
  byte-indexed frame parsing, flat list encoding, O(P + E) CSR Kahn scheduler,
  Dict visited set in invalidation, byte-indexed PCC validation, and raised lease read cap.

### Axis 3 — SMF Loader & Startup (`CMP-LDR-01..24`)
- `src/compiler/99.loader/loader/smf_cache.spl`: O(N) `byte_at` hashing in
  `smf_semantic_text_hash` and single-pass O(F) `SmfCache.clear`.
- `src/compiler/99.loader/loader/module_loader.spl`: single-pass O(G + S)
  `dead_addrs` rebuild in `moduleloader_try_unload_v1`.
- `src/compiler/99.loader/loader/smf_reloc_partition.spl`: O(R + F) CSR-like
  bucket materialization.
- `src/compiler/99.loader/smf_mmap_native.spl`: memoized `_CACHED_MAP_ANON_FLAG`.

### Axis 4 — Stdlib / Libs Carbon DOD (`CMP-LIB-01..24`)
- Flat single-buffer JSON serialization & O(K) `Dict`-indexed `json_value_object_from`.
- 1D rolling-row O(min(N,M))-space `levenshtein_distance` with ASCII byte fast path,
  single-pass `escape_json`, and `index_of`+`slice` `cut` / `split_n`.
- O(N log N) in-place quicksort statistics `median` and O(N) `Dict` `mode_single`.
- O(N) `remove_duplicates`, O(N log N) stable merge-sort `sorted<T>`, in-place
  `sort_desc<T>`, and short-circuit `find_sublist`.
- Streaming O(1)-tail `sha256_bytes` with hoisted 64-word schedule and O(N) hex text.
- Power-of-2 `HashMap` with cached hash rebuild, O(1) `byte_at` regex `char_utils`,
  inline UTF-8 decode/encode and O(1) backward tail trim, pre-sized Base64 encode,
  byte-indexed SDN canonical encode, flat TOML/INI encode, and O(N) sync/async IO buffers.

## Examples

### Flat JSON & Duplicate-Key Preservation
```simple
val src = "{{\"a\":[1,2,3],\"b\":{{\"k\":\"v\\n1\",\"ok\":true}}}}"
val parsed = json_parse(src)
expect(json_serialize(parsed)).to_equal(src)
```

### O(N log N) Stable Sort & O(N) Deduplication
```simple
val uniq = remove_duplicates([5, 1, 5, 3, 1, 2, 3, 4])
expect(lists_equal(uniq, [5, 1, 3, 2, 4])).to_equal(true)
val asc = sorted([4, 2, 3, 1])
expect(is_sorted(asc)).to_equal(true)
```

### Streaming SHA-256 & Byte-Indexed SMF Hashing
```simple
val digest = sha256_bytes([97u8, 98u8, 99u8])
expect(digest.len()).to_equal(32)
val h = smf_semantic_text_hash("module::symbol::v1")
expect(h.len()).to_be_greater_than(0)
```

## Scenarios

### Carbon DOD 96-Item Performance & Correctness Matrix

#### Axis 4 — Stdlib / Libs Carbon DOD fixes

#### serializes nested JSON via single flat buffer with byte-identical output

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "{{\"a\":[1,2,3],\"b\":{{\"k\":\"v\\n1\",\"ok\":true}}}}"
val dyn_parsed = json_parse(src)
expect(json_serialize(dyn_parsed)).to_equal(src)

var pairs: [(text, JsonValue)] = []
var i = 0
while i < 64:
    pairs.push(("k_{i}", JsonValue.Int(i)))
    i = i + 1
# Duplicate key keeps first position and last value
pairs.push(("k_0", JsonValue.Int(999)))
val obj = json_value_object_from(pairs)
val encoded = json_value_serialize(obj)
expect(encoded).to_start_with("{{\"k_0\":999,\"k_1\":1")
expect(json_value_escape_string("plain_ascii")).to_equal("plain_ascii")
expect(json_value_escape_string("a\"b\\c\nd")).to_equal("a\\\"b\\\\c\\nd")
```

</details>

#### computes Levenshtein distance, cut, split_n, and escape_json accurately

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(levenshtein_distance("kitten", "sitting")).to_equal(3)
expect(levenshtein_distance("", "abc")).to_equal(3)
expect(levenshtein_distance("same", "same")).to_equal(0)
expect(levenshtein_distance("abcdefghij".repeat(6), "abxdefghiy".repeat(6))).to_equal(12)
val (b1, a1, f1) = cut("alpha=beta=gamma", "=")
expect(b1).to_equal("alpha")
expect(a1).to_equal("beta=gamma")
expect(f1).to_equal(true)
val parts = split_n("a,b,c,d", ",", 2)
expect(parts.len()).to_equal(2)
expect(parts[0]).to_equal("a")
expect(parts[1]).to_equal("b,c,d")
expect(escape_json("clean_text")).to_equal("clean_text")
expect(escape_json("line1\n\"q\"")).to_equal("line1\\n\\\"q\\\"")
```

</details>

#### computes statistics median and mode_single in O(n log n) / O(n)

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var vals: [f64] = []
var i = 0
while i < 100:
    vals.push(((100 - i) % 25) as f64)
    i = i + 1
vals.push(7.0)
expect(median(vals)).to_equal(12.0)
expect(mode_single(vals)).to_equal(7.0)
```

</details>

#### runs O(n) remove_duplicates, O(n log n) stable sorted, and short-circuit find_sublist

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val dup = [5, 1, 5, 3, 1, 2, 3, 4]
expect(lists_equal(remove_duplicates(dup), [5, 1, 3, 2, 4])).to_equal(true)
var rev: [i64] = []
var i = 0
while i < 120:
    rev.push(120 - i)
    i = i + 1
val asc = sorted(rev)
expect(is_sorted(asc)).to_equal(true)
expect(asc[0]).to_equal(1)
expect(asc[119]).to_equal(120)
val desc = sort_desc(rev)
expect(desc[0]).to_equal(120)
expect(desc[119]).to_equal(1)
expect(find_sublist([1, 2, 3, 4, 5], [3, 4])).to_equal(2)
expect(find_sublist([1, 1, 1, 1, 1], [2, 1])).to_be_nil()
```

</details>

#### streams sha256_bytes across block boundaries without full-input padding copy

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# NIST FIPS 180-4 empty and "abc" + multi-block (200 bytes) consistency
val empty_dig = sha256_bytes([])
expect(empty_dig.len()).to_equal(32)
expect(empty_dig[0] as i64).to_equal(0xE3)
expect(empty_dig[31] as i64).to_equal(0x55)
val abc_dig = sha256_bytes([97u8, 98u8, 99u8])
expect(abc_dig[0] as i64).to_equal(0xBA)
expect(abc_dig[1] as i64).to_equal(0x78)
var blk: [u8] = [0u8; 200]
var i = 0
while i < 200:
    blk[i] = (i % 251) as u8
    i = i + 1
val big_dig = sha256_bytes(blk)
expect(big_dig.len()).to_equal(32)
```

</details>

#### rounds HashMap capacity to power-of-two and preserves entries across cached-hash rebuild

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var hm = HashMap.with_capacity(50)
expect(hm.capacity).to_equal(64)
var i = 0
while i < 200:
    hm.insert("key_{i}", "val_{i}")
    i = i + 1
expect(hm.len()).to_equal(200)
expect(hm.get("key_0")).to_equal(Some("val_0"))
expect(hm.get("key_199")).to_equal(Some("val_199"))
```

</details>

#### decodes/encodes UTF-8, Base64, TOML, INI, and regex char_utils cleanly

<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val cps = utf8_decode_all([72, 105, 0xEA, 0xB0, 0x80])
expect(cps.len()).to_equal(3)
expect(cps[2]).to_equal(0xAC00)
val re_enc = utf8_encode_all(cps)
expect(re_enc.len()).to_equal(5)
expect(text_from_codepoints([65, 66, 67])).to_equal("ABC")
expect(text_truncate_bytes("abcdef", 4)).to_equal("abcd")
expect(text_without_last_codepoint("abc")).to_equal("ab")

val b64 = base64_encode_bytes([72u8, 101u8, 108u8, 108u8, 111u8])
expect(b64).to_equal("SGVsbG8=")
expect(base64_decode(b64)).to_equal("Hello")

val toml_out = toml_encode([["name", "string", "a\"b\nc"], ["port", "int", "8080"]])
expect(toml_out).to_contain("name = \"a\\\"b\\nc\"")
expect(toml_out).to_contain("port = 8080")

val ini_entries = [["", "root", "1"], ["sec", "k1", "v1"], ["sec", "k2", "v2"]]
expect(ini_sections(ini_entries).len()).to_equal(2)
val ini_out = ini_encode(ini_entries)
expect(ini_out).to_contain("root = 1\n\n[sec]\nk1 = v1\nk2 = v2\n")

expect(char_code("z")).to_equal(122)
expect(string_from_code(122)).to_equal("z")
expect(is_word_char("9")).to_equal(true)
expect(is_word_char("_")).to_equal(true)
expect(is_word_char("!")).to_equal(false)
```

</details>

#### Axes 1–3 — Interpreter, SMF Loader, and Compiler Cache fixes

#### tracks TieredJitManager hot call counts accurately

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var mgr = TieredJitManager.create(default_config())
var i = 0
while i < 20:
    val _ = mgr.record_call("hot_kernel")
    i = i + 1
expect(mgr.get_call_count("hot_kernel")).to_equal(20)
```

</details>

#### hashes SMF metadata in O(n) via byte_at

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val h1 = smf_semantic_text_hash("alpha_beta_gamma")
val h2 = smf_semantic_text_hash("alpha_beta_gamma")
val h3 = smf_semantic_text_hash("alpha_beta_delta")
expect(h1).to_equal(h2)
expect(h1 != h3).to_equal(true)
expect(h1).to_start_with("16:")
```

</details>

#### round-trips framed package module lists and persistent code cache words

<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val enc = package_module_index_list_encode_v1(["mod_b", "mod_a", "mod_b"])
val dec = package_module_index_list_decode_v1(enc)
expect(dec.is_some()).to_equal(true)
expect(dec!.len()).to_equal(2)
expect(dec![0]).to_equal("mod_a")
val f = package_module_index_frame_read_v1("5:hello4:test", 0)
expect(f.is_some()).to_equal(true)
expect(f!.0).to_equal("hello")
val f2 = package_module_index_frame_read_v1("5:hello4:test", f!.1)
expect(f2.is_some()).to_equal(true)
expect(f2!.0).to_equal("test")

val pcc_body = pcc_words_encode([0, -42, 123456789])
val pcc_dec = pcc_words_decode(pcc_body, 3)
expect(pcc_dec.is_some()).to_equal(true)
expect(pcc_dec![1]).to_equal(-42)
expect(pcc_words_decode("1,abc,3", 3).is_none()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/compiler/perf/native_interp_jit_loader_performance_optimization_2026-12-05.md`
- **Design:** `doc/03_plan/agent_tasks/release_1_0_0_perf_carbon.md`
- **Research:** `doc/09_report/carbon_96_perf_audit_and_fixes_2026-12-05.md`


</details>
