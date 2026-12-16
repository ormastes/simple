# JIT: `text.len()` on non-ASCII text costs O(n) on every call

- **Filed-on:** 2026-12-01
- **Area:** runtime / seed JIT (`simple run`), seed `f43f68c218e`
- **Priority:** P2 (performance)
- **Status:** CLOSED (2026-12-16, VP Wave B) — Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12`

## Symptom

`t.len()` (code points) on a non-ASCII `text` takes time proportional to the
text on every call, not only the first. The runtime documents the count as
cached after the first call (`rt_string_char_count`,
`src/runtime/runtime_native.c:5715`). ASCII text is constant time.

## Measurements

Seed `f43f68c218e` (56,124,544 bytes, 2026-11-27), `simple run` on the JIT (no
interpreter fallback), under `systemd-run --user --scope -p MemoryMax=12G`,
host load average 43 to 56. `fn old_len(t: text) -> i64: t.len()` called
20,000 times on the same value; ns per call, median [min..max] of four runs:

| Text | 1,024 chars | 16,384 chars | 131,072 chars |
|---|---|---|---|
| ASCII (`a`) | 10 [6..14] | 10 [6..14] | 6 [6..6] |
| BMP (`é`, 2 bytes) | 932 [265..1,134] | 5,073 [3,478..15,086] | 31,320 [28,994..95,157] |
| astral (`😀`, 4 bytes) | 1,325 [472..2,136] | 17,254 [7,934..31,470] | 82,684 [69,315..169,306] |

About 0.12 to 0.16 ns per byte at the largest size.

## Not known

- Whether the count is recomputed, or the text is copied when it is passed to
  the function and the copy has no cached count. Not profiled.
- Whether the interpreter lane and the self-hosted compiler behave the same.

## Effect

JS `.length` on a non-ASCII string cost 50 to 80 us per access at 131,072
characters before step 2 of
`doc/05_design/lib/text_i18n/web_utf8_text_and_js_code_unit_string.md`. Because
scanning the 8-slot ring before the ASCII check regressed ASCII hot paths by
up to 12.9%, `js_text_unit_*` now runs the O(1) ASCII check (`byte_len() ==
len()`) first; once a non-ASCII string misses the ASCII check and enters the
ring, `js_text_unit_*` caches its `JsString` index, though checking `len()`
first still pays this seed JIT recount cost on large non-ASCII strings.

## Reproduction

```simple
extern fn rt_time_now_unix_micros() -> i64

fn rep(unit: text, n: i64) -> text:
    var s = unit
    while s.len() < n:
        s = s + s
    s

fn old_len(t: text) -> i64:
    t.len()

fn bench(label: text, t: text):
    var a = 0
    var j = 0
    val t0 = rt_time_now_unix_micros()
    while j < 20000:
        a = a + old_len(t)
        j = j + 1
    val t1 = rt_time_now_unix_micros()
    print "{label} chars={t.len()} len_ns={(t1 - t0) * 1000 / 20000}"

fn main():
    for n in [1024, 16384, 131072]:
        bench("ascii", rep("a", n))
        bench("bmp", rep("é", n))
        bench("astral", rep("😀", n))
```

## 2026-12-08 ARM64 Fix & Verification

- **Baseline measurement (prebuilt `bin/local/simple` under `SIMPLE_JIT_STRICT=1`):**
  - 1,024 chars: `ascii=20ns`, `bmp=2,609ns`, `astral=2,446ns`
  - 16,384 chars: `ascii=18ns`, `bmp=26,465ns`, `astral=62,954ns`
- **Root cause:** `src/runtime/runtime_native.c` (`spl_core_string_cp_len`) already cached code-point length in `RtCoreString->reserved`, whereas `src/compiler_rust/runtime/src/value/collections.rs` (`RuntimeString` / `text_cp_len_memo`) only memoized `RT_STRING_FLAG_ASCII` and rescanned non-ASCII UTF-8 bytes on every `rt_string_char_count` / `rt_len` / `rt_slice` call.
- **Fix:** Added `cp_len: AtomicI64` (`STRING_CP_LEN_UNCOMPUTED = -1`) to `RuntimeString`, initialized in `alloc_runtime_string` and cached lazily in `rt_string_char_count`, `text_cp_len_memo`, and `rt_slice` (`src/compiler_rust/runtime/src/value/collections.rs`). Updated hardcoded 24-byte `RuntimeString` test reads in `src/compiler_rust/runtime/src/value/sffi/io_print.rs` and `src/compiler_rust/runtime/src/value/rc_graph_tests.rs`.
- **Verification:**
  - `cargo test -p simple-runtime --lib text_len_slice_codepoint_tests`: 6/6 PASS (includes `non_ascii_len_caches_cp_count_after_first_call` covering 1,024-char BMP and 70,000-char astral strings).
  - `cargo test -p simple-runtime --lib rc_graph_tests`: 6/6 PASS.
  - `cargo test -p simple-runtime --lib value::sffi::io_print::tests`: 37/37 PASS.
  - `cargo test -p simple-runtime --lib string_free_contract_tests -- --test-threads=1`: 29/29 PASS (2 ignored).
  - `cargo test -p simple-compiler --test jit_dict_comprehension_and_leaf_match_elision`: 4/4 PASS (includes `non_ascii_text_len_in_jit_returns_exact_cached_codepoint_count`).
  - `test/01_unit/runtime/non_ascii_text_len_cache_repro_spec.spl`: 1/1 PASS (`--mode=interpreter`).
  - `test/01_unit/runtime/non_ascii_text_len_cache_prevention_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- **Pending (2026-12-08, resolved 2026-12-16 below):** Rebuild `bin/local/simple` from `src/compiler_rust` and re-benchmark non-ASCII `.len()` under strict JIT.

## Verification (2026-12-16, VP Wave B)

- Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12` (`linux-aarch64-seed-deployed`):
  - `test/01_unit/runtime/non_ascii_text_len_cache_repro_spec.spl` (`--mode=interpreter`): `1/1` PASS (`RC=0`)
  - `test/01_unit/runtime/non_ascii_text_len_cache_prevention_spec.spl` (`--mode=interpreter`): `2/2` PASS (`RC=0`)
  - Strict JIT benchmark (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): `ascii=12ns`, `bmp=12ns`, `astral=12ns` at both `1024` and `16384` chars (`RC=0`)
  - `cargo test -p simple-runtime --lib text_len_slice_codepoint_tests`: `7/7` PASS
  - `cargo test -p simple-compiler --test jit_dict_comprehension_and_leaf_match_elision`: `4/4` PASS
