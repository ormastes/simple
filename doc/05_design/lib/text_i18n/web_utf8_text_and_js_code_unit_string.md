# Simple Web: UTF-8 internal text and the JS/DOM code-unit string

Status: design, 2026-12-01. No implementation has landed with this document.
Implements owner decisions D05 and D06 of the Simple Web shared-execution
design ("validated UTF-8 for Simple/SS text, decoded source, and ordinary web
text; preserve JS/DOM code-unit strings in a distinct lossless compatibility
type; convert at specified boundaries; do not transcode binary bodies, WASM
modules, or arbitrary network buffers").

Section 8 of the shared-execution document ("UTF-8 text and encoding
boundaries") had not been received when this was written. What may change when
it arrives is listed in [Open points](#10-open-points-and-owner-decisions).

Related documents in this directory: `utf8_internationalized_text_architecture.md`
(fixed names `TextIndex`, `IndexedText`, `TextDecoder`, `TextEncoder`,
`TextSink`), `text_encoding_engine.md`, `char_code_at_quadratic_scan_fix_design.md`.
This design reuses those names and adds exactly one new type, `JsString`.

## 1. Rules

1. `text` stays what it is: validated UTF-8. Its units do not change
   (owner decision 2026-11-13): `substring`, `slice`, `index_of`, `find` are
   byte offsets bounded by `byte_len()`; `len()`, `s[i]`, `s[a:b]` are code
   points.
2. `JsString` is a JavaScript value type, not a text object. It lives in the
   JS value layer (`src/lib/common/js/types/`). Nothing outside the JS engine
   and the DOM/Web-API binding layer may name it. The `text_i18n` rule "never
   add a competing text object" still holds.
3. A well-formed JS string is stored as the same `text` value the DOM and
   Simple code use. Crossing between them copies nothing; a non-ASCII string
   is scanned once to learn its shape and unit length.
4. Ill-formed data (a lone surrogate) never rides inside `text`.
5. Bytes are bytes. Network bodies, WASM modules, images and `ArrayBuffer`
   contents are `[u8]` and are never passed through `text` or hex text.
6. Encoding conversion happens only at the boundaries in
   [section 5](#5-conversion-boundaries-d06).

## 2. Inventory

Paths are under `src/` in the tree at `5cdbf19f94d` (release/1.0.0). Items
marked (read) were read in source but not executed. Items marked (probed) were
executed with the seed `f43f68c218e` (`/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple`,
56,124,544 bytes, 2026-11-27) and compared with node v22.14.0.

### 2.1 Simple runtime `text`

| Where | What | Cost / hazard |
|---|---|---|
| `runtime/runtime_native.c:5122` `rt_string_new` | copies raw bytes, no validation (read) | invalid UTF-8 can enter `text` |
| `runtime/runtime_native.c:11661` `rt_bytes_to_text` | strict UTF-8, NIL on bad input (read) | the validating constructor |
| `runtime/runtime_native.c:11680` `rt_tls_wire_from_bytes` | puts unvalidated bytes in `text` on purpose (read) | binary in `text` |
| `:5234` `rt_string_len`, `.byte_len()` | bytes, O(1) | |
| `:5714` `rt_len` (`.len()`), `:5715` `rt_string_char_count` | code points, cached after first call | first call O(n) |
| `:5274` `spl_text_cp_to_byte` | code point to byte offset, no cache (read) | O(n), twice per `s[a:b]` |
| `:6817` `rt_slice_text_bytes` (`.slice`, `.substring`) | byte offsets; can cut inside a character (read) | |
| `:6918` `rt_string_find` / `index_of` | byte offsets (read); the comment at `:6739` says code points | stale comment |
| `:5494` `char_code_at` | code-point index | O(1) on ASCII, O(n) otherwise (probed, section 2.6) |
| `:5588` C `rt_string_char_at` vs `compiler_rust/runtime/src/value/collections.rs:6047` | C returns one byte at a byte index; Rust uses `chars().nth()` (read) | the two lanes disagree |
| `lib/common/text.spl:13-20` `trim` | `s.len()` (code points) bounds a byte `substring` (read) | suspected tail loss on non-ASCII; not executed |
| `lib/common/text/text.spl:8,32` `Text`, `Text.cp_at` | bytes held as `[i64]`; whole-string decode per call (read) | 8x size, O(n) per index |
| `lib/common/encoding/width_index.spl:1` | O(log B) code-point index (read) | used only by `text_ops.spl`, `text/text.spl` |
| `lib/common/encoding/utf8.spl:315,336,347` | `text_codepoints`, `text_from_codepoints`, `char_from_codepoint` | surrogates become U+FFFD (probed) |
| `lib/common/encoding/utf16.spl:18-211` | UTF-16 helpers over `[i64]` unit arrays | reused by this design |
| `lib/common/encoding/external_text.spl:75` | labels accepted: `utf-8`, `utf-16le`, `utf-16be` only (read) | |

### 2.2 JS engine strings

`JsValue.String(v: text)` (`lib/js/types/js_types.spl:8`; a second, different definition file is `lib/common/js/types/js_types.spl:10`). 1,304 construction
or match sites in 63 files under `src/lib`. A JS string is a Simple `text`;
every JS string operation uses Simple's code-point units.

Engines: `nogc_sync_mut/js/engine` (21,752 lines; `gc_async_mut/web/browser_session.spl:68-72` imports its `runtime` and the `gc_async_mut` interpreter),
`gc_async_mut` (4,911), `nogc_async_mut` (3,967), `common` (6,591: lexer,
parser, bytecode VM, JIT), `gc_sync_mut` (27 lines of re-export facades). The
three interpreter copies each carry their own `interpreter_string_methods.spl`
with the same code-point logic (for example
`nogc_async_mut/js/engine/interpreter_string_methods.spl:198-205`).

| Where | What |
|---|---|
| `nogc_sync_mut/js/engine/interpreter_eval_member.spl:406-408` | `length` is `str_val.len()`: code points |
| `nogc_sync_mut/js/engine/interpreter_string_methods.spl:221-236` | `charAt`, `charCodeAt` index by code point and return the code point |
| same file `:47-213` | `indexOf`, `slice`, `substring`, `split` mix `len()` with index arithmetic in code points |
| `nogc_sync_mut/js/engine/interpreter_eval.spl:636-643` | `<`, `>`, `<=`, `>=` always call `to_number`; strings are never compared as strings |
| `nogc_sync_mut/js/engine/parser.spl:1896-1911` | the string scanner the sync engine runs (probed): `\uXXXX` becomes `(code).chr()`, which works for BMP scalars and yields an empty string for a surrogate; `\u{...}` is not recognised and stays as literal characters |
| `common/js/engine/lexer.spl:202-215`, `common/js/engine/js_token.spl:16-115` | a second decoder in the common lexer (read): a table of printable ASCII plus U+00E9, U+4E16, U+754C; anything else becomes `""` |
| `common/js/builtins/string.spl:247-301` | `string_fromCharCode`: ASCII table, `"?"` otherwise; nothing calls it |
| `nogc_sync_mut/js/engine/interpreter_types.spl:375-382` | `fromCharCode` is listed as a method name; `String.fromCharCode` is not defined at run time |
| `common/js/engine/lexer.spl:25-31` `text_char_len` | counts characters with a `char_at` loop |
| `js/builtins/json.spl:200-211`, `common/js/builtins/json.spl:131-142` | JSON `\u` escapes: source combines surrogate pairs (read), but the probe `JSON.parse` of an escaped pair returned length 0; not traced |
| `nogc_sync_mut/js/engine/runtime.spl:332,540-569` | `_eval_browser_host_fast_path`: 16 `TextEncoder`/`TextDecoder` answers keyed on the exact script source |

Probe results against node 22 (probed; 51 cases, 35 differ; full output in the
PR description):

| Expression | node 22 | Simple JS engine |
|---|---|---|
| `"😀".length` | 2 | 1 |
| `"a😀b".charCodeAt(1)` | 55357 | 128512 |
| `"a😀b".charCodeAt(2)` | 56832 | 98 |
| `"a😀b".indexOf("b")` | 3 | 2 |
| `"a😀b".slice(3)` | `b` | empty |
| `"😀".split("").length` | 2 | 1 |
| `"😀".codePointAt(0)` | 128512 | undefined |
| `"😀".length` | 2 | 0 |
| `"😀" === "😀"` | true | false |
| `"\ud800".length` | 1 | 0 |
| `"\ud800".charCodeAt(0)` | 55296 | NaN |
| `("\ud83d" + "\ude00") === "😀"` | true | false |
| `String.fromCharCode(0xD800).length` | 1 | TypeError |
| `String.fromCharCode(233).length` | 1 | TypeError |
| `String.fromCodePoint(0x1F600).length` | 2 | TypeError |
| `"\u{1F600}".length` | 2 | 8 |
| `"a" < "b"` | true | false |
| `"b" > "a"` | true | false |
| `"😀" < "￿"` | true | false |
| `JSON.stringify("\ud800")` | `"\ud800"` | `""` |
| `encodeURIComponent("é")` | `%C3%A9` | undefined |

Cases that already agree: ASCII and BMP `length`, `charCodeAt` on BMP,
`"é"` and `"€"` escapes, `"á".length`, `padStart`,
`toUpperCase` length, `lastIndexOf` before an astral character.

### 2.3 DOM

Canonical copy: `lib/gc_async_mut/gpu/browser_engine` (all read).

| Where | What |
|---|---|
| `dom.spl:414-429` `BeDomNode` | `tag_name`, `data`, `id_attr`, `class_attr` are `text`; other attributes are `[text]` pairs then `Dict<text, text>` |
| `dom_accessors.spl:70-76` | get/set pass `text` through unchanged |
| `dom.spl:1116` `be_dom_get_text_content` | recursive concatenation, quadratic |
| `gpu_web/dom/dom_arena_types.spl:88,265` | `DomStringTable` is flat UTF-8 `[u8]`; `dom_string_text` copies byte by byte and re-validates on every read; bad bytes become `?` |
| `common/web/node_types.spl:92`, `attribute_types.spl:14` | a second, smaller DOM model on `text` |

### 2.4 HTML and network input

| Where | What |
|---|---|
| whole tree | no BOM sniffing, no `<meta charset>` prescan, no windows-1252 default; every document is assumed UTF-8 (read: searched `lib`, `app`, `plugins`) |
| `html_tokenizer.spl:142,181,345-350` | code-point count for length; one whole-document conversion to bytes; bytes to text to bytes per entity (read) |
| `common/html/character_references.spl:378-410` | windows-1252 remap for numeric references only (read) |
| `net/h1_client.spl:988` `h1_bytes_to_text` | hand decoder, one character appended at a time, bad bytes become `?` (read) |
| `browser_session.spl:240,280`, `interpreter_async.spl:343-349`, `net/h2_stream.spl:37` | response body is `text` end to end (read) |
| `interpreter_native.spl:8925,8944,8981` | `.text()` returns stored text; `.blob().size` is `body.len()` (code points); `.arrayBuffer()` guesses between hex-decode and `.bytes()` (read) |
| `browser_session_loading.spl:88,111,951` | images stored as lowercase hex `text` (read) |

### 2.5 TextEncoder, WASM, layout, CSS, URL

| Where | What |
|---|---|
| `interpreter_native.spl:4805-4863` | real `TextEncoder`/`TextDecoder`: `encode` is `value.bytes()`; `encodeInto` reports `read` in bytes, not code units, and can split a character; labels other than utf-8 are ignored (read) |
| `browser_session_loading.spl:131-157,312-326` | WASM module bytes carried as hex `text` (read) |
| `plugins/backend_wasm/wasm/wasm_memory.spl:69,140` | `byte_len = content.len() + 1` uses code points for a byte size; `escape_wat_string` slices per character (read; suspected overlap on non-ASCII literals, not executed) |
| `nogc_sync_mut/text_layout/font_renderer.spl:3600...5691` (10 sites) | `text_codepoints(content)` re-decoded in every measure and render entry (read) |
| `layout_engine.spl:2649,6087-6555`, `layout_text.spl:780-1140` | prefix decode per segment; repeated decode of the same nodes (read) |
| `engine2d/helpers_text.spl:121,154,260`, `paint_gradients_text.spl:589,631,1881` | `char_code_at(i)` loops (read) |
| `style_block_parse.spl:339`, `core_selectors.spl:29-35` | CSS parsing is consistently byte-unit; no transcoding (read) |
| `browser_session_url.spl:136,605`, `nogc_sync_mut/http/url.spl:141,194` | percent encoding over UTF-8 bytes; `url_decode` hand-decodes and concatenates; two near-identical copies in the async tiers (read) |

### 2.6 Measured costs (probed)

Seed `f43f68c218e`, interpreted, one run each, shared host. 1,000 reads of the
last character of a string of `n` characters:

| Simple `s.char_code_at(n-1)` x1000 | n=1,024 | n=16,384 | n=131,072 |
|---|---|---|---|
| ASCII | 814 us | 799 us | 805 us |
| BMP (`é`) | 934 us | 1,665 us | 7,074 us |
| astral (`😀`) | 980 us | 2,470 us | 13,245 us |

Non-ASCII indexing is O(n) per call: about 7 us at 131k BMP characters and
13 us at 131k astral characters, against 0.8 us for ASCII.

The same loop written in JS (`s.charCodeAt(k)` x1000) takes 512 to 1,079 ms at
every size and content. The tree-walking interpreter costs about 0.5 ms per
loop iteration, so string indexing is under 3% of it. Fixing indexing will not
show up in JS benchmarks until the eval core is faster; the targets in
section 8 are therefore stated on the string primitives.

Engine note (added with step 1): the figures above are from the seed's
interpreter. `simple run` tries the JIT first and falls back silently; both
probe programs fell back because `run_js` could not be lowered. On the JIT the
same `char_code_at` read costs 6 to 15 ns on ASCII, 3 to 9 us on 131k BMP
characters and 6 to 29 us on 131k astral characters, so the O(n) shape is the
same and the constants are about 100 times smaller on ASCII. The 0.5 ms per JS
loop iteration is the JS engine running on the interpreter, which is how the
seed runs it today.

Containers, 131,072 elements: `[i64]` index inside a struct field is 5 to 6 ns
and flat in `n`; `[i64]` concatenation `a + a` is about 20 ms (about 80 ns per
element). `[u8]` and `[u16]` arrays are accepted by the seed.
`char_from_codepoint(0xD800)` returns U+FFFD (3 bytes): `text` cannot carry a
surrogate.

## 3. Representation of `JsString`

### 3.1 Requirements

- `length`, indexing, `slice`, `substring`, `indexOf` count UTF-16 code units.
- A lone surrogate survives every string operation and compares equal to
  itself. `"\ud83d" + "\ude00"` must equal `"😀"`.
- Ordering (`<`, `sort`, `localeCompare` fallback) is by code unit.
- ASCII and BMP strings, which are nearly all strings, index in O(1).
- A well-formed string converts to and from `text` without a copy.

### 3.2 Options

| Option | Index | Concat | To/from `text` | Lone surrogate | Verdict |
|---|---|---|---|---|---|
| A. UTF-16 unit array for every string | O(1) | array copy, about 80 ns/unit measured | transcode both ways at every DOM and Simple boundary | native | rejected: breaks rule 3, slow concat, 2x to 8x memory |
| B. WTF-8 bytes for every string | lazy index | byte copy, but must rejoin a split pair | cannot be `text` (surrogates are rejected), so a `[u8]` array with a validate-and-copy at each boundary | 3-byte generalized form | rejected: loses zero-copy for the common case and keeps variable-width indexing for the rare one |
| C. `text` when well-formed, unit array only when ill-formed | O(1) ASCII and BMP, lazy index for astral | `text` concat when both well-formed | zero-copy when well-formed | unit array, O(1) | chosen |

### 3.3 Chosen layout

```simple
struct JsString:
    wf: text            # the content when well-formed; "" otherwise
    units: [u16]        # the content when ill-formed; [] otherwise
    unit_len: i64       # length in UTF-16 code units
    shape: JsStringShape
    marks: [i64]        # index checkpoints, see Indexing; [] when none

enum JsStringShape:
    Ascii               # unit index == byte offset == code-point index
    Bmp                 # unit index == code-point index
    Astral              # well-formed, has a character above U+FFFF
    IllFormed           # has a lone surrogate; content is in `units`
```

Invariants:

- Canonical form: `shape == IllFormed` exactly when the content has a lone
  surrogate. Every constructor and every operation re-canonicalizes, so a
  result that became well-formed (for example the concatenation of a high and
  a low surrogate) goes back to `wf`. Equality is then `shape` and content
  equality, never a cross-representation compare.
- `wf` is validated UTF-8. `units` never holds a string that is well-formed.
- `unit_len` is exact. For `wf` it is bytes minus continuation bytes plus the
  number of 4-byte lead bytes, computed in the one scan that also determines
  `shape`. The runtime's cached ASCII flag (`rt_text_is_ascii`) makes the
  ASCII case free of a scan.

Indexing:
- `Ascii`: `byte_at(i)`.
- `Bmp`: the runtime's code-point index below 65,536 units; checkpoints from
  there up, where the runtime's O(n) lookup (section 2.6) costs more than a
  checkpoint lookup.
- `Astral`: checkpoints, one every 16 code units, built when the string is
  constructed and extended on concatenation. Each records the byte offset of
  the character holding that unit and whether the unit is its low surrogate.
  A lookup reads one checkpoint and walks at most 15 characters. The
  checkpoints are an `[i64]` array (`marks`). Appending to a 262,144-unit
  string costs the same with and without them within noise (3.9 ms against
  3.3 ms, 200 appends, four runs); the text copy dominates.
- `IllFormed`: `units[i]`.

Other operations:

- Slicing by code units. A cut inside a surrogate pair yields a lone
  surrogate, so the result is `IllFormed` and is built in `units`.
- Comparison is by code unit. For two well-formed strings, compare UTF-8 bytes
  and correct the one case where byte order and code-unit order disagree: at
  the first differing position, a character above U+FFFF (lead byte `F0`-`F4`)
  sorts before a character in U+E000-U+FFFF (lead byte `EE`-`EF`).
- `to_text_lossy()` replaces each lone surrogate with U+FFFD (what
  `TextEncoder` and the DOM "USVString" conversion require). `to_text()`
  returns the `wf` value or an error.

The 1,304 `JsValue.String(v: text)` sites do not change in one step. The
variant keeps its `text` payload for well-formed strings; a second variant
carries ill-formed strings (migration step 3). Well-formed code paths keep
working unchanged.

## 4. Subsystem text types

| Subsystem | Type | Notes |
|---|---|---|
| Simple and SS source, values | `text` | unchanged |
| HTML, CSS, JS source after decoding | `text` | decoded once at the resource boundary |
| DOM node data, attribute values, ids, class names | `text` | DOMString values that are ill-formed are stored through `to_text_lossy()` only where the DOM standard says USVString; `CharacterData.data` and attribute values that must round-trip a lone surrogate keep a `JsString` side value (open point 3) |
| JS string values | `JsString` semantics | section 3 |
| Layout and shaping input | `text` plus `ShapedTextRun.byte_clusters` | decode to code points once per run, cache with the run |
| Network bodies, WASM modules, images, `ArrayBuffer` | `[u8]` | never `text`, never hex text |

## 5. Conversion boundaries (D06)

| Boundary | Direction | Rule |
|---|---|---|
| HTML document bytes | bytes to `text` | encoding from BOM, then transport `charset`, then `<meta>` prescan of the first 1,024 bytes, then the windows-1252 default; decode once through `TextDecoder`; malformed input becomes U+FFFD |
| CSS and classic script bytes | bytes to `text` | BOM, transport `charset`, `@charset` (CSS) or the document's encoding; module scripts and JSON are always UTF-8 |
| `fetch` `.text()` / `.json()` | bytes to `JsString` | UTF-8 decode with replacement, BOM stripped; `.arrayBuffer()`, `.blob()`, `.bytes()` return the stored `[u8]` untouched |
| `TextEncoder.encode` / `encodeInto` | `JsString` to bytes | `to_text_lossy()` then the UTF-8 bytes; `read` counts code units, `written` counts bytes, and a character is never split |
| `TextDecoder.decode` | bytes to `JsString` | per label; `fatal` and `ignoreBOM` honoured |
| JS to DOM (`textContent`, `setAttribute`, ...) | `JsString` to `text` | zero-copy when well-formed |
| DOM to JS | `text` to `JsString` | zero-copy; ASCII needs no scan (cached runtime flag); non-ASCII takes the one shape scan of section 3.3 |
| JS to WASM (`WebAssembly.instantiate`, memory views) | bytes | no text conversion; module bytes are `[u8]` from the network to the validator |
| WASM string helpers, component-model strings | per the API | the caller names UTF-8 or UTF-16; no default transcoding of memory |
| URL and form encoding | `text` to percent-encoded bytes | UTF-8 unless the form's `accept-charset` or document encoding says otherwise |
| JS source `\u` escapes, `String.fromCharCode` | code units to `JsString` | canonicalize: pairs join, lone surrogates stay |

Legacy decoders (windows-1252 first, then the rest of the Encoding Standard
set) are selectable providers behind `TextDecoder` (D13); a build without web
imports does not initialize them.

## 6. Migration steps

Each step is one PR with a failing spec first.

1. **`JsString` module.** `src/lib/common/js/types/js_string.spl`: construct
   from `text` and from units, `length`, `unit_at`, `slice`, `concat`,
   `equals`, `compare`, `index_of`, `to_text`, `to_text_lossy`. No engine file
   changes. Spec: `test/01_unit/lib/js/js_string_code_unit_spec.spl`.
2. **Well-formed semantics in the engine.** Route `length`, `charAt`,
   `charCodeAt`, `codePointAt`, `indexOf`, `lastIndexOf`, `slice`,
   `substring`, `split("")`, `at`, and string iteration through `JsString`
   functions over the existing `text` payload. Applies to `nogc_sync_mut`
   first; the two async copies take the same helpers.
   - Done (step 2a + 2b, landed together in PR #13423): `length`, `s[i]`,
     `charAt`, `charCodeAt`, `at`, `slice`, `substring`, `indexOf`, and
     `lastIndexOf` in `nogc_sync_mut`, through `js_text_unit_len` /
     `js_text_unit_at` / `js_text_unit_char` / `js_text_unit_slice` /
     `js_text_index_of` / `js_text_last_index_of` on `JsInterpreter` (O(1)
     ASCII fast path `t.byte_len() == t.len()` first; 8-slot content-keyed ring
     for non-ASCII). Relational operators were fixed separately (PR #13393).
   - Explicitly deferred to step 3 (ill-formed `JsValue` carrier): reading
     half of a surrogate pair as a string (`"😀"[0]`, `charAt`, `at`, `slice`
     cutting a pair) returns `U+FFFD` (`"\u{FFFD}"`), because `JsValue.String`
     holds validated UTF-8 `text` and cannot carry a lone surrogate. In
     particular, `charAt(surrogate_half) += ...` round-tripping
     (`var s="a😀b",o="";for(var i=0;i<s.length;i++)o+=s.charAt(i);o===s`,
     Probe 1) yields `false` (`"a\uFFFD\uFFFDb" !== "a😀b"`) and is
     explicitly deferred to step 3 (`JsValue` ill-formed `[u16]` carrier).
     `charCodeAt` is exact.
   - Remaining in step 2: `split("")`, `codePointAt`, padding and iteration
     still count code points.
3. **Ill-formed carrier.** Add the second `JsValue` variant; implement
   `String.fromCharCode`, `String.fromCodePoint`, lexer `\uXXXX` and
   `\u{...}` through unit construction; `isWellFormed`, `toWellFormed`;
   JSON escape of lone surrogates. Remove the lexer and `string.spl` tables.
4. **Encoding API.** `TextEncoder`/`TextDecoder` on `JsString` and `[u8]`;
   delete the 16 source-keyed answers in `runtime.spl:540-569`; add specs with
   run-time inputs and source variants.
5. **Byte bodies.** `fetch` response body, image data and WASM module bytes
   become `[u8]`; `.blob().size` in bytes; remove hex-text transport.
6. **HTML input decoding.** BOM, transport charset, `<meta>` prescan,
   windows-1252 default; replace `h1_bytes_to_text`.
7. **DOM string table.** `dom_string_text` returns a validated `text` view
   without the per-read copy and re-validation.
8. **Layout.** Decode once per text run; remove the repeated
   `text_codepoints` calls and the `char_code_at` loops.
9. **Runtime follow-ups found by the inventory** (outside the web lane, filed
   separately): C/Rust `rt_string_char_at` disagreement, `text.spl` `trim`
   unit mix, `wasm_memory.spl:69` code-point byte size, the stale comment at
   `runtime_native.c:6739`.

Coordination: steps 2 and 3 touch files owned by the JS perf lane (eval core)
and the JS libs lane (builtins); step 7 belongs with the web-engine hot-path
lane; steps 5 and 6 with the Simple-on-web lane's DOM capability module. Step 1
touches none of their files.

## 7. Specs

| Spec | Asserts |
|---|---|
| lone surrogate round trip | `fromCharCode(0xD800)` has length 1, `charCodeAt(0)` is 55296, survives concat, slice and JSON; `to_text_lossy` gives U+FFFD |
| pair rejoin | `fromCharCode(0xD83D) + fromCharCode(0xDE00) === "😀"`, result shape is `Astral`, not `IllFormed` |
| astral characters | `"😀".length == 2`; `"a😀b"` units are 97, 55357, 56832, 98; `indexOf("b") == 3`; `slice(3) == "b"`; `slice(1, 2)` is a lone high surrogate |
| ASCII fast path | shape is `Ascii`; `unit_at` equals `byte_at`; no index is built |
| ordering | `"a" < "b"`; `"😀" < "￿"`; equal strings compare 0 |
| Simple `text` unchanged | for `"a😀é"`: `len() == 3`, `byte_len() == 7`, `substring` and `index_of` stay byte-unit; converting to `JsString` and back returns the identical value |
| encoder boundary | `encodeInto` never splits a character; `read` is in code units |
| byte bodies | a body with bytes `00 61 73 6D FF` reaches `arrayBuffer()` unchanged and never becomes `text` |
| decoder boundary | UTF-8 BOM, UTF-16 BOM, `<meta charset=windows-1252>`, no declaration (windows-1252), malformed UTF-8 to U+FFFD |

Engine-level cases are the probe list of section 2.2, with node 22 output as
the oracle.

## 8. Performance targets

Measured with the binary identity recorded, alternating run order.

| Operation | Today (section 2.6) | Target |
|---|---|---|
| `unit_at` on ASCII, any length | 0.8 us | no slower |
| `unit_at` on BMP, 131k units, random | 7.1 us | within 2x of ASCII |
| `unit_at` on astral, 131k units, random | 13.2 us | within 4x of ASCII after the first lookup |
| `length` | code points, O(n) first call | code units, O(1) after the construction scan |
| DOM to JS and JS to DOM, well-formed | `text` passed through, wrong units | zero copies; zero scans for ASCII, one scan for non-ASCII (none if open point 2 puts the shape in the string header) |
| concat of two well-formed strings | `text` concat | unchanged |
| `dom_string_text` | copy plus validation per read | no per-read validation |
| layout text run | decode per measure/render entry (10 sites) | one decode per run |

No JS benchmark target is set for step 2: interpreter overhead hides it.

## 9. Evidence for the choice

- `text` rejects surrogates (`char_from_codepoint(0xD800)` gives U+FFFD;
  `rt_bytes_to_text` is strict), so any representation that keeps lone
  surrogates needs a non-`text` container. That removes the zero-copy
  advantage WTF-8 would have had.
- Array concatenation costs about 80 ns per element against a byte copy for
  `text`, so unit arrays are acceptable only for the rare ill-formed string.
- Array indexing in a struct field is 5 to 6 ns and flat, so the ill-formed
  path is O(1).
- ASCII `char_code_at` is already flat at 0.8 us; BMP and astral are linear in
  length, which the shape flag and checkpoints remove.
- 1,304 `JsValue.String` sites make a payload type change a separate,
  mechanical step; keeping `text` for well-formed strings lets steps 1 and 2
  land without it.

## 10. Open points and owner decisions

1. **Unit array element type.** Decided 2026-12-01: `[u16]`. On the seed,
   `[u16]` and `[i64]` index and concatenate at the same speed within noise
   (index 295 to 1,385 ns against 286 to 1,286 ns through a struct argument).
2. **Where the index lives.** For step 2 (review of PR #13385): a side table
   on `JsInterpreter`, keyed by content, as a ring of 4 to 8 slots, each a
   `text` and its `JsString`. A hit is equal byte length and equal text.
   ASCII strings bypass it (`byte_len() == len()` answers length and index
   directly), which also keeps them off the struct-argument call cost
   (`doc/08_tracking/bug/jit_struct_argument_call_cost_2026-12-01.md`).
   `JsValue.String` keeps its `text` payload. Runtime support in the string
   header stays open with `IndexedText`.
3. **DOM storage of ill-formed DOMStrings.** The DOM standard lets
   `CharacterData.data` and attribute values hold lone surrogates. This design
   stores `text` and keeps a `JsString` side value only for nodes that received
   an ill-formed string. The alternative is to replace lone surrogates on DOM
   entry, which is simpler and observable from script. Owner decision.
4. **Legacy encoding set.** windows-1252 plus UTF-16 first; the rest of the
   Encoding Standard as providers on demand. Owner to confirm the first set.
5. **Section 8 of the shared-execution document.** If it fixes different type
   names, a different boundary list, or a WTF-8 requirement, sections 3 and 5
   change; sections 2 and 6 to 8 do not depend on the choice.
