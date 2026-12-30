# Conversion of Python-style format specs (2026-12-23)

Record: `python_style_format_specs_literal_on_self_hosted_2026-12-23`.
Host linux_aarch64. Seed sha256 cd0ff396 (source e5b03157716), JIT `run` as the reference.
Stage 2 is rc.78, sha256 73715301 (source 780272508af), 6 GB cap per run.

`{x:?}` is the only format spec of Simple. The seed also formats the Python forms, the
self-hosted compiler prints them as text. Every converted site now calls `std.common.format`,
which both compilers run the same way.

## Sites

| place | sites | files | state |
|---|---|---|---|
| src outside frozen prefixes | 174 | 50 | converted |
| src/os and examples/09_embedded/simple_os (frozen) | 20 | 5 | listed in the record for simple-os |
| src/compiler_rust/lib/std (library of the seed) | 79 | 26 | converted (second change) |
| test | 25 | 7 | converted (second change) |

The last two rows were read by hand. Tests that checked the seed's own formatting changed with the seed
(third change): `f64_contains_and_format_spec_spec.spl` with `f64_contains_and_format_probe.spl` (18 sites)
and `short_grammar_interpreter_spec.spl:40`. `{'':24}` and `{'':12}` in `cli/parser.spl` never worked on the
seed either (help text showed the braces); they are spaces now.

## Old and new output for each kind

Fixture: `test/fixtures/format_spec_parity/cases.spl`, 17 groups. Its expected texts are what the seed
printed for the spec, copied as literals. Result: 0 wrong on the seed and 0 wrong on rc.78.

| old | call | examples checked |
|---|---|---|
| `.1` `.2` `.0f` `.1f` `.2f` `.6f` | `format_fixed(x, n)` | 0.125 -> 0.12, 2.675 -> 2.67, 99.995 -> 100.00, -0.001 -> -0.00, -0.5 -> -0.50, 1.8e300 (301 digits), NaN, -inf |
| `02` `04` | `format_zero_pad(str(x), n)` | 5 -> 05, -5 -> -005, 12345 in 4 -> 12345 |
| `x` | `format_hex(x)` | 12345 -> 3039, -5 -> fffffffffffffffb |
| `02x` `04x` `08x` `016x` | `format_zero_pad(format_hex(x), n)` | 5 -> 05, 12345 in 2 stays whole, -5 stays 16 digits |
| `#x` | `0x{format_hex(x)}` | 12345 -> 0x3039 |
| `b` | `format_binary(x)` | 5 -> 101, -5 -> 64 digits |
| `<20` `<24` | `format_left(x, n)` | padded, and text wider than the field unchanged |
| `>3` | `format_right(str(x), n)` | 5, -5, -123, 12345 in 3 unchanged |

A comparison of 60000 random values (fixed 0, 1, 2 and 6 places, `04`, `04x`, `b`) on the seed
found 0 differences. Hex and binary were compared for values that fit in 61 bits.

Three helpers were wrong and had no user of the wrong part: `format_fixed` cut instead of rounding and
lost the sign of -0.5, `format_zero_pad` gave `000-5`, `format_binary` gave empty text for negatives.
The spec had 8 failures of 42 before the repair and has none after it.

## Where the new output differs from the seed on purpose

- The seed printed 0 for `{v:x}` of a `u64` parameter in its JIT, and for values that need more than 61
  bits. The calls print the value. This affects `debug_boot_runner.spl`, `semihost/reader.spl` and the
  two riscv `startup.spl`.
- The seed JIT pads text by bytes, its interpreter by characters. `format_left` counts characters. The
  padded names are option names and file descriptions in ASCII.

## Real functions, before and after

| function | seed, before and after | rc.78 before | rc.78 after |
|---|---|---|---|
| `format_time(12.345)` | 12.35 ns | `{ns:.2} ns` | 12.35 ns |
| `format_kb(2675)` | 2.61 MB | `{mb:.2} MB` | 2.61 MB |
| `percent(1, 16)` | 6.2 | `{ratio:.1f}` | 6.2 |
| `hex_to_char(200)` | \xc8 | `\x{hex_code:x}` | \xc8 |
| `format_iso8601_from_micros` | 2023-11-14T22:13:20Z | `{year:04}-{month:02}-...` | 2023-11-14T22:13:20Z |
| `generate_help` | padded columns | `{pos.name:<20}` | padded columns |

`format_param` of the semihost reader gives the same text before and after in the seed interpreter. The
seed JIT and rc.78 refuse that module for another reason. The two riscv `startup.spl` files were not run.

## Braces that are not format specs

Left as they are, because both compilers print them the same: inline `{if c: 1 else: 0}`, and the JSON,
CSS and schema texts the seed does not take for a spec. Three texts were misread by the seed (`variable
not found`) and now have doubled braces: `web_text_gui.spl:28`, `js_audit.spl:173`, `var_probe.spl:20`.
Four more are under src/os and are listed in the record.

## Specs of the changed files

Seed, on the merge with release 4a88108919b: `format_spec.spl` 42 of 42 passed, and 41 specs that name a
changed module were run. 36 of the 41 passed. The other five fail on release 4a88108919b too, with the same
failed examples: `help_surface_production_parity` 1, `gc_core_mut_param` 1, `driver_source_loading` 3,
`helpers` 1, `cli_dispatch` 9. In its first run `cli_dispatch` had one more, the time limit example
"dispatches in under 10ms overhead"; a second run did not have it. The host had a load of about 50.

rc.78: `format_iso8601_from_micros` crashed once (signal 11, while it lowered the modules, before any
program code ran), and then gave the right output in five of five repeated runs of the same tree. The cause
of that crash is not known.

## Second change: library of the seed and tests

`format_octal` and `format_fixed_signed` are new, for `o` and `+.1f`. `format_spec.spl`: 43 of 45 passed
before they existed, 45 of 45 after. The fixture has 20 groups now, 0 wrong on the seed and on rc.78.

Real functions before and after, on the seed: `Color.to_hex`, `Utf8Error.description`,
`DependencyStatistics.summary`, `IncrementalAnalysis.summary`, `TestSummary.summary`, `FileCoverage.summary`,
`CoverageReport.summary`, `PackageFile.summary`, `OptimizationResult.summary` and `Arena.summary` give the
same text. `MetricComparison.to_string` gave (14.1%) and gives (+14.1%): the seed's interpreter ignored the
`+`, its JIT did not. `dashboard/charts.spl` did not parse (a parameter named `val`); it runs now. The other
converted functions were not run.

## Third change: the seed stops applying the specs

Seed built from this change: sha256 21c05364c2482bf9 (source b386ec97518 plus this change). "Before" is the seed sha256 cd0ff396.

| check | before | after |
|---|---|---|
| `f64_contains_and_format_probe.spl`, JIT and interpreter | 9 ok, 18 wrong, then an error on `{color:#fff}` | 31 ok on both; rc.78 also 31 |
| `f64_contains_and_format_spec_spec.spl` | 5 of 14 | 14 of 14, JIT and interpreter |
| Rust tests in `fstring_bug_tests.rs` for this change | 0 of 3 | 3 of 3 |
| parser crate, library tests | | 521 passed, 1 ignored |
| compiler crate, interpolation tests | | 23 passed, 0 failed |
| `cases.spl` (the calls, not the specs) | 20 groups, 0 wrong | 20 groups, 0 wrong |

Warning, with the source line: "W-STR-BRACE-001: `{x:.2f}` in string literal is kept as literal text: Simple has
no Python-style format specs; call std.common.format inside the braces (format_fixed, ...)".

All 55458 `.spl` files of the tree were parsed with the new parser (282 have a parse error, so their later
strings were not seen). The warning came on the 20 frozen sites, on 34 lines of the two files above and on one
test title in `format_spec.spl`, and on no CSS, JavaScript, JSON or dict text.

Before a seed with this change is deployed: simple-os must have converted its 20 sites (blocker
`blk_fmtspec_seed_deploy` of `python_style_format_specs_literal_on_self_hosted_2026-12-23`). With the new seed
they print their source text instead of the number. This search gives 20 matches on 2026-12-23 when it is
run with `-o`, and must give none in the simple-os repository:

    git grep -n -E '\{[A-Za-z_][A-Za-z0-9_.]*:#?[0-9]*x\}' -- src/os examples/09_embedded/simple_os

Limits:

- `{n:5}`, `{x:1.5}`, `{x:100%}`, `{s:5s}`, `{n + 1:5}` and `{n:-x}` stay literal without a warning. The old
  seed applied all six. CSS, JavaScript and shell texts have the same form. A search found no such format spec
  in the tree.
- The seed never supported `{x:?}`: it kept the text with a warning, and still does. The self-hosted compiler
  prints the debug form.
- The seed's code that formats a value by a spec (`ExprWithFormat` in the AST, `rt_value_format_string`) has
  no source form that reaches it now. It is still there:
  `seed_unreachable_format_spec_code_2026-12-23`.
- A test with a placeholder inside a spec was replaced, not converted. The converted form fails on both seeds:
  `seed_placeholder_nested_call_in_interpolation_2026-12-23`.

Specs with CSS or JavaScript in their strings, old seed and new seed:

| spec | old seed | new seed |
|---|---|---|
| `web_commands_spec` | 3 passed, 1 failed | 4 passed, 0 failed |
| `statement_dispatch_class_spec` | 10 passed, 1 failed | 11 passed, 0 failed |
| `js_differential_conformance_spec` | 8 passed, 0 failed | 8 passed, 0 failed |
| `non_ascii_byte_len_scanners_spec` | 9 passed, 0 failed | 9 passed, 0 failed |
| `li_marker_nth_path_key_spec` | 3 passed, 0 failed | 3 passed, 0 failed |
| `dom_color_alpha_normalization_spec` | 3 passed, 0 failed | 3 passed, 0 failed |
| `simple_web_html_hidden_attribute_spec` | 4 passed, 1 failed | 4 passed, 1 failed |
| `simple_web_css_cascade_spec` | 10 passed, 0 failed | 10 passed, 0 failed |
| `keyframe_selector_validation_spec` | 0 passed, 1 failed | 1 passed, 0 failed |
| `flex_rtl_main_axis_spec` | 0 passed, 0 failed | 1 passed, 0 failed |
| `es5_conformance_spec` | 54 passed, 0 failed | 54 passed, 0 failed |

`browser_session_security_boundary_spec` reached the 170 s limit on both seeds, so it shows nothing. The one
failure of `simple_web_html_hidden_attribute_spec` is there with both seeds.
