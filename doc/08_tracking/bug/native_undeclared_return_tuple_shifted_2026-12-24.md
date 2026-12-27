# A tuple returned by an imported function without a declared return type is read as a number

- Status: FIXED (2026-12-27, `20.hir` cross-module surface tuple return propagation; `dns_native_main.spl` against `730b925063f:src/lib/nogc_async_mut/dns/types.spl` passes natively). The DNS functions that crashed also carry written types since PR 20465.
- Severity: P1 (wild pointer, the program dies)
- Found: 2026-12-24, linux_aarch64, compiler v1.0.0-rc.78 (`native-build --release`). Not tried with a newer compiler.
- Related: `native_untyped_return_fn_drops_tail_value_2026-09-13` (`len()` of such a
  result), `imported_untyped_param_receives_untagged_word_2026-12-24` (the same for parameters, fixed)

## Symptom

`fn dns_create_question(name: text, qtype: i64, qclass: i64):` returns a tuple and is
called from another module. The first native name lookup died:

```
Fatal: SIGSEGV at address 0x603052da2e300, in dns_wire_encode_message, at `q.0`
```

0x603052da2e300 is 0xc060a5b45c60 << 3. The interpreter is right, so no spec saw it.

## Cause

The caller does not know the type of the result, takes the pointer for an integer and
boxes it when it is stored in a list: `bl dns_create_question; bl rt_value_int_wide`.
Reading the element back gives the shifted pointer. A list that is returned the same
way may be read wrongly too (see the related row).

## 2026-12-26: callers in the same file are repaired, importers are not

**The program of this row is still wrong.** `make_question` / `dns_create_question` is
imported from another module, and an importer still reads the result as `Any`: integer
members read by index are right, a text member prints an address, `f64` its raw bits, `bool`
as `1`/`0`, the largest `u64` as `-1` (the same as on release, measured with two-module programs). Until the
repair below exists, **write the return type** (`-> (text, i64)`).

The cause is not the import: `tail_value_return_type_v1`
(`src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl`) gave a tuple tail no
type, so the function was `Any` (W-RET-INFER-001) in its own file too. Now a caller in the
same file gets the tuple type when both hold:

- every element has a known type where the function is declared: a literal, a typed parameter,
  a cast, arithmetic or a comparison on typed parameters, a top-level binding with an
  annotation or such an initializer. A type that mentions a type parameter of the owner does
  not count;
- nothing in the body can end the function before the tail. Any `return`, `?` (also inside a
  string), `match`, lambda, `loop` or other shape that the check does not read leaves the
  function as it was.

A function that returns a tuple with `return` keeps the error "untyped function returns a
value". Typing it would let an importer compile and read garbage where release refuses.
A generic function and a function with an untyped parameter never reach this inference.

Owner decision 2026-12-26: a tuple with an element of unknown type stays `Any` with
W-RET-INFER-001, not an error; 16 functions of `src/lib` would stop compiling. Those are
`gen_text`, `gen_ascii`, `gen_alpha`, `gen_identifier`, `gen_list_int` (`nogc_sync_mut/fuzz.spl`),
`parse_stomp_frame`, `parse_stomp_header_line` (`nogc_sync_mut/stomp/frame.spl`),
`create_benchmark_suite` (three `benchmark/types.spl`), `derive_keys`, `derive_keys_hex`,
`build_sni_extension_hex` (`nogc_sync_mut/tls/`), `yaml_null`, `json_parser_null`, `json_null`.

### The real repair: the module surface has to carry the inferred type

The importer builds the type from the surface record
(`module_surface_callable_from_function`, `20.hir/hir_lowering/module_surface_declarations.spl`),
which holds only a written return type. Once it carries an inferred one, an importer depends on
the BODY of the function, so every decision that reuses something built from an importer has to
change with that body. A draft that was never run did the surface part and was dropped for these gaps
(paths under `src/compiler/`, `D/` = `80.driver/`; "lead" = found by a survey, not re-read):

| Where | Gap |
|---|---|
| `D/cache/module_surface_skeleton_v1.spl:352-383` | builds a surface from source with blanked bodies; keeps bodies for five facts, an inferred tuple return would be the sixth. Without it importer and definition disagree. Needs a keep rule and new stored sidecars. |
| `D/driver_aot_native_output.spl` `driver_native_source_interface_text` (file-worker planner, sources fingerprint) | signature text only; the draft kept the body of a function without an arrow that has a tuple in return position |
| `20.hir/hir_lowering/module_surface_semantic_projection.spl` `_surface_function` | folds only a written return type into the semantic hashes used by `D/driver_hir_cache.spl`; the inferred type has to go in |
| `D/cache/native_prelower_object_key.spl:173-179` (`SIMPLE_NATIVE_PRELOWER_CACHE=1`) | lead: the key skips bodies, first publish wins |
| `app/cli/native_build_main.spl`, `app/buildrunner/unit_offload_cas_v1.spl:360` (`--offload-remote`) | lead: a unit is keyed on its own source without dependencies |
| `D/driver_build/library_unit_iface_v1.spl` | lead: `pub(package) fn` is not taken as a header, its body misses the kept-body digest |
| `D/driver_build/incremental.spl:1803`, `D/scv/build_invalidation.spl:339` | lead: signature-only digests, no production caller found |
| `D/cache/package_index_route.spl:184`, `D/parse_result_provider_seam_v1.spl:254`, `D/libver/pack_plan.spl:285` | not traced to the end |

Use one inference function over the parser tree for the lowering, the surface and the
projection, so type and digest cannot disagree. A function with `return` can be typed again
only together with that change.

## Until the compiler is right

Write the return type of every function that returns a value.

## How to search

1. In the source: functions without `->`. The hits whose last line is a value count.

   ```
   git grep -nE -A12 '^ *(pub |static )*(fn|me) [^>]*\) *: *$' -- <folder>
   ```

2. In a finished program: a library function whose result is boxed as a number at once.
   A hit counts if the function does not return a number.

   ```
   objdump -d --no-show-raw-insn PROGRAM | awk '
     /^[0-9a-f]+ <.*>:$/ {fn=$2; prev=""}
     /\tbl\t/ {t=$NF; if ((t=="<rt_value_int_wide>"||t=="<rt_value_int>") && prev!="" && prev!~/^<rt_/) print prev " in " fn; prev=t; next}
     /\t(mov|movk|ldrb?|ldrh|ldp|add|sub|mul|and|orr|eor|lsl|lsr|asr|neg|cset|csel|csinc|ubfx|sxtw|adr|adrp)\t[wx]0,|\tldp\t[^,]*, x0,|\tb[.a-z]*\t|\tcbn?z\t|\tret/ {prev=""}' | sort | uniq -c
   ```

   On the program that crashed it names `dns_create_question` (3) and `dns_create_message` (1).
   Names such as `serial_println+0x4` are small helpers without a symbol that load a byte
   or a length.

## Result for the two servers, 2026-12-24

Source search on release `fc87d5aa46a` and simple-os main `28aa0494`, 197 files for
`src/app/ftpd/main.spl` and 235 for `host_sshd_main.spl`. These lists were not complete:
`std.X` that lies in a library folder such as `nogc_sync_mut` was missed. The search in the
finished programs covers all of their code:

- ftpd: no function of this kind.
- sshd: four in `common/crypto/signature_sffi.spl`: `_rsa_sha256_sign_raw_checked`,
  `_rsa_sha512_sign_raw_checked`, `_ed25519_sign_raw_checked`, `_ecdsa_p256_sign_raw_checked`.
  Not reachable: `ssh_sign_exchange_hash` has no caller and the server has no ECDSA or RSA
  host key; it signs with `pure_ed25519_sign`, which has its type. The four are not in the
  built program.
- The programs ftpd (sha256 dfcab3d656c3) and sshd (83e19dae5e86, simple-os `23ecf3f6`) show
  numbers only.

## Open

- The compiler: infer the type for the importer, or refuse the call.
- The four signing functions are used by `common/jwt/sign.spl`, `common/crypto/ecdsa_p256.spl`,
  the TLS 1.3 server of simple-os and `src/app/package.registry/signing.spl`. Their result is a list
  `[status, signature]` of mixed content. No native test of them was looked for or run.
- `nogc_sync_mut/dns/parse.spl` has ten functions without a type. Nothing in `src` uses it.

## Test

`test/03_system/net_service/dns_native_main.spl` alone is not the reproducer: the DNS functions
have their types now, so it passes while the compiler fault is open. A green run does not
close this row.

The reproducer is that test against the old library file:

```
git show 730b925063f:src/lib/nogc_async_mut/dns/types.spl > src/lib/nogc_async_mut/dns/types.spl
```

Then compile the test natively, run it, and restore the file. The row closes when the test
passes that way in a native program (exit 0).

## 2026-12-25: not specific to imports, cause is in HIR

Measured on release a442374706c with the compiler sources on the seed (LLVM, C runtime,
linux x86_64). The function may be in the same module:

```
fn mk(name: text, qtype: i64, qclass: i64):
    (name, qtype, qclass)

fn main():
    val p = mk("d.e", 5, 6)
    print "direct {p.0} {p.1} {p.2}"   # native: direct 94032615018513 5 6
    var qs = []
    qs.push(mk("a.b", 1, 2))
    val q = qs[0]
    print "{q.0} {q.1} {q.2}"          # native: the program dies (x86_64 same module); imported: 96644952270977 1 2
```

On x86_64 the shifted pointer can survive the round trip, so the symptom is an address
for the text member and no crash. With `-> (text, i64, i64)` written, both forms are right.

Cause: `tail_value_return_type_v1`
(`src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl:360`) gives a tuple
tail no type, so the function is `Any` (W-RET-INFER-001). The callee returns the raw
pointer; the caller reads `Any` from the symbol and takes the word for a tagged value.
The repair belongs to HIR (`bare_tuple_return_elements_v1` has the inference for a bare
`-> tuple` already; element types other than literals, typed parameters and arithmetic
would still be `Any`). Not changed by lane fold-tuple, which had no access to 20.hir.

## 2026-12-27: cross-module surface propagation and native `730b925063f` DNS verification

Fixed in `src/compiler/20.hir/`:
- `ModuleSurfaceCallable` (`module_surface_types.spl`, `module_surface_declarations.spl`) now carries `inferred_tuple_elements_v1` when an arrow-less non-extern non-generic callable's body stays and ends in a non-empty tuple literal (or tuple-typed identifier) whose element types are all statically known (including non-generic type aliases, same-module non-generic record constructors, and calls to same-module non-generic functions with explicit return types such as `dns_create_header -> dns_encode_flags`), and `inferred_dynamic_tuple_return_v1` (`any`) when it ends in a non-empty tuple literal without `return <value>` whose element types are not all statically known (such as `dns_create_message` or `("null", nil)`).
- `declared_imported_surface_callable_type_inner`, `declared_imported_owner_callable_type`, and `declared_surface_callable_type` (`_Items/module_callable_types.spl`) project `inferred_tuple_elements_v1` through the declaring module's qualified type scope (with named-type dependency materialization in `_Items/module_reexport_materialization.spl` and sibling placeholder checks in `_Items/module_import_resolution.spl`), or publish `HirTypeKind.Any` when `inferred_dynamic_tuple_return_v1` holds so callers mark the result as a `RuntimeValue` local instead of boxing the raw pointer via `rt_value_int_wide`.
- `lower_function` (`_Items/declaration_lowering.spl`) also checks `annotated_tail_identifier_type_v1` and `tail_value_return_type_v1` for untyped-parameter functions so tail-tuple builders like `dns_create_message(header, questions, answers, authority, additional)` return their tuple word instead of lowering as `Unit`.
- Verified natively (`LLVM 18` + `clang 18`, `linux_aarch64`): unmodified `test/03_system/net_service/dns_native_main.spl` compiled against `730b925063f:src/lib/nogc_async_mut/dns/types.spl` exits `0` (`PASS`), covered by `test/01_unit/compiler/mir/native_undeclared_return_tuple_imported_repro_spec.spl` and `test/01_unit/compiler/20.hir/undeclared_tuple_return_cross_module_prevention_spec.spl`.
