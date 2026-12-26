# A tuple returned by an imported function without a declared return type is read as a number

- Status: OPEN in the compiler. The DNS functions that crashed have their types now.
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
