# Native Stage 2 code: a method on an optional class local gets the option box

**Status:** FIXED (2026-12-26; evidence: doc/08_tracking/evidence/bootstrap_verification_x86_64_2026-12-26.md)
**Date:** 2026-12-23

```simple
var s = make(50)      # make is declared -> Counter?
if s == None:
    return
s.n = 9
s.bump()              # self.n = self.n + 1
print("{s.n}")        # seed: 10; native Stage 2: 5
```

`test/fixtures/repro/bugclose_c2/optional_class_local_mutation.spl` on linux aarch64. The output is the same on Stage 2 built from `eefba6a212f` and from `92c632e24ed`, with
Cranelift and with LLVM:

| Step | Expected (seed) | Native Stage 2 |
|---|---|---|
| `s.n`, then `s.read()` | 50, 50 | 50, **4** |
| `s.n = 9`, then `s.n` | 9 | 9 |
| `s.bump()`, then `s.n` | 51 | **5** |
| `s.n = 9`, `s.bump()`, then `s.n` | 10 | **5** |
| `var s: Counter? = Counter(n: 50)`, `s.bump()`, then `s.n`, `s.read()` | 51, 51 | **5, 5** |
| `if val c = s`, write and `bump()` on `c` | 10, 10 | 10, 10 |

## Which part is wrong

The method call. The write reaches the object. The method gets the option box as `self`. The first word of the box is 4,
so `read()` returns 4 and `bump()` makes it 5. Later reads then take the box for the object and return 5.

`unwrap_optional_class_receiver_v1` in `method_calls_literals.spl` is meant to open the box for such a call. Why it does not
act here was not looked into. `mir_optional_record_receiver_reads_option_box_2026-10-25.md` says a method call on a `T?`
receiver fails to compile and is not a silent misread. For a class that is no longer true.

Related, all closed:
- `stage2_optional_class_receiver_method_unresolved_2026-11-07`: the compiler rejected the call. Its fix added the unwrap.
- `optional_field_read_after_nil_check_reads_option_box_2026-10-25`: the same fault for field reads.
- `me_method_mutation_through_optional_binding_discarded_2026-08-04`: the same symptom in the interpreter, closed as not
  reproduced.
