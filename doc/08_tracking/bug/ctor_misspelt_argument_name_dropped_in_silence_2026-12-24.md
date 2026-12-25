# Constructor: an argument with a name that is no field is dropped in silence when the meant field is optional or has a default

**Status:** VERIFICATION_PENDING (P1 — HIR + MIR compile-error fix and unit reproducer/prevention specs landed; awaiting compiled Stage-2/P3 binary run)

`S(b: 1, vv: Some(k + 5))` for a struct with fields `b: i64` and `v: i64?` compiles; the argument `vv:` is dropped. Natively the program goes on: the optional field `v` is absent (`s.v ?? 40` gives 40, so 140 where 105 and 107 were meant), and a field with a default keeps the default (`U(n: 1, bb: 7)` with `b: i64 = 9` gives `u.b == 9`, 91 where 71 was meant). No message in either case. The self-hosted interpreter also accepts the construction and stops only when the field is read, with "no such field: v", which names the field and not the misspelt argument. The seed refuses the program ("Cannot infer field type: struct S field w (declared fields: b, v)"). When the meant field is a required plain one the compiler does stop, with E_ATTR_REQUIRED_UNINIT ("required field S.b is not initialized"), so only optional and defaulted fields are hit. Wanted: a compile error that names the unknown argument and the declared fields, in both lanes. lower_struct_construct collects named arguments into a dictionary and never checks that every name was used; constructor_argument_fields_v1 (hir_definitions.spl, with 191) returns the unknown name unchanged, which no field matches. Same on release d9a6bd48b11, d1d2a9ff9c0 and 60c2aa68b67.

## Program

```
struct S:
    b: i64
    v: i64?
struct U:
    n: i64
    b: i64 = 9
pub fn answer(k: i64) -> i64:
    val s = S(b: 1, vv: Some(k + 5))
    val u = U(n: 1, bb: 7)
    if k % 2 == 0: return (s.v ?? 40) + s.b * 100
    u.b * 10 + u.n
```

## Evidence

irprobe.sh, n = 4, on release d9a6bd48b11: interpreter "error: no such field: v", native 140 91 140 91. Program ~/.cache/c21f/values4-keep/rev191/p3/misspelt_optional_and_default.spl.

Required plain field: ~/.cache/c21f/values4-keep/rev191/p3/misspelt_plain_field.spl is refused in both lanes with E_ATTR_REQUIRED_UNINIT.

Seed (interpreter run of ~/.cache/c21f/values4-keep/rev191/p/unknown_name.spl with a main): HIR lowering error "Cannot infer field type".
