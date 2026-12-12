# Interpreter backend rejects int dict keys (2026-12-12)

**Status:** fixed in source (PR work/interp-dict-int-keys); verification below.

## Repro
```
fn main() -> i64:
    var d: Dict<i64, text> = {}
    d[0] = "x"
    print d[0]
    print d.has(0)
    0
```
`Interpret error ...: dict key must be text`. Consequence:
`compiler.hir.hir_types.SymbolTable.new()` (`Dict<i64, Scope>`) cannot run under
the pure-Simple interpreter, failing cases 3/4 of
`test/01_unit/compiler/hir/hir_owner_name_spec.spl`.

## Root cause
`Value.Dict(Dict<text, Value>)` in `src/compiler/00.common/runtime_value_v1.spl`;
the dict literal (`interpreter_expr.spl`), index read/assign
(`interpreter_places.spl`), dict methods / for-loop (`interpreter_control.spl`)
and `in` (`interpreter_binop.spl`) only matched `Value.String` keys.

## Fix (typed key, injective encoding)
The map stays text-keyed. `backend_dict_key_encode_v1(Value) -> text?` /
`backend_dict_key_decode_v1(text) -> Value` (runtime_value_v1.spl):
int `n` -> `"\ti<n>"`; text starting with `\t` -> `"\ts<text>"`; any other text
unchanged (no cost for ordinary text keys). `keys()`, `items()`, `for k in d`
decode back, so int keys come back as `Value.Int` and `0` never collides with
`"0"`. Covered: literal, index read, index assign (incl. compound op), get, has,
contains_key, contains, remove (new), keys, items (new), values, len, iteration,
`in`. SDN and literal_converter dict builders encode text keys too.
Known remaining: non-int/non-text
keys (tuples, bools) are still rejected.

## Specs
- `test/01_unit/compiler/backend/interpreter_dict_int_keys_repro_spec.spl`
- `test/01_unit/compiler/backend/interpreter_dict_typed_keys_spec.spl`
