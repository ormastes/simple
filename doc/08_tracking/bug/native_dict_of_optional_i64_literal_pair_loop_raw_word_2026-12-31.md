# Native: the pair loop over a `Dict<text, i64?>` literal gives a wrong number

Status: open 2026-12-31, P1: a wrong value without an error. Seen natively on Windows x86_64
with release d5b061d1c2e run by the seed. The interpreter is right.

    fn si(v: i64?) -> text:
        if val x = v: "{x}" else: "nil"

    fn main():
        val d: Dict<text, i64?> = {"a": 3, "b": None}
        var out = ""
        for (k, v) in d: out = out + k + si(v) + " "
        print(out)

Native gives `a24 bnil`, the interpreter `a3 bnil`. 24 is the tagged word of 3.
This is the loop of a longer program, cut down by hand; the longer one was run.

Right in the same run: `d["a"]`, `d["b"]` and `d.values()` of this dictionary; the pair loop
over `Dict<text, f64?>`, over `Dict<text, bool?>`, and over an untyped literal of `i64?` values.

`native_dict_of_optional_i64_index_reads_wrong_2026-12-24` (closed) was the same wrong form for `d[k]`.
The record of #22609, `native_optional_tuple_member_remaining_places_2026-12-31`, names this
case in one sentence and does not repair it. The cause was not traced further.
