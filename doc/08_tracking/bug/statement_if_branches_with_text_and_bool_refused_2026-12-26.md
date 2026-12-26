# An `if`/`else` statement is refused when its branches end in text and bool

Status: VERIFICATION PENDING. Found 2026-12-26. The type rule was repaired the same day in
`af3e1a26ed1`; a native build by a Stage 2 that contains the repair has not run.

The type check gives an `if`/`else` one type even where nobody reads the value. When one
branch ends in a call that returns `text` and the other in a call that returns `bool`, a
native build stops:

```simple
fn take() -> text: "x"
fn bad(m: text) -> bool: false

fn comb(is_all: bool, name: text) -> bool:
    var acc = is_all
    if name == ")":
        take()
    else:
        bad("unclosed {name}()")
    acc
```

```
E-TYPE-BOOL-TEXT: 0:0: type mismatch: expected text, found bool ... in fn comb
```

The value of the statement is dropped, so the program is valid. The message has no line
number either. Reproduced with the rc.84 Windows compiler.

**Effect:** the same form in `_pp_parse_combinator`
(`src/compiler/10.frontend/core/parser_preprocessor.spl`, from `fd8ead9a2ea`) failed rungs 2
and 3 of the Linux lane in ladder run 51820843056: the phase 1 compiler could not compile
its own source. That function is now written without the `else`; the example above compiles
in that form.

**Repair (`af3e1a26ed1`):** the branch types of an `if` or `match` whose value is dropped are no
longer joined; a value that is bound, returned or passed on is still checked. Test:
`test/01_unit/compiler/type_infer/statement_branches_not_joined_spec.spl`.
