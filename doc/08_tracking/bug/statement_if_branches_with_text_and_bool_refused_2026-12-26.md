# An `if`/`else` statement is refused when its branches end in text and bool

Status: OPEN (the one place it stopped the bootstrap is rewritten). Found 2026-12-26.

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

**Proposed fix (not started):** do not join the branch types of an `if` in statement
position. Start at `case If` in `src/compiler/30.types/type_infer/inference_expr.spl`. The
check must stay for an `if` whose value is returned or bound.
