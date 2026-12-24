# Native: `map` over a list of several kinds gives addresses for texts and floats

**Status:** OPEN (P1, silent wrong value)
**Date:** 2026-12-24

```
val d: list = [1, "x", true, 2.5]
print d.map(\x: "{x}!")     # [1!, x!, true!, 2.5!]   native: [1!, 195260735169185!, 1!, 247866119422017!]
print d.map(\x: x)          # [1, x, true, 2.5]       native: [1, 216953012585121, 1, 272093623091265]
var g: list = [1]
g.push("q")
print g.map(\x: "{x}!")     # [1!, q!]                native: [1!, 195260735217937!]
```

Measured on release fb662ed1eb0 (Rust seed, LLVM lane). Right on the same list: `for x in d` with `"{x}!"`, and `filter`. Right too: `map` over a list of one kind.
The result list prints its elements as integers, and the lambda takes the element as one: neither sees that the word is tagged.
The repair of `native_declared_list_local_takes_first_element_kind_2026-12-24` does not change it. Found in the review of that repair.
