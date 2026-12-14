# Block implementation lifetime

The first example shadows a module blanket with a local blanket and an
integer specialization. The nested conditional shadows the local blanket
again. The text result must change from "inner" to "nested" and back.
The sibling example must see "outer" for both integer and text receivers.

Run the compiler library regression from src/compiler_rust with
`cargo test -p simple-compiler --test interpreter_block_blanket restores_sibling_dispatch`.
