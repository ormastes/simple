# Local blanket dispatch

The example declares a generic default implementation and an i64 specialization
inside the same test. The integer must return "integer" and text must return
"fallback". The original interpreter reported a missing method on str.

Run the compiler library regression from src/compiler_rust with
`cargo test -p simple-compiler --test interpreter_block_blanket local_specialization`.
