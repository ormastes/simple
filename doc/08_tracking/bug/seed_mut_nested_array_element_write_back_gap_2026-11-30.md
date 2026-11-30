# `mut [[i64]]` element write-back through `g[1]` (2026-11-30)

Status: open, reported by review of work/seed-arg-eval-once-20261128; not
reproduced on the plain AST call path.

Reported shape: a `mut` parameter bound to a nested-array element (`g[1]` of
`g: [[i64]]`) does not see the callee's mutation written back on some call
paths. Measured 2026-11-30 on `simple-local-20261128h.exe` with a same-file
callee, `push_one(g[1])` then `g[1].len()` prints 2 (write-back works). The
call-arg single-evaluation tests also pin write-back through `g[g.len() - 1]`
for local and imported callees. Still to do: identify the path the review hit
(method receiver, `exec_function_with_values_and_self`, or a JIT lane) and pin
it with a failing test before fixing.
