---- MODULE BadInvariant ----
EXTENDS Naturals
\* Negative control for `simple verify --exec-tlc`: Safe fails after one step.
VARIABLE x
Init == x = 0
Next == x' = x + 1
Safe == x < 1
====
