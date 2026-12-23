# Self-hosted `run`: a method whose impl is in another module than its class returns an untyped value

**Status:** open (P2). The peer session's lane R1 traced the cause and fixes it.

With the class in one module and its impl in another, the symbol table of `main` has no entry for the method, so the local
that takes its result has no type. `is_some` on a nil field is then refused, and a `u64` is computed as signed without an
error. Programs: `test/fixtures/repro/vpclean_l6/impl_other_module/`.

| Program | Impl | S2A `run` |
| --- | --- | --- |
| `split/main.spl` | other module | `unresolved method call: is_some` |
| `same/main.spl` | same module | `some false` |
| `us/main.spl` | other module | `shift -1` (the seed: 15) |
| `ss/main.spl` | same module | `shift 15` (the seed: 15) |

The coordinator ran these. The `half`, `wrap` and `less` lines are wrong in both layouts and do not prove this fault.
Native Cranelift code gives `shift 15` in both layouts on S2A and S2B (R1); LLVM is not measured.

First seen by lane l6 in `interpreter_backend_frame_scope_push_spec` at `hir_lowering/statements.spl:238`. It blocks
`stage2_interp_unbound_rt_allocation_owner_identity_2026-12-14`.
