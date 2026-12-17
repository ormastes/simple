# Stage 2 parser rejects the tuple pattern in interpreter_control.spl:1963 (if val (method, owner) = ...)

**Filed:** 2026-12-15 (lane sub4-s2-push-own)
**Status:** closed

Release 76708040e78 added 'if val (method, owner) = self.imported_static_method(...)' at interpreter_control.spl:1963. The Stage 2 parser stops there ('1963:40: expected identifier or constructor pattern after if val/var'), so every embedded-frontend spec that imports the backend interpreter fails to parse on Stage 2 (interpreter_mut_param_copyout_spec, interpreter_free_me_receiver_copyback_hir_spec). The seed parses it.

2026-12-15: lane Stage 2 1e9d1b35 (8bd59acd148 on a38e299ef22): interpreter_mut_param_copyout_spec rc=1 and interpreter_free_me_receiver_copyback_hir_spec rc=1 with '[first-compile-error] parse error in src/compiler/70.backend/backend/interpreter_control.spl: 1963:40:expected identifier or constructor pattern after if val/var'. Seed: 61/61 and 1/1.

## Correction (2026-12-15)

The tuple `if val` at `interpreter_control.spl:1963` is in the lane's base
`a38e299ef22` (from `76708040e78`). Release already rewrote it in
`a3f25c44605` ("avoid tuple pattern in if val for selfhost parser"), which
landed after that base. It is not a lane defect. It goes away when the lane
rebases past `a3f25c44605`; re-verify on that Stage 2.
