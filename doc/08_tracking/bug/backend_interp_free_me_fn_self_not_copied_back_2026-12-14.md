# Self-hosted backend interpreter silently drops `self` mutation in a free `me` function

- **Severity:** P2 (silent lost write: no error, no warning)
- **Found:** 2026-12-14, Fable review of lane sub4-s2-me-topup
- **Component:** `src/compiler/70.backend/backend/interpreter_calls.spl` `call_hir_function`
- **Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)

## Reproduction

```simple
struct P:
    x: i64
    xs: [i64]
impl P:
    me set(v: i64):
        self.x = v
    me add(v: i64):
        self.xs.push(v)
        self.x = self.x + 1

struct Loader:
    cfg: P
    mods: Dict<text, P>
    n: i64
impl Loader:
    me begin(k: text, v: i64) -> i64:
        self.n = self.n + 1
        self.cfg.set(v)
        self.cfg.add(v)
        self.mods[k] = P(x: v, xs: [])
        self.n

me loader_begin(self: Loader, v: i64) -> i64:
    self.begin("free", v)

fn main():
    var l = Loader(cfg: P(x: 0, xs: []), mods: {}, n: 0)
    val r4 = loader_begin(l, 8)
    print "G r4={r4} n={l.n} cfgx={l.cfg.x}"
```

| Binary | Output |
|---|---|
| seed `bin/local/simple run` | `G r4=1 n=1 cfgx=9` |
| Stage 2 `stage2_cc866b3` (sha256 `f4b61f556920c7c7`) | `G r4=1 n=0 cfgx=0` (the mutation is lost) |

Probe: `rv1.spl`, section G (the lane scratch directory, not durable).

## Cause

`interpreter_calls.spl:806` publishes the receiver copy-out only when

```simple
if i == 0 and i < n_args and fn_.is_method and not fn_.is_static:
    copy_receiver = interp_copyout_struct_receiver(fn_.is_mutable, param.name, value)
```

A free `me f(self: T, …)` function is `is_mutable` with an explicit `self` param 0, but
it is not `is_method`. Its final `self` is never published, so the caller's value is not
updated. Git blame traces the gate to release commit `915f1d28127`, before this lane.

## Impact

`#17196` introduced exactly this wrapper shape in
`src/compiler/99.loader/module_loader_compat.spl` (`me moduleloader_begin_bound_execution_v3(self: ModuleLoader, …)`
around lines 2167 and 2175, and siblings). Any run of those wrappers on the self-hosted
interpreter loses the loader's state changes.

## Closing gate

A direct spec with the free-`me` shape above prints `n=1 cfgx=9` on a Stage 2 binary, and
a plain free `fn f(self: T)` still publishes nothing.

## 2026-12-22 verification (linux_x86_64)

Closed. interpreter_free_me_receiver_copyback_direct_spec.spl 3/3 PASS run directly by Stage 2; interpreter_free_me_receiver_positional_direct_spec.spl 4/4 PASS run directly by Stage 2. Section G shape on Stage 2 prints r4=1 n=1 cfgx=9 (the defect printed n=0 cfgx=0).

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
