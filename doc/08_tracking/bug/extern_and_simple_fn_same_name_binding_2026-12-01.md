# Bug: an `extern fn` imported through a glob loses to a same-named Simple function, in both lanes (2026-12-01)

Status: OPEN. Owner decided on a lint (see Decision below); the product site
uses an alias import.

## Repro

Repro (fixture not kept; recreate from this description): `abi.spl` declares
`extern fn getpid() -> i32` and `export getpid`; `user.spl` does `use abi.*`
and calls `getpid()`; `wrap_a.spl` / `wrap_b.spl` define Simple
`pub fn getpid() -> i64` returning 777 / 778; `main.spl` imports all three.

Seed `db800f2d82523104`:

| lane | output |
|---|---|
| `SIMPLE_EXECUTION_MODE=interpret` | `wrong:777 777 778` (user_pid ran wrap_a's body) |
| `SIMPLE_EXECUTION_MODE=jit` | HIR error `ambiguous call to getpid` -> interpreter |
| JIT with the ambiguity ignored (diagnostic build) | `wrong:778` (the bare symbol is the last Simple definition) |

## Cause

`flatten_fn_owners` records only `Node::Function`, never `Node::Extern`, so the
re-export walk (`flatten_reexport_definer`) does not see the extern its glob
source declares. `flatten_emitted_symbol` also lets one Simple definition keep
the bare name, which is the extern's link symbol, so even a correct walk has no
symbol that names the extern.

## Product site

`src/lib/nogc_sync_mut/io/linux_machine_process_origin_v1.spl` gets `getpid`
from `use std.nogc_sync_mut.io.linux_machine_policy_abi_v1.*`; three Simple
`getpid` wrappers co-compile in the hosted compositor unit. It now imports
`std.nogc_sync_mut.io.sysinfo_ops.{getpid as sys_getpid}` (the same `rt_getpid`,
and what the interpreter already ran).

## Needed

Owner decision: either an extern keeps the bare symbol whenever any module
declares it (every colliding Simple definition is owner-mangled), or extern
and Simple function names must not collide (a lint). Then the walk treats an
`extern fn` declarer as a definer, typed from `flatten_extern_owner_returns`.

## Decision (2026-12-01)

The owner chose the lint: extern and Simple function names must not collide
(rule `extern_simple_name_collision`, PR #13368). The product site uses an
alias import, which that lint accepts.
