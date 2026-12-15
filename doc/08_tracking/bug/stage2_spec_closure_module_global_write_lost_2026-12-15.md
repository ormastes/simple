# Stage 2 interpreter loses module-global writes made inside a spec `it` block

- **Severity:** P2 (silent lost write in specs run on Stage 2)
- **Found:** 2026-12-15 while gating `work/free-me-copyback-20261215`
- **Component:** self-hosted backend interpreter (`src/compiler/70.backend/backend/`), owner file not yet located
- **Status:** open

## Reproduction

```simple
use std.spec.{describe, it, expect}

var picks: i64 = 0

fn pick() -> i64:
    picks = picks + 1
    1

describe "g":
    it "global write from fn":
        picks = 0
        val one = pick()
        expect(picks).to_equal(1)    # Stage 2: Expected 1, got 0
```

| Binary | `it` block | `fn main` variant |
|---|---|---|
| `stage2_relctl_3c5bfd1` (release, sha256 `1a85c221…`) | `Expected 1, got 0` | `MAIN picks=2` (correct) |
| `stage2_freeme_1b42f6d` (sha256 `d68143be…`) | `Expected 1, got 0` | — |

## Impact

`test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_direct_spec.spl`
case 2 ("writes a direct self field store through a computed argument place once")
fails on Stage 2 only on its `free_me_picks` counter; the receiver store
(`loaders[1].n == 7`) lands. The failure predates the free `me` fix.
