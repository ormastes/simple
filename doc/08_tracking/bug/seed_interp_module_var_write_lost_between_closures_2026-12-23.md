# Seed interpreter: a module var write is lost between two closures

Status: open.

```simple
var counter = 0
var hooks: [fn()] = []

fn add_hook(body: fn()):
    hooks.push(body)

fn two(body: fn()):
    hooks[0]()
    body()

fn main():
    add_hook:
        counter = counter + 10
    two:
        counter = counter + 1
    print "{counter}"
```

Expected 11. Measured on 2026-12-23 (linux_aarch64, seed `471f3e4839dc`,
rc.78): the seed with `SIMPLE_EXECUTION_MODE=interpreter` gives 1. The seed JIT,
rc.78 `run` and rc.78 native give 11.

The write is kept when the closure calls a function that writes the variable,
when two closures are called from two separate calls, and for `push` on a module
array. A spec file, which has no `fn main`, is right as well: `before_each`, `it`
and `after_each` add up to 1021 there. The cause was not looked for.

Found while measuring
`colon_block_write_to_enclosing_local_differs_by_lane_2026-12-23.md`.
