# Stage2 focused capsule child argv loses the worker entrypoint

Status: repair pending native verification. Producer: admitted Stage2 at
`97e764b629a3`, SHA256 `bccfa45a5d8914cb2d7213ac44c2316c340f5411b0fbfd78dbb989fa3791e9d8`.

The 1743-module build and Stage2 admission passed; compiler CLI and runner
verification failed with `ERROR: file not found: --entry` and no MIR module
verdict. The focused coordinator passed bare flags instead of the fixed worker
entrypoint. The admitted binary reproduces this with a bare --entry first;
the explicit worker prefix reaches the inherited policy gate instead.

Repair: preserve the canonical worker prefix and typed handoff for nested
children, select the distinct parse target, and dispatch a single final file
worker role only after inherited authority validation. Malformed, duplicate and mixed child/file
roles fail closed. Acceptance requires a real installed compiler CLI and
test runner build with module verdicts, not merely a routing diagnostic.
