# Dangling reference census for TODO 1444

The Linux checkout at `d017eadac04e566d76bccb9adc565faa1d6126f9`
reported 89 findings across 21,420 tracked source files. With the restored
modules staged, `sh scripts/check/check-dangling-references.shs` reported
49 findings across 21,422 files and exited 1. All 14 checker fixtures passed.
Ten reports concerned bare enum variants. Ten more concerned tracked test
fixtures and helpers. These providers now resolve only under the named test
module. The other 20 findings were addressed in source and imports.

| Owner | Remaining | Follow-up |
| --- | ---: | --- |
| Compiler cache | 14 | Recover the native object identity codec and match the existing NOS1, NOA1 and NOR1 byte and digest vectors. |
| Compiler loader | 7 | Restore the parser SIMD execution capability owner and verify its affinity checks. |
| Compiler Rust standard library examples | 10 | Migrate UI examples to current providers or establish their supported package root. |
| Compiler Rust standard library and tools | 16 | Resolve legacy host, SDN, network and tooling imports under their actual module roots. |
| OS crypto | 1 | Resolve the missing bignat modular exponentiation function used by P-521. |
| OS package CLI | 1 | Restore the full-file reader used by package inspection without silently truncating input. |

## Verification limits

The compiler-library interpreter passed three milli-unit examples, two
capability rights examples, eight macro and resource generator examples,
four static leak-check examples and two package authority examples. The
package adapter shell contract passed. The loader integration spec passed
two of three examples. The third still requires the interpreter load
facade. No package publication or native runtime qualification was tested.

Five block backend and five FAT32 examples failed in both the original
and edited specs before reaching the changed assertions. The interpreter
could not resolve `_block_device_identity_owner_v1` inside the mutex call.
Recheck these ten cases on the deployed runner. Keep the overall issue
open until the outstanding owners and registration audit are resolved.

## SPK input and shared list mapping, 2026-12-15

The scan with these changes on e5f940a585aa found 46 references across
21,503 files and exited 1. Compared with the 49 findings above, only the
two list mapper imports and the package reader import disappeared. The
standard library and tools group now has 14 findings. The package CLI has
none. The other four groups are unchanged.

Two compiler-library interpreter examples reproduced the missing mapper
and passed after both consumers imported the sibling implementation.
Five SPK examples exercised the production read loop with injected file
operations, including short binary reads, EOF, an oversized package and
open, read and close failures. Guest verification of the actual descriptor
calls and CLI remains open. Prior wiring and registration checks reported
success with existing debt, including unregistered non-bare sites.

## Filesystem, network and prime inversion, 2026-12-15

The scan on 9379d8482a81 with this patch found 39 references across
21,503 files and exited 1. Four legacy filesystem imports now resolve to
fs_sffi. A shell regression checks the re-exports and every native call
name in the three common consumers. Two NetError examples passed for the
legacy provider. Live TCP and UDP tests still require core.result and
the legacy runtime. The remaining groups are cache (14), loader (7),
legacy UI examples (10) and legacy library and tools (8).

Both inversion adapters failed on the absent mod_exp before the change.
Three examples passed using fixed.mod_inv_ct with small prime moduli and
a two-limb boundary. These probes do not establish full-width P-521
correctness or timing properties. Keep full-size vectors outstanding.
The cache digest preimages remain unresolved. The parser capability
provider and companion AVX2 lowering module still require implementation.

## Legacy database, discovery and type inference, 2026-12-15

The scan on 3c5bfd168a97 with this patch found 33 references across
21,504 files and exited 1. Six reports disappeared and none were added.
The remaining groups are cache (14), parser capability (7), legacy UI
examples (10) and legacy deployment HTTP URL imports (2).

The legacy database never used the missing simple_sdn imports. Reading
an absent database could write the lock marker into the data path.
Three interpreter examples verified sidecar locking, updates and
two appended SDN rows. Four type inference cases exercised tuple order,
arity failure, successful unification and variable binding. The previous
success path evaluated an unbound Unit value.

Explicit path casts failed in the interpreter. The path aliases follow
the synchronous host text convention. A temporary directory and Unicode
filename exercised the aliases with host file operations. A wiring check
covers the legacy exports and callers. End-to-end async project discovery
was not exercised.

## Legacy HTTP URL imports, 2026-12-15

The scan on f26259faf0fe with the URL provider found 31 references
across 21,505 files and exited 1. Only the two missing HttpUrl findings
disappeared. A separate import probe rejected the unqualified units.url
path. The corrected std.units.url import passed under the legacy root,
and a scoped scan of the provider and all three consumers reported zero
findings. The five parser examples cover original query spelling, local
HTTP, missing authorities, unsupported schemes, ports, IPv6 framing and whitespace.
No network request was sent. The remaining groups are native object cache
(14), parser capability (7) and the legacy UI examples (10).

## Counter example, 2026-12-15

The scan on cdbf608bf42d with the counter migration reported 30 findings
in 21,505 files and exited 1. Only the old widget_renderer import dropped.
Nine findings remain in the other UI examples, 14 in the object cache
and seven in parser capability checks.

The original counter failed to parse at its first button closure. The
example now uses the current widget tree and synchronous terminal facade.
Two interpreter examples checked shortcuts, step selection, reset, mouse
hit regions and repeated rendering. A Linux PTY reproduced a lost mouse
sequence when mixing buffered and timed reads. After switching to a single
timed reader, it verified keyboard and click updates and terminal restoration.
A second PTY case verified a batched click, shortcut and Escape. Windows
and deployed native execution remain unverified.
