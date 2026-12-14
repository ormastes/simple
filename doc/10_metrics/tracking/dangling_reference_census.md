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
