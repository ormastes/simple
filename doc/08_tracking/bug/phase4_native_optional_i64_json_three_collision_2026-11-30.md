# Phase 4 native optional integer three collapses at the CMM JSON boundary

Status: native old-binary behavior independently reproduced; source fixture
authored, native execution UNRUN. No production ABI or application fix proposed
as verified. No interpreter/Rust seed result may substitute for native evidence.

The actual CMM server built from `30ed3fe086ec` has SHA256
`2497cd6868685bef63582ee9b7b74669859f2e9875b65b58472e5c0191af766e`.
Its controlled offline native protocol run established:

- A clean PRINT-only document with version 3 publishes version 0.
- Hover at line 1, character 3 on a line with three leading spaces returns
  null; character 4 on the same line returns PRINT documentation.
- Line 2/character 1 and line 0/character 8 return the expected command help.
- A version 4 document containing the known LOCAL/macro lexer error publishes
  version 4 and CMM1004. The lexer error does not cause the numeric failure.

The retained receipt and raw protocol frames are under the separate CMM lane:
`build/phase4-expanded-cmm-native/cmm_numeric_control.sdn` and its `.artifacts`
directory. This is evidence about the old compiled binary, not execution of the
new regression fixture or a diagnosis of its exact producer instruction.

`lsp_json.spl:229` returns `i64?` through the actual `int(num_str)` conversion;
handlers coalesce version, line and character with zero. Those handlers/helpers
are unchanged between the old source and the reviewed COFF branch. Their valid
JSON digit/brace paths do not explain why only the value three disappears.

The runtime nil word is three. The closest existing staged-native issue is
`optional_scalar_runtime_classified_three_becomes_none_2026-10-11.md`, whose
source repair was not natively verified and explicitly leaves ambiguous builtin
and runtime-call results subject to runtime nil classification. Its executed
MIR tests model Option runtime functions and cannot qualify a native ABI. The
older `optional_i64_return_payload_corruption_2026-08-31.md` FIXED claim concerns
seed/JIT producer-consumer behavior and does not qualify this native binary.

The new `scripts/check/fixtures/native_optional_i64_json_probe.spl` compares
independent absolute values 2/3/4/7/11/19 through total conversion, implicit
optional builtin return, a declared total user-function return, explicit Some,
and the actual direct/nested CMM JSON getter. It also checks literal/arithmetic
three, genuine nil, and a missing JSON field. Presence and coalesce observations
are both required. No parser is replaced by a constant, no version-three branch
is special-cased, and every failing boundary contributes to a nonzero exit.

Before any production repair, use a newly qualified reviewed P2/P3 native
producer and retain its hash, source/SCV identity, exact argv, stdout/stderr,
exit code and emitted MIR/IR for the optional-return boundaries. Candidate
source path: `ensure_option_handle` and `local_is_provably_scalar_payload` in
`50.mir/_MirLoweringExpr/switch_operators_calls.spl`, plus the typed total-builtin
call result and optional coalesce lowering. A total scalar must become Some
based on its ABI/type provenance, including raw bits three. Unknown extern or
genuinely nullable values must retain their real absence semantics. Do not
whitelist the CMM version value, flatten all optionals, or claim a broad fix
from an interpreter-only passing test. The exact missing-provenance edge is
not yet natively proven. The narrow source change below is authored and UNRUN.

Read-only source finding: the `int` builtin arm (around line 10883) emits
`rt_string_to_int_any` with MIR I64 return type and returns its destination
without registering total scalar provenance. `local_is_provably_scalar_payload`
(around line 972) deliberately does not infer scalar identity from I64 alone,
because that slot also carries erased handles. Its literal/arithmetic provenance
set is therefore the appropriate narrow repair candidate for this known-total
conversion result, subject to checking whether `emit_call` has also marked the
destination as an erased runtime value. The runtime/optional provenance guards
precede that set, so blindly adding a marker may not suffice. Preserve unknown
extern behavior and verify the generated optional-return path with the new
native fixture before claiming a repair.

Approved source delta: only the `int` builtin arm now marks its fresh result
in `static_scalar_locals`. `MirBuilder.emit_call` only allocates the temporary
and emits Call/CallTerminator; it does not add runtime/optional/extern provenance
in the expression lowerer. The general direct-call HIR return metadata path is
bypassed by this builtin arm. Global I64 inference and extern guards are unchanged.

Provider scope: the owned C definition `runtime_native.c:8263` returns raw
`int64_t` on every path, using bounded `strtoll` parsing; invalid/no-digit text
and an invalid text view return zero. Numeric prefixes and signs are accepted.
No definition/reference of this exact symbol was found in owned Rust `.rs`
sources (vendor and target trees excluded). This is therefore an exact-symbol,
owned-C-provider contract, not a claim that arbitrary bootstrap/Rust integer
parsers or externs are total. Any other provider of this runtime symbol must
preserve its raw-i64 ABI before qualifying a native candidate.

Focused MIR shape regressions cover direct builtin optional return and a two-local
copy relay, while existing early/late nullable extern tests remain unchanged.
The native fixture additionally requires invalid/empty text to be Some(0),
`3tail` to be Some(3), signed whitespace text to be Some(-3), and missing JSON
to remain None. All new MIR and native cases are UNRUN. No bootstrap or dispatch
has been performed; existing cycle limits have not been reset.
