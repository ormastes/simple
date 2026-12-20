# Simple Web Shared Execution - Requirements

Source of truth: [design](../../../05_design/ui/web/simple_web_shared_execution.md)
(owner document, 2026-12-01). This file restates only the acceptance rules that
part 1 of that document already fixes (its sections 1, 2.2, 3.2, 5.1, 5.2 and
decision D14). The detailed benchmark and acceptance gates are in the design's
section 16, which has not been received yet; requirements below that depend on
it are marked PENDING-16 and must be completed, not guessed, when it arrives.

No requirement in this file is claimed as met. No benchmark, conformance or
platform result is claimed.

## Performance objective

- REQ-SWSE-001: The product objective is a ratio `Simple elapsed / Chrome
  elapsed` below 2.0 on a declared, versioned suite of equivalent workloads
  (design 1, 3.2). The ratio is stated per named platform, build composition,
  execution mode, benchmark version, feature set and input.
- REQ-SWSE-002: JavaScript cases compare the same JS source; WebAssembly cases
  compare the same WASM bytes. SimpleScript is compared with ordinary Simple
  first; a comparison with Chrome JS of an equivalent application discloses
  type and numeric-semantic differences (design 3.2).
- REQ-SWSE-003: Every reported timing identifies the producer binary and the
  execution path actually used (seed interpreter, self-hosted native,
  interpreter / AOT / JIT), and a result measured through a different provider
  than the intended production composition is labelled as such and never
  substituted for it (design 1.2, 3.1).
- REQ-SWSE-004: Elapsed time is reported as separately measured domains
  (startup, source decode/parse, validation/lowering, compilation, guest
  execution, host conversion/dispatch, DOM work, layout/paint,
  collection/scheduling) as exclusive timings or an explicitly nested trace;
  overlapping inclusive timers are not summed (design 3.1).
- REQ-SWSE-005 (PENDING-16): the suite contents, sample counts, statistics and
  pass rule. Until section 16 lands, the existing browser-vs-Chrome benchmark
  is a smoke scenario only and is not a comparative performance oracle
  (design 2.1 "Existing benchmark").

## Executable evidence (D14)

- REQ-SWSE-010: A plan, enum, selected backend, example recognizer or emitted
  object file is not accepted as proof of executed native code, compatibility,
  isolation or speed. A claim that native code ran needs evidence that the
  generated code was entered (design D14, 2.2, 6.3).
- REQ-SWSE-011: A Web API is not accepted as supported on the strength of a
  source string that an exact-source shortcut recognizes. Support claims need
  tests with runtime-computed inputs and source variations that no literal
  comparison can match (design 2.1 "JS example shortcuts").
- REQ-SWSE-012: A second (optimizing) tier is not described as working until
  optimizing compilation and publication are implemented and verified; a
  `safe_deopt` flag or tier-policy value is not a deoptimizer (design 2.1, 2.2).

## Mode and authority

- REQ-SWSE-020: Interpreter, AOT and JIT change code production and
  scheduling, not authority or observable language behaviour; unsupported
  language/mode combinations are reported explicitly (design D03, 5.1).
- REQ-SWSE-021: AOT or JIT compilation never expands a script's permissions;
  capabilities belong to the execution context (design D10).
- REQ-SWSE-022: A JIT-disabled composition has no reachable
  executable-code-generation path, and an application with no web import does
  not initialize JS, WASM, HTML, legacy encodings or a JIT (design D13, 5.2).
- REQ-SWSE-023: The legacy SimpleScript runner's denial of ambient compiler
  execution and external script-file reads is preserved by any shared frontend
  path (design 2.1 "Legacy SS execution").
