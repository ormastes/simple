# JSON tokenizer: single-pass numeric span validation

Date: 2026-12-06. Historical retained native compiler component diagnostic.
No current product performance or qualification claim.

## Change and semantic contract

The canonical `std.common.json.tokenizer` previously scanned each candidate
number to determine its maximal span, then reread every byte to validate the
grammar. Both tokenizers also reread the first non-whitespace byte. One private
shared number scanner now validates while consuming the candidate, reusing
the first byte around whitespace. The public number validator and bounded
tokenizer return immediately on an invalid state; the unbounded tokenizer
must still consume the entire original malformed numeric-candidate span and
emit exactly one INVALID token before resuming at the same next byte. The
existing byte and token budgets, error precedence, string scanning, numeric
conversion, token spelling and lazy punctuation table remain unchanged.
The matched A10 fixture is unchanged.

## Native component evidence

Inspected source `26a5d1f480f3746cb6360a6e0b668bc5db5b7941`.
Retained pure-Simple LLVM Linux P1 producer `0420ce10fabb92ca4660f73a8b7b8132feb39ee1`,
binary SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`.
The exact baseline source SHA-256 is
`8bce681a164f59a536831dc4a63eab87b661b102eced9bdc662d3e6c2c444580`
and final candidate source
`6a9c0a5d4cd165ef467c9abf5fa31bbd29bc7e8e8ce16d245421b7b9c6f0abef`.
Both were emitted into object SHA-256
`3320cb2e10a00de96f5c95d3bc9f55da65bbc25e0e9323177023084015b73990`
and linked with genuine retained runtime native, legacy and intrinsics
objects plus the genuine SIMD UTF-8 and dispatch providers compiled from
the matching producer source. No substitute tokenizer or array owner.

The independent Python regex/punctuation oracle checked each full unbounded
token sequence (both type and raw value, including Unicode and invalid spans),
bounded success/error/message/empty-result behavior and public number
grammar. 2,874 correctness inputs (including exhaustive short numeric spans,
random and 16 KiB valid/invalid numbers, budget/error precedence) plus 12
timed inputs passed in both lanes; input bytes were unchanged. The final
candidate was timed after the early-invalid-exit correction, not the initial
variant that consumed the rest of an invalid standalone number.

168 timed unbounded-tokenization observations; seven interleaved repetitions
per input/lane, one process per size, CPU53, warm controller. The timed region
contains complete tokenization including allocation, excludes input
creation, verification and release. No allocator/RSS claim.

| Source bytes | Input | Baseline p50 ms | Candidate p50 ms |
|---:|---|---:|---:|
| 600 | Long numbers | 0.0200 | 0.0162 |
| 143 | Small integers | 0.0113 | 0.0131 |
| 2040 | Mixed JSON | 0.1162 | 0.1096 |
| 962 | Whitespace and punctuation | 0.0239 | 0.0222 |
| 4785 | Long numbers | 0.1749 | 0.1440 |
| 1122 | Small integers | 0.1060 | 0.1065 |
| 16275 | Mixed JSON | 1.0610 | 0.9748 |
| 7682 | Whitespace and punctuation | 0.2346 | 0.2234 |
| 38198 | Long numbers | 1.4908 | 1.1879 |
| 8989 | Small integers | 0.8843 | 0.8521 |
| 130134 | Mixed JSON | 9.7601 | 9.0994 |
| 61442 | Whitespace and punctuation | 2.4142 | 2.1790 |

Ten medians improved; the largest long-number and mixed cases improved by
20.3% and 6.8%. The two smaller integer cases did not improve. The smallest
143-byte case rose 1.8 microseconds, with overlapping observed ranges
(10.8–14.5 vs 9.9–28.1 microseconds); the 1122-byte case rose 0.5%,
also within overlapping ranges (96.9–134.5 vs 85.2–567.0 microseconds).
The diagnostic cannot establish universal improvement or reliable tails.

The final canonical module was also separately compiled into ELF object
`57359c7b4249bd184c7c77f20155e292f0254730d198427db6b616fa35d9f159`.
A direct native public control exercised all three new SSpec contracts
and exited 0 with empty streams. Full SSpec execution against a rebuilt
current release and target qualification remain pending.

Evidence root: `C:/dev/wt-perf/json-number-scan-runtime-ab-20261206/`.
Use `early-exit/{src,provenance.txt,hex.o,kernel.disasm,corpus.py,timing.c,timing.sh,results.tsv}`
for the final A/B and `implementation/{src,hex.o,public.sh,public.result,public.provenance}`
for the canonical component. The root's initial variant is retained separately.
