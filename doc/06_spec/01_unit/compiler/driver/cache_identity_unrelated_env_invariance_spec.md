# Native cache environment identity invariance

Executable source: `test/01_unit/compiler/driver/cache_identity_unrelated_env_invariance_spec.spl`.

This manual documents the expected assertions, not executed evidence.

## Existing contract

The HIR and native module cache environment fingerprints ignore unrelated
wrapper variables and private cache roots while retaining semantic compiler,
target, ABI and code-generation switches. The whole-build environment
fingerprint remains complete and refuses malformed or duplicate input.

The explicit post-MIR v2 leaf route separates authenticated acquisition
identities from a semantic route. It still requires the original source
admission and rejects missing or mismatched live acquisition data.

## Ordinary SCV module witness

### Keep only authenticated generation rotation out of module identity

1. Construct equivalent admitted immutable source snapshot, tree, commit,
   inventory and route records with generation 1 and generation 2. Their
   source-inventory envelope digests differ.
2. Compare the native module transport fingerprints and the ordinary
   witness-specific projection. Transport must differ; the semantic
   projection and actual native module witness digest must match.
3. With no admitted source proof, require the full ordinary environment
   fingerprint for both identities; no generation projection is permitted.
4. Change CPU codegen options, semantic route, immutable tree or commit.
   Require distinct semantic identity and a distinct witness as appropriate.
5. Remove or forge each of the seven authenticated acquisition values, add
   a duplicate generation field, and use a noncanonical generation.
   Require refusal, not fallback or cache hit.

The source loading owner first applies the cheap shared file-worker transport
role gate, using the already-computed unit-child flag. It retains this proof
only after authenticated preclosed selection and exact loaded source vector
correspondence; serial, link, and specialized-output routes do not construct
the proof. The live staged-flush state is only available at AOT, where the
same transport gate and the staged-flush check are applied again. A
strict subset retains no proof only after every loaded row is matched
uniquely against the authenticated selection by path, digest and length.
Changed, duplicate, replacement or extra rows are refused. AOT revalidates
any retained proof against live source owner vectors and exact live
environment values before witness construction.

The semantic witness and a separate module object scope are admitted only
for the staged ordinary file-worker object flush with its explicit HIR/MIR
queues and owner, without a link ledger or specialized output. The actual
scope key frames the projected environment, producer, symbol mode and target
profile; object lookup, publication, ownership marker and clean operation use
that same root. Other routes retain the full transport scope and witness.
The parent link consumes validated ledger object paths, not a recomputed
module scope. Whole-build transport, dynlib, and explicit post-MIR modes
remain separate.

Additional executable fixtures:
- `test/02_integration/compiler/native_entry_closure_receipt_io_spec.spl`:
  publishes and opens an actual receipt, admits the exact vector, permits
  only a verified strict subset to return no proof, rejects forged/extra rows.
- `test/01_unit/compiler/driver/pure_simple_perf_and_link_staging_spec.spl`:
  proves the route gate rejects link, archive, missing owners or queues,
  non-file-worker and non-flushing routes; checks actual scope identity
  stability for the same semantic projection and change for new codegen,
  symbol or profile identity.

## Qualification limitation

The added SSpec scenario has not been executed against a rebuilt producer.
A controlled native comparison must confirm the ordinary source proof is
admitted on the file-worker path and the trace
`native-ordinary-scv-module-env-v1` shows distinct transport but equal
projected digests for identical source across generations, and
`native-ordinary-scv-module-scope-v1` shows the same object namespace. Actual verified
object admission and executable output are required; the unit contract is
not native cache hit evidence.
