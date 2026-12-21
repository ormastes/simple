# Pure-Simple NVMe host/device emulator (custom-typed, ONFI NAND, Lean4-verified)

A pure-Simple NVMe SSD **emulator** split into a **host interface** and a **device
interface** that exchange data only across a **settable memcpy/DMA seam**, backed by
an **ONFI** NAND model (RAM-backed) and a compact FTL, with the core invariants
**proven in Lean4**. No C anywhere. Gate: `bin/simple run` (not `check`).

```
 HOST INTERFACE            SEAM (RAM-backed shared mem)          DEVICE INTERFACE
 host_write/read  --host memcpy-->  SharedMem  <--dev memcpy--   dev_step
 host_fetch_data                  (data buffers)                 FTL -> ONFI NandArray
        \____________________ NvmeEmu owns shared + ftl + nand + both ports ____________/
```

## Geometry
2 channels × 2 banks × 2 planes × 2 blocks × 8 pages = **128 physical pages**, 96
surfaced LBAs, 4 i64 words/page. `ppn = ((((ch*2+bank)*2+plane)*2+block)*8+page)`.

## Modules
| file | role |
|------|------|
| `nvme_ct.spl` | locked interface: domain **units** (`unit Name: i64`) (Lba/Ppn/Ch/Bank/Plane/Block/Page/Cid/Qid/Addr), geometry, address codec, Command/Completion |
| `nand_onfi.spl` | `NandArray` — ONFI command/address/data handshake per channel, RAM-backed media, OOB, bad-block + fault injection |
| `nvme_shared.spl` | `SharedMem` — the RAM-backed DMA region (owned-field store/load) |
| `nvme_memcpy.spl` | `Dma` — the **settable** memcpy seam (`set_copy`, default + fault-injecting copies) |
| `ftl_emu.spl` | compact L2P FTL over the NAND (log append; no GC — minimal by design) |
| `nvme_host.spl` / `nvme_device.spl` | `HostPort`/`DevPort` + the `NvmeEmu` owner struct: host & device interfaces |
| `nvme_cq_guard.spl` | The signed comparison used by `NvmeEmu.host_reap` |
| `nvme_emu_main.spl` | end-to-end demo + the memcpy-seam fault-injection proof |
| `proofs/*.lean` | Lean4: `Addr` (bijection/bounds), `Memcpy` (length safety), `Queue` (append-only queues), `Resource` (region disjointness, use-after-free) |

## Run
```bash
bin/simple run examples/09_embedded/simpleos_nvme_fw/emu/nvme_emu_main.spl   # -> EMU E2E PASS
# self-tests: nand_array_selftest + shared_memcpy_selftest + ftl_selftest + nvme_device_selftest
export PATH="$HOME/.elan/bin:$PATH"
for f in Addr Memcpy Queue Resource; do lean examples/09_embedded/simpleos_nvme_fw/emu/proofs/$f.lean; done  # exit 0, no sorry
```

## "Highly custom typed" — honest scope
Domain **newtypes** are used pervasively in signatures/records. On this compiler they
are **not enforced** (a `Ppn` is accepted where an `Lba` is expected) and arithmetic
erases the wrapper — see `doc/08_tracking/bug/newtype_run_path_and_enforcement_gaps_2026-06-29.md`.
So the types document intent; the seam carries data only via the settable memcpy on
*both* sides — proven by injecting a faulting memcpy on each side and observing the
corrupted byte.

## Lean 4 verification scope
The standalone `proofs/*.lean` files model the algorithms by hand. They do
not establish correspondence to the executed bytes. The separate check below
connects the production CQ comparison to one of these models through the
typed source exporter.

| proof | property | corresponds to (Simple) |
|-------|----------|--------------------------|
| `Addr.lean` | PPA↔ppn is a bijection onto [0,128) | `nvme_ct.ppa_to_ppn` + `ppn_channel/bank/plane/block/page` (same formula) |
| `Memcpy.lean` | a transfer never touches an index outside the region | `nvme_shared.SharedMem.store/load` — now **bounds-checks every index** against `[0,SHARED_WORDS)` |
| `Queue.lean` | A successful CQ post preserves equal column lengths. The CID guard bounds all three reads and the next head. The signed cursor lemma proves that incrementing a head below an i64 count cannot wrap. | `nvme_device.spl` initialization, `post`, `host_reap`. Append correctness assumes successful pushes with representable lengths. The SQ uses only the single-count lemmas. |
| `Resource.lean` | (a) FTL allocator hands out valid, never-reused pages; (b) distinct PRP buffers don't overlap | (a) `ftl_emu.Ftl.write` cursor allocator; (b) `nvme_shared` regions / distinct PRPs in `nvme_emu_main` |

Run: `for f in Addr Memcpy Queue Resource; do lean proofs/$f.lean; done` → each exits 0, no `sorry`.

### Checking the production CQ guard

From a clean checkout of the admitted candidate, use a qualified self-hosted
Simple CLI that supports signed MIR comparisons, Git, Lean 4.33.0 installed
through elan, `realpath`, and `sha256sum`.

```sh
CQ_SOURCE_COMMIT="$source_commit" SIMPLE_BIN="$candidate_cli" \
  SIMPLE_BIN_SHA256="$candidate_cli_sha256" \
  sh examples/09_embedded/simpleos_nvme_fw/emu/proofs/check-cq-source-model.shs
```

Run from a checkout whose Lean backend supports signed MIR comparisons.
Use the candidate revision and CLI digest from the admission evidence. Use an
isolated checkout with verified imports, no local source overlays, and no
Git index flags that hide tracked changes. The harness checks Git-reported
changes and verifies the guard, caller, model, worker and harness as raw Git blobs.
The caller check requires `NvmeEmu.host_reap` to call the imported guard with
the old head and CID column length, return immediately when drained, read all
three columns at the old head, and advance it by one. This structural check
expects single-line imports, no module export declarations, and the explicit
`nvme_cq_guard` binding. Add
`--preflight` to check those inputs and the CLI digest without running the
CLI or Lean. For the source-only check, run from the candidate checkout
with its exact commit.

```sh
CQ_SOURCE_COMMIT="$source_commit" \
  sh examples/09_embedded/simpleos_nvme_fw/emu/proofs/check-cq-source-model.shs --caller-contract
```

The harness pins `SIMPLE_LIB=src` and the resolved executable and
runs the production `gen-lean source-model` worker
(`src/app/gen_lean/source_model_v1.spl`) directly. This bypasses the public
dispatcher's fixed child path and mixed diagnostic stream. The manifest
records the absolute CLI path, CLI digest and worker source digest.
The worker alone receives `SIMPLE_NATIVE_BUILD_NO_MANGLE=1` so its single
MIR function keeps the declared name without a path prefix.

Each run exports the same self-contained module imported by `host_reap` for
the model target `x86_64-unknown-linux-gnu`. This does not qualify the host OS.
The script checks the source digest, target, path-derived namespace, single
function signature and exact signed postcondition. A fresh `build/nvme-cq.*`
directory retains the raw export, Lean version and log, proof root, check, and
SHA-256 manifests. The SDN receipt records the revision, CLI, model, Lean
executable, export, checked input and Lean result. That receipt covers the
scalar guard and the signed increment under its ready branch. The check
normalizes CRLF and omits the unused `Mathlib.Data.Int.Basic` and
`Mathlib.Data.Array.Basic` imports.

The `@verify` guard declares `out(drained): drained == (head >= count)` and
names `cqGuardSpec` with `proof uses`. The script inserts that handwritten
proof after the emitted definition, preserving the generated
`nvme_cq_drained_spec` theorem. Lean must check that the definition reduces
to the signed comparison for every pair of 64-bit inputs. The final proof
uses the generated theorem to apply `CQ.reap_safe` to the false branch under
the handwritten model's assumptions. It also uses the signed guard theorem to
prove that `cq_head + 1` stays representable and at most the count.

Running `Queue.lean` alone checks only the handwritten model. A successful
source check covers the scalar comparison and its cursor arithmetic. The
caller check verifies source structure. The caller's lowering, array operations
and writer coverage remain outside the proof. Runtime acceptance still requires
the self-hosted emulator test above.
