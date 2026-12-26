# Compiled libraries and a shared interpreter and JIT cache for Simple

> **Repo Baseline Note:** Saved from the 26 December 2026 design proposal authored against `release/1.0.0` at `cc07a827c07e530db73dcbf2239ae27eb9a07f51`; refreshed audit baseline on `origin/release/1.0.0` is `5e35b028e59348d98a967664c0fe81a711300a71`. Companion Carbon parallel plan: [jit_and_cache_carbon_plan_2026-12-26.md](../03_plan/release/1.0.0/jit_and_cache_carbon_plan_2026-12-26.md).

**Design proposal · 26 December 2026 · [ormastes/simple, release/1.0.0 at cc07a827c0](https://github.com/ormastes/simple/commit/cc07a827c07e530db73dcbf2239ae27eb9a07f51)**

[Runtime comparison](#2-how-other-runtimes-reuse-work) · [Simple audit](#3-what-simple-has-and-what-remains) · [Architecture](#4-shared-architecture) · [Cross-directory reuse](#5-same-script-different-paths) · [SCV](#6-when-can-scv-skip-hashing) · [SPM](#7-deploy-compiled-libraries-through-spm) · [JIT](#8-interpreter-and-persistent-jit-execution) · [Implementation](#10-implementation-sequence) · [Tests](#11-tests-and-release-gates)

## 1. What should happen when a script runs twice?

Ship compiled library packages. Let the interpreter, compiler, and JIT use the same source identities, dependency checks, artifact store, and loader. Give each engine the representation it can actually execute. A second process running an unchanged script should spend its time loading and running the program.

Suppose a developer runs `/work/a/report.spl`, copies the tree to `/tmp/b`, deletes the first tree and runs the copy. The second run should find the first run’s work even with an empty project cache. It must report errors against `/tmp/b`, use that invocation’s arguments, and see that directory’s files. If a sibling import now resolves to different code, the script’s parsed form can still be reused. The old executable must be rejected.

| Request | Proposed behavior | Evidence of success |
|---|---|---|
| Install a library | SPM selects a verified compiled package for the target and runtime. Source and debug files are separate options. | A clean installation imports and calls library code with no library `.spl` files present. |
| Rerun a script from another directory | Find candidates by source content, then replay the dependencies and resolution decisions against the new location. | Zero parsing and lowering on a complete interpreter hit. Zero native code generation on an executable hit. |
| Use an SCV hash saved earlier | Reuse the strong digest when a trusted owner proves the exact immutable bytes are still selected. Hash ordinary mutable files once when that proof is absent. | For a pinned snapshot hit, zero source bytes hashed again. For a loose copy, one read can still avoid compilation. |
| Reuse JIT work after process exit | Restore verified relocatable code, bind fresh process state and publish a new callable generation. | A fresh process executes the cached function with the code generator disabled. |

**First milestone.** Demonstrate one source-free library, one movable script and one cached native function on Linux x86-64. Require real execution receipts before enabling defaults. The release branch is the audit baseline. Land behavior changes behind an opt-in on the next development line, consistent with the [release decision on the SMF reader](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/doc/08_tracking/bug/db/smf_interpret_cache_never_admits_default_writer_rows_2026-12-12.sdn#L15-L16).

## 2. How other runtimes reuse work

There are three separate savings to measure. A cached frontend skips parsing or lowering. A cached profile helps choose what to optimize. A cached native object can skip machine-code generation. Only the last of these proves native reuse.

| Runtime | What survives a process restart | Decision for Simple |
|---|---|---|
| [CPython, PEP 552](https://peps.python.org/pep-0552/) | Hash-based bytecode can be checked against source or kept current by an external package manager. | Make the owner of freshness explicit. A mutable editor buffer and a sealed installation need different checks. |
| [V8](https://v8.dev/blog/improved-code-caching) and [Node.js](https://nodejs.org/api/module.html#module-compile-cache) | V8 can serialize compilation data, including lazily compiled functions reached during execution. Node’s portable cache can survive moves that preserve relative layout. | Save the interpreter’s reusable representation *(tail of Section 2 and opening of Section 3 were clipped in the pasted source; see note below)*. |

> **Paste-seam note:** Rows 32–34 of the pasted proposal contained a partial splice from Section 3 (duplicating lines 36–38 and splicing the `package_image_v1.spl` row into `SCV`). Duplicate rows were removed and the preserved Section 3 content appears below.

## 3. What Simple has and what remains

| Area | Current state at `cc07a827c0` | Required change |
|---|---|---|
| Compiled package image *(partial)* | [package_image_v1.spl](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/smf/package_image_v1.spl#L6-L37) already models exports, types, generics, MIR, objects and initialization. [Runtime and standard package sets](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/smf/runtime_std_package_set.spl#L37-L74) have separate identities. | Encode all required public semantics in typed sections. Remove the installed consumer’s dependence on interface scripts. |
| Interpreter package loading | [Interpreter facade](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/95.interp/load_facade/interpreter_load_facade_v1.spl#L78-L146) checks identity, opens an archive, reads selected sections, closes it and returns names and a receipt. [Loader adapter](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/99.loader/runtime/package_image_entrypoint.spl#L30-L45) admits metadata. | Retain usable decoded sections or their pins, create import bindings and run real code. Metadata acceptance alone demonstrates none of these. |
| Script policy and builders | [Defaults](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/config/script_compile.sdn#L1-L8) request packing, background work, two observed runs and two workers. [Builder](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/nogc_sync_mut/script_cache/bg_cache_builder.spl#L615-L665) handles thresholds and work in progress. [Packed builder](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/nogc_sync_mut/script_cache/packed_lib_builder.spl#L120-L145) supports member reuse and package digests. | Route actual commands through one policy. [Member reuse](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/nogc_sync_mut/script_cache/packed_lib_builder.spl#L319-L334) checks a name, source digest and magic. Add target, ABI, dependency, producer and payload checks before accepting members. |
| Cache identity and storage | [Action schema](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/schema/cache_protocol.sdn#L170-L213), [workspace and user tiers](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/tier_router/tier_router.spl#L1-L19), [verified pinned reads](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/cas/verified_cas_store.spl#L323-L348) and [semantic manager](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/semantic_cache_manager_v1.spl#L1-L5) exist. [This router’s publish path](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/tier_router/tier_router.spl#L156-L178) writes L1. | Provide an explicit verified user-tier publication route. An L2 search cannot find an artifact that remained in another workspace’s L1. |
| SCV | [File store](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/scv/store.spl#L61-L82) computes `sha256_…` content IDs. [Hash facade](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/scv/hash_v1.spl#L36-L76) offers fast and durable algorithms. [Native object keys](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/native_object_source_key_v1.spl#L1-L14) already remove SCV snapshot revision roots. | Project the same facts to scripts and JIT. [Source lookup](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/scv/source_witness_v1.spl#L59-L77) and [semantic validation](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/scv_semantic_validation_v1.spl#L115-L144) can still hash bytes. Introduce a checked immutable digest reference. |
| Interpreter and CLI | [Session cache](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/10.frontend/core/interpreter/load_session_cache.spl#L91-L147) tracks module and path decisions. [SMF lookup](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/driver_api_interpret.spl#L104-L142) opens `build/smf/manifest.sdn` and [selects by source path](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/watcher/smf_manifest.spl#L207-L211). [Standalone runs](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/app/cli/standalone_run.spl#L98-L122) clear SCV state and normally call the argument-aware interpreter. | Add a cheap content lookup for loose files. Preserve the standalone boundary and [argument and mode restrictions](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/driver_api_interpret.spl#L48-L99). |
| JIT | The [core interpreter](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/10.frontend/core/interpreter/jit.spl#L1-L40) tracks live functions and failures in memory. The [tiered manager](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/95.interp/execution/tiered_jit_manager.spl#L626-L675) compiles source and records a witness. The [loader instantiator](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/99.loader/loader/jit_instantiator.spl#L155-L189) holds bytes and addresses in a process. [Explicit JIT](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/app/io/strict_jit_run.spl#L38-L57) has its own entry contract. | I found no verified disk-to-callable restart path in these routes. Cover the CLI, tiered promotion and generic specialization separately. |
| Writable cache and executable entry | [Tracking record for TODO 1213](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/doc/08_tracking/bug/db/smf_interpret_cache_never_admits_default_writer_rows_2026-12-12.sdn#L6-L16) reports a missing shipped writer caller. [Admission test](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/test/01_unit/compiler/80.driver/rb_load_cached_admission_spec.spl#L72-L105) explicitly uses a stub. | A normal supported command must publish the artifact, and an independent process must execute it. Test both events. |

### The first native blocker

The [Cranelift SMF route](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/70.backend/backend/static_backend_cranelift_jit_lane.spl#L56-L64) delegates to [`CodegenPipeline.load_smf_and_execute`](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/70.backend/codegen.spl#L766-L785). At this revision the method reads metadata and every exit is an error. It deliberately declines to treat a generic candidate or section offset zero as a callable `main`. [The interpreter](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/driver_api_interpret.spl#L188-L211) can then run the source. A correct printed answer may therefore conceal a failed cache execution.

Preserve that rejection for old images. Add an executable entry descriptor and prove a real invocation first. Enabling a background writer on its own would create extra files and still leave the application interpreting source. This finding is specific to the inspected hosted route. It says nothing about successful execution through another backend or the SimpleOS kernel loader.

## 4. Shared architecture

Use one cache contract with engine-specific readers below it. Keep the policy in pure Simple and keep filesystem, SCV, SPM and code-generation handles in their existing owners. The hot path stays an in-process dispatch table. The disk path runs on module load or promotion, never at every function call.

```mermaid
flowchart TD
    A["Run, build, import or promote"] --> B["Resolve package or source"]
    B --> C{"Installed package?"}
    C -->|Yes| D["Verify pinned package and variant"]
    C -->|No| E["Get verified source digest"]
    E --> F["Find candidate manifests"]
    F --> G["Replay recorded inputs in current root"]
    G --> H{"Exact compatible action?"}
    H -->|Yes| I["Pin and verify artifact"]
    D --> I
    H -->|No| J["Interpret or compile once"]
    J --> K["Publish immutable outputs"]
    K --> I
    I --> L{"Required representation"}
    L --> M["Restore interpreter unit"]
    L --> N["Link native object"]
    L --> O["Bind library exports"]
    M --> P["Initialize fresh runtime state and run"]
    N --> P
    O --> P
```

The diagram shows successful reuse and publication. A first interpreted run can execute directly while an eligible background worker builds a native variant. A failed installed-package verification stops that import. An optional local cache failure may fall back before program entry.

### Ownership and proposed interfaces

| Existing owner | Add or change | Boundary |
|---|---|---|
| `src/compiler/00.common/cache_contract` and the common script policy | Typed `SourceIdentity`, `ResolutionWitness`, `ExecutionRequest`, `ArtifactKind` and rejection reasons. Generate canonical encoders and vectors with the existing protocol. | Pure values and validation. No directory access, process management or compiler imports. |
| `80.driver/scv`, source authority and BuildRunner | Return a verified digest and pinned generation or a single stable buffer. Memoize per generation and file. | SCV establishes source facts. It cannot mark an executable safe to call. |
| `80.driver/cache` | A proposed `ExecutionCache` adapter over existing tier routing, action index, read sets, verified CAS, pins and GC. | One lookup, one publication protocol and one set of diagnostics. The CAS is the content-addressed store. |
| `10.frontend`, `95.interp` and CLI | Decode immutable syntax or interpreter units, rebind origins, create a new execution context and request promotion through the adapter. | Use a small injected interface at the driver boundary. Avoid a frontend dependency on the full driver or native backend. |
| `70.backend` and `99.loader` | Emit and admit relocatable objects. Resolve symbols, verify entry ABI and manage executable memory and retirement. | Only the loader creates a live callable. A successful lookup yields a pinned candidate. |
| SPM and release scripts | Produce, authenticate, install and roll back immutable compiled package generations. | Installed packages survive cache eviction. An install is never dependent on an outstanding background build. |

The following signatures are design pseudocode. Use the existing Simple result and ownership conventions in the implementation.

```text
identify(input, source_owner)             -> Result<SourceIdentity, InputError>
probe(identity, request, roots)           -> Hit<PinnedArtifact> | Miss<Reason> | Denied<Reason>
join_or_start(action, frozen_inputs)       -> Ready | Producer | Pending | Bypass
publish(producer, verified_outputs)       -> Result<PublishedManifest, PublishError>
prepare(artifact, bindings, entry_abi)     -> Result<PreparedEntry, BeforeEntryError>
invoke(entry, invocation)                 -> ProgramOutcome
```

The session asks for a representation and supplies a source or package capability. The adapter returns an opaque, borrowed view of immutable bytes with a checked lifetime. Keep the common call surface usable from nogc code. Batch dependency checks and use dense function slots for the in-process dispatch table.

A hit owns a pin until decoding finishes or the live mapping retires. `Denied` covers a required package or forbidden execution mode and cannot silently select a weaker provider. `ProgramOutcome` includes the program’s own error or exit code. Never rerun the source after initialization or user entry has begun.

### Independent cache layers

| Layer | Durable payload | What a hit can skip |
|---|---|---|
| Process dispatch | None. Keep a slot, generation and validated target address in memory. | Disk access and repeated lookup on hot calls. |
| Parse | Versioned origin-independent syntax with relative byte spans. Start with [FileAstV1](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/10.frontend/cache_artifact/file_ast_builder.spl#L1-L12) and verify it can reconstruct all needed nodes. | Lexing and parsing even when imports differ. |
| Interpreter | Immutable predecoded evaluation units, constants, symbol references, import slots, source-map offsets and initialization recipe. | Parsing, name resolution work already proven by replay and lowering. No execution result is cached. |
| Semantic IR | Admitted typed HIR or MIR and its read set. | Reanalysis or lowering by a compatible compiler or JIT. |
| Native | Relocatable function, group or script object plus typed entry and relocation metadata. | Code generation. Mapping, symbol binding and call validation still happen. |
| Profile | Bounded call and backedge counts, observed type shapes, build and collection epoch. | Some warm-up and scheduling decisions. A profile hit counts separately. |

Do not infer evaluator support from a format name. If the frozen AST lacks a node payload, amend its codec and round-trip tests first. If a script cannot round-trip through the interpreter unit, reuse only the proven lower layers. [JIR v1](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/common/exec_contract/jir_v1.spl#L3-L14) is a narrow provider format. Use it only for its supported semantics.

## 5. Same script, different paths

### Find the right dependency graph without parsing again

An exact action key needs dependency information that is expensive to rediscover. Add a small, rebuildable **candidate index** to the user tier. This solves the first-lookup problem when a new checkout has no local path history.

1. Obtain the digest of the exact source bytes. Compute a candidate key from source digest, language and parser profile, entry role, trust domain and requested representation. It contains no absolute path.
2. Search the session, workspace and per-user indexes. A candidate row references an immutable manifest containing the previous ordered resolution probes, import roles, names, compile-time reads and artifact descriptors. Bound the search, initially to eight recent variants per candidate key.
3. Replay each manifest against the new roots. Recheck missing higher-priority candidates, selected modules, directory membership, lockfile selections, generated inputs and observed environment values. Use cached package metadata or SCV facts for this work. A manifest may describe inputs only within the current request’s allowed roots.
4. Recompute the exact action and compare the complete digest. Open the selected artifact through the trusted store, verify its payload and format, then hand it to the proper consumer. Keep local path-to-action mappings as disposable hints.
5. If every candidate fails, reuse any compatible parse entry, resolve normally, record the actual reads and publish a new manifest. An unsupported or untracked compile-time read disables reuse for the affected layer. Bound recursion and group cyclic imports as a strongly connected component.

### Identity construction

The following is schematic. `H` is SHA-256 over the project’s canonical typed, length-prefixed encoding with a versioned domain tag. `source` uses the exact raw bytes so it can match SCV’s established ID directly.

```text
source      = SHA256(raw_bytes)
parse       = H("simple/parse/v1", source, language, parser_build, syntax_options)
semantic    = ActionDigest(existing_protocol, current_resolver_witness, actual_reads)
interpreter = H("simple/eval/v1", semantic, evaluator_schema, execution_semantics)
native      = H("simple/native/v1", semantic, code_unit, codegen_profile, entry_abi)
jit         = H("simple/jit/v1", native, function_id, specialization, tier, guards)
payload     = SHA256(exact_stored_payload_bytes)
```

Implement these projections through the existing action protocol, preserving its frozen fields and result kinds. If a kind is missing, add a versioned extension and update the model, readers, schema digest and golden vectors together. The payload digest verifies bytes. It cannot replace the action identity or authorize a producer. Keep the verified CAS envelope digest as a separate field where its encoding differs from the raw payload.

| Identity input | Rule |
|---|---|
| Source origin | Standalone entry gets a virtual origin such as `entry://main`. Imported modules use logical package ID and module name. Keep current filenames in a per-run origin map. Keep the name in the key if it changes module semantics. |
| Resolver | Preserve probe order, including absence. Use ordered logical root roles and outcomes. Canonically sort actual sets only. Include directory defaults, feature flags, case policy, symlink semantics and effective namespace. |
| Dependencies | Initially bind full digests of consumed dependencies. Later narrow to verified interface, body, layout or macro facts. Whole-program code must cover every embedded implementation. A dynamic call may reuse its caller after an ABI-compatible library fix, then bind the new library. |
| Compile-time behavior | Track macros and their inputs, selected aspects and weave order, DI bindings, constants, generated files, embedded resources, compiler plugins and declared environment reads. Record a digest of sensitive values only in a permitted private domain. Disable sharing on undeclared effects. |
| Producer and mode | Include compiler and loaded backend closure, relevant self-hosted compiler source, schema, runtime and standard library variant, GC, sync/async, checked semantics, optimization, debugging, coverage, Spy, assertion and replay settings that affect output. |
| Invocation only | Argument values, current directory, runtime file reads, handles, mutable globals and environment are supplied on each call. Key the calling convention. A value observed at compile time moves into the read set. |

Do not treat the [textual interface extractor](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/action_key.spl#L197-L217) as complete. It documents missing field layouts. A new dependency fact may narrow invalidation only after comparison with clean builds. Reverse references and `.rr` summaries accelerate invalidation. Correctness comes from current forward reads.

### Key conformance vectors

Run the same vectors through each consumer. Let `S` be the digest of the script bytes, `P` its parser profile, `R` its ordered resolver outcomes and `D` the selected dependency facts. Use a constant producer, target and ABI for this test.

| Vector | Input | Required invariant |
|---|---|---|
| A | Original root, `S P R D` | Establish baseline parse, semantic and executable digests. |
| B | New root, `S P R D` | All three equal A. Diagnostic origin differs. |
| C | New root, `S P R2 D2` | Parse equals A. Semantic and executable digests differ. |
| D | New root, `S P R D`, changed JIT type argument | Same script semantics. The specialization key changes. |
| E | Original root, same action as A, modified native payload | Action lookup finds the candidate. Payload validation refuses it. |

### Worked cases

| Change from the first run | Parse reuse | Interpreter or native reuse |
|---|---|---|
| Copy `a/report.spl` to `b/report.spl`, identical imports and effective settings | Yes | Yes. The new process rebinds paths, arguments and globals. |
| Rename an independent entry, no observable compile-time filename | Yes | Yes. Diagnostics and runtime file queries see the new name. |
| New `b/util.spl` shadows the package previously imported as `util` | Yes | Miss. The earlier negative probe changed. |
| A macro embeds the absolute build directory | Yes if syntax is unaffected | Miss unless the path has a proven equivalent logical remap. |
| An unused file changes the SCV revision | Yes | Revalidate the recorded read set against the new snapshot. Reuse if unchanged. |
| Same bytes, different CPU or runtime ABI | Yes if frontend profile matches | Reuse compatible interpreter data only. Select a matching native variant or rebuild it. |
| Same filename, length and timestamp, edited bytes | No for changed input | Miss for every consumer of the changed material. |

## 6. When can SCV skip hashing?

**Yes, Simple can load a saved hash.** The fast path needs evidence that the running process has selected the same immutable bytes. A stored digest for an ordinary filename alone cannot supply that evidence.

| Input presented to Simple | May skip source hashing? | Required action |
|---|---|---|
| SCV object in an already verified, pinned immutable generation | Yes | Verify the identity and lifetime of the selected generation and object, then read its strong digest from the trusted inventory. |
| Fresh process with a saved SCV inventory | Conditional | Reacquire authority from the SCV owner. Verify the inventory root, generation, coverage and object binding. If immutability or the binding cannot be proven, hash the selected bytes. |
| Installed compiled package | Yes for source | Verify the package manifest and payload under install and load policy. No source is required. |
| Mutable checkout, copied file, network mount or dirty overlay | Normally no | Open once, take a stable buffer, hash it once and feed that same buffer to the frontend on a miss. Uncertain filesystems always take this route. |
| Unsaved editor buffer, stdin or generated source | Only within an immutable buffer generation | Use its own digest and virtual origin. Capture resolver scope. Never inherit the disk file’s ID. |
| Timestamp, size, fast hash or event history alone | No | Use it to find candidates or stale entries. Recheck bytes if exact ownership is unavailable. |

### Implementation

1. Keep `scv_content_id_for_u8` as the initial raw-byte authority. Convert an SCV `sha256_` prefix to a typed digest only after validating its algorithm, length, domain and encoding. A tree ID, structural hash, chunk ID and semantic hash are different subjects.
2. Add an opaque `VerifiedSourceRef` issued by the existing owner. Bind owner instance, trust domain, namespace, object ID, content digest, byte count, kind, path policy, inventory root, generation and pin lifetime. Persist only durable facts. Reacquire the live pin after restart. Treat producer-supplied strings and environment variables as hints.
3. Give [source witness lookup](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/scv/source_witness_v1.spl#L59-L82) and [semantic verification](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/scv_semantic_validation_v1.spl#L115-L161) the same verified reference. Validate it once per generation and share the result with interpreter, compiler, JIT and build workers. Preserve separate resolution, semantic and artifact checks. Never manufacture an SCV receipt for a standalone script.
4. Use XXH3-128 only if a measured candidate lookup benefits. Avoid a whole-file fast-hash pass followed by a whole-file strong-hash pass. SCV already has a [one-read file buffer](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/scv/file_buffer.spl#L1-L14). For full scans use the existing fast SHA-256 implementation. Accept BLAKE3-256 only in its own typed namespace or through [verified aliases](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/scv/hash_v1.spl#L50-L65) for the same bytes.
5. For mutable sources, hold the same handle while reading. Check file identity, size and available high-resolution change metadata around the read. Retry on instability, then bypass publication on continued churn. Before publishing a background result, confirm its read set still describes its frozen inputs. Never update a changed path’s current pointer with an earlier result.
6. On watcher overflow, root replacement, generation change, checkout swap or uncertain coverage, invalidate hints and reacquire evidence. Keep a strict rehash mode for CI and sampled comparison. [The current stamp helper](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/file_stamp.spl#L1-L17) documents its same-second blind spot. A changed digest under a supposedly immutable pin disables that fast path and triggers a diagnostic.

Measure source bytes read, source bytes hashed, digest references reused, semantic probes and native payload bytes verified separately. A warm run can legitimately read executable bytes while reading zero source bytes.

## 7. Deploy compiled libraries through SPM

### Package contents

Extend the existing `simple-libs` transport and `lib-manifest.sdn` with a proposed `simple-libs-bundle/2` profile. Reuse `PackageImageV1` and its section readers when their representation suffices. Introduce a versioned typed section only where a consumer needs missing information. Avoid creating another package manager or archive container.

| Payload | Consumer and purpose |
|---|---|
| Manifest and module index | SPM resolves package ID, version, dependency lock, variants, producer, public ABI, required runtime, support policy, artifact digests and provenance. Paths inside the bundle are relative. |
| Typed interface | Compiler, interpreter and IDE read exported symbols, types, layouts, effects, contracts, traits, re-exports and documentation indexes without parsing the library. |
| Executable library | Use a grouped shared library on qualified hosted targets, a static archive for static links, or a qualified indexed `.lsm` with compiled `.smf` members for supported loaders. Ship only variants supported by each target. |
| Interpreter and specialization data | Include verified predecoded units for interpreter-only operations and required typed generic, inline, default-method, constant, macro and AOP bodies. Keep private implementation details out unless a reachable consumer requires them. |
| Initialization and binding | Supply ordered initialization, per-instance state layout, import slots, symbolic relocations, required providers and safe finalization. |
| Optional files | Publish source, examples, full debug symbols and source maps separately. Keep required license and attribution files in the default package. |

For a hosted dynamic package, keep one authoritative native payload per library unit. Point the typed package index to that payload and its digest. Avoid bundling the same machine code again inside each module. A static SDK may ship separate linkable objects. A SimpleOS image selects its loader-compatible payload and requires its own execution receipt.

The package’s variant key covers target, object format, ABI, runtime family, GC and execution modes, relevant feature set and CPU baseline. An optional optimized slice can coexist with the baseline. A no-architecture package can contain portable compiled data only after proving its format is portable. A native library always has a target.

### Release and consumer flow

1. **Build once.** Start with `simple.runtime`, `simple.std` and one dependency-bearing library. Compute strongly connected components, build dependency-first, emit typed interfaces and compiled variants, then read every section through its production reader. Reuse the [existing package publication path](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/cold_hir_compiled_package_outputs_v1.spl#L397-L411). Keep the compiler’s bootstrap library pinned separately from the SDK selected for applications.
2. **Qualify without source.** Remove the checkout and every library `.spl`, including body-stripped interface files. Block network and compiler subprocesses for runtime-only tests. Call a real function, a transitive import and an initializer. Build a new consumer against the typed interface in an SDK test.
3. **Publish and install.** Update `package-libs-rc.shs`, SPM’s `tools_gh.spl` and `qualify-sdk-install.shs`. Select exact authenticated metadata, stage into a private generation, verify member bounds and digests, check runtime compatibility, then atomically switch the active generation. Bind the project lock to the selected package and variant. Retain the previous generation until all readers retire.
4. **Import on demand.** Resolve through the package index. Load only referenced sections. Interpreter calls use typed ABI adapters for native exports or compatible interpreter units. JIT binds the same exports. Static builds link the selected object closure. Initializers run once per defined module instance, including on cache hits.
5. **Handle generics explicitly.** Prebuild common specializations. With the SDK, instantiate an unseen type from its typed template once and cache the result by template, arguments, layout, effects and target. A compiler-free runtime needs a compatible prebuilt specialization or a verified generic evaluator. Otherwise report the missing capability before entry.
6. **Preserve intentional source workflows.** Keep source checkout development and explicit source installs available. New binary-only installs must report a missing variant, never silently download scripts. Old bundles remain accessible through the legacy provider during migration. Rebuild a source dependency once into the same compiled package format when the user has chosen a source build.

Installed artifacts are owned by SPM. Cache eviction can discard derived specializations and indexes without deleting installed packages. A corrupted required library calls for repair or rollback. There is no automatic execution of workspace source in its place.

## 8. Interpreter and persistent JIT execution

### Honor the requested mode

| Request | First choice | Miss or unsupported case |
|---|---|---|
| Automatic script run | Verified native entry if eligible, otherwise a predecoded interpreter unit. | Interpret once and retain the reusable unit from that work. Schedule extra native work only if policy admits it. |
| Explicit interpreter | Compatible interpreter unit, using normal library bindings allowed by this mode. | Parse and interpret. Never report native script execution as interpreter execution. |
| Explicit JIT | A qualified JIT-produced object through the selected provider, or fresh JIT compilation. | Preserve strict mode and its existing argument restrictions. Return a diagnostic if the provider or required entry is unavailable. |
| Native build or BuildRunner | Exact unit objects, package interfaces and compatible link products. | Rebuild only missed units and links. Do not turn a JIT object into an AOT input without an explicit compatibility contract. |
| Restricted web script | Validated sandbox representation under the existing `jir_smf` policy. | Remain sandboxed. No host native fallback. |

Start with the currently supported argument-free entry. Add a versioned invocation ABI carrying argument vector, script origin, working directory, I/O, host services, GC mode, error and exit-status conventions. Allocate globals, heap state, closures, import handles and initialization guards per runtime instance. Keep linked-library, feedback, publication-policy, debugger and capture exclusions until parity tests pass. A changed argument should change program output without changing a compatible cached action.

### Native artifact production

1. **Begin with one typed, noncapturing integer function.** Use a provider that can export its complete relocatable output. Simple has an [object-emission surface](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/70.backend/codegen.spl#L815-L832). Verify its payload for the chosen backend. Cranelift’s [JITModule](https://docs.rs/cranelift-jit/latest/cranelift_jit/struct.JITModule.html) emits live in-memory code while [ObjectModule](https://docs.rs/cranelift-object/latest/cranelift_object/struct.ObjectModule.html) emits object files. Do not assume a finalized JIT pointer can be serialized.
2. **Capture before final binding.** For cacheable functions, use one lowering and one object emission, then load that object for both the first execution and later hits. A provider that cannot export the required metadata keeps its in-process path and records `native_export_unsupported`. Avoid recompiling every function twice to populate the cache.
3. **Preserve the proof.** Extend the [current witness and promotion checks](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/95.interp/execution/jit_cache_witness_v1.spl#L98-L150) with semantic action digest, verified typed MIR identity, stable function ID, instantiated types and layouts, dependency assumptions, tier, provider build, optimization profile and guard schema. Validate evidence from the IR producer. A hard-coded proof enum or a profile alone cannot certify the body.
4. **Record the whole executable contract.** Include target triple, endianness, pointer width, CPU feature requirements, object and code model, symbol versions, runtime and foreign-call ABI, required host operations, stack maps, exception/unwind data, source maps, relocation records and entry descriptor. Require explicit absence markers where a facility is unused.
5. **Reject unsupported forms.** Persist neither process addresses nor live heap pointers, JIT handles, inline cache values, file descriptors or writable globals. Closures can share a code body only when an explicit environment layout accepts a freshly bound instance. Keep speculative optimized code in memory until guards, deoptimization and safepoints can be restored.

### From object to callable

A proposed `EntryDescriptorV1` names the entry role, exact symbol, section, offset, bounded extent, signature digest, calling convention, invocation ABI, initialization list and metadata roots. Require a real symbol-to-section mapping from the producer. An entry at offset zero is legal only when the descriptor independently proves it.

1. Find and verify the pinned candidate **before** initializing the code generator. A provider can offer a loader-only path. Respect explicit provider requirements. Verify exact ABI and initial CPU profile, then check the host actually supports every required feature.
2. Verify payload length, digest, section bounds, alignment, entry extent, relocation types and ranges, exports, imports and host permissions. Reject overlaps, overflow, incompatible metadata or unresolved strong symbols before any initializer runs. Use the same pinned bytes throughout validation and loading.
3. Map immutable sections read-only where possible. Apply relocations in private writable memory, bind per-process imports and register unwind, GC and debug metadata. Finalize executable pages with platform-appropriate write protection and instruction-cache synchronization. Admit only supported platform and signing policies.
4. Allocate a **new local generation**, publish its typed callable to the dispatch slot and hold the generation while calls are active. On hot reload, redirect new calls, drain existing frames, unregister metadata and release pins. Bound live generations and executable bytes. Avoid filesystem work and text hashing in the call loop.
5. Separate pre-entry failure from any failure after control may have reached application code, including module initializers and library constructors. Use a typed state instead of parsing diagnostic strings. In automatic mode only a proven pre-entry miss can retry a different execution path. Never repeat side effects.

### Three independent reuse paths

- **Whole script.** Look up the exact script closure before starting a compiler. A prebuilt script whose dependencies are statically folded must change when any embedded body changes. A prepared linked script may still pay relocation costs.
- **Hot function or generic.** Probe the specialization on promotion before `_ensure_jit` or a source compile. Use stable module, symbol and signature identities, never a bare function name. Key failed attempts by exact action and provider generation, expire transient failures, and clear them on edit or provider change.
- **Profile.** Persist bounded, decayed call and backedge counts only for stable identities. Ignore stale or malformed records. Scheduling data stays out of exact keys unless a selected optimization changes code generation, in which case record its effective plan. New input shapes must recheck guards and fall back to a proven baseline.

## 9. Publication, sharing and cleanup

**Storage policy.** Preserve the existing per-process table, workspace L1 and machine-local per-user L2. Put reusable artifacts for trusted local projects in L2, with small L1 references where pins allow. Keep the existing read-through copy path where required. A standalone file should run without a repository, a daemon or a writable working directory. Use the platform cache root selected by the existing router. Explicitly disable sharing if no safe user root exists.

**Authority.** A project-controlled index or adjacent sidecar can nominate an artifact. It cannot authorize native code. Accept only an authorized local producer operating in a private store or a verified, allowlisted package or CI publisher. Bind the complete action-to-payload mapping to that authority. Separate user, sandbox, project trust policy and producer namespaces. Check permissions and avoid following replaced links. Refuse execution in a writable foreign cache even when its self-reported hash matches.

**One producer per action.** Coordinate by full action digest, representation and trust scope. Merge in-flight requests in the existing scheduler or per-user coordinator. A winner rechecks the cache after claiming work. Interpreter clients may continue in the current process while one worker builds. Other strict clients wait within a deadline, then recheck. If shared coordination is unavailable, permit a safe local miss and record any duplicate work. Independent hosts may compile concurrently. A shared publisher must accept only one verified mapping per action.

**Publish last.** Write immutable payloads to private staging, validate, place them by digest and publish a complete result manifest. Atomically advance the action and candidate index only after all blobs are available. Identical concurrent output is success. Disagreement for the same action requires investigation and blocks that result. Use generation checks to reject a stale worker. Clean abandoned staging after owner death. A quota failure must not fail a program that can otherwise run.

**Memory and disk.** Reuse [reader pins and GC barriers](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/gc/reader_admission_gc_cycle_v1.spl#L1-L4) and [retention settings](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/gc/disk_cache_bound_v1.spl#L1-L15). Charge actual disk bytes including indexes, profile data and temporary files. Evict unpinned stale generations first, then cold specializations. The [verified CAS text path](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/compiler/80.driver/cache/cas/verified_cas_store.spl#L51-L55) has a 32 MiB canonical envelope limit. Add a registered, bounded binary object kind or verified chunk descriptors for larger objects. Do not hex-expand large native libraries into memory. Keep installed library files under SPM ownership.

**Background policy.** Save the interpreter representation produced by the first eligible run. The current [two-run or 50 ms threshold](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/common/script_host/script_compile_config.spl#L349-L360) applies to extra native work. Retain the two-worker default initially, charge CPU and memory to the scheduler and deduplicate across copies. Count an actual JIT compilation as a producer so a background job does not repeat it. Allow an explicit warm command for users who need native code on the next launch. Never run a user program twice to warm it.

## 10. Implementation sequence

Keep the 1.0.0 reader and existing legacy behavior intact until the replacement passes its own tests. The following work packages are proposed. The library and interpreter work can proceed independently after the shared contract is fixed.

| Priority and work | Depends on | Main change | Exit condition |
|---|---|---|---|
| P0 · W0 Baseline | — | Trace actual CLI, interpreter, JIT and loader routes. Add a test switch that fails on compilation. Capture current first-run and repeat measurements. | An admitted stub, a failed native load and a successful source fallback have distinct receipts. |
| P0 · W1 Shared contract | W0 | Add typed keys, candidate manifests, mode policy, verified source references, trusted L2 publication and structured failure reasons. Run shadow lookups alongside current execution. | Interpreter, JIT and BuildRunner agree on shared input vectors. Changed inputs and crossed trust domains are rejected. |
| P0 · W2 Executable proof | W1 | Emit a real relocatable object and descriptor. Implement verified binding for a single integer function, then a minimal script entry. | A second process calls both with compilation disabled. A fake offset or wrong ABI is refused before entry. |
| P1 · W3 Interpreter reuse | W1 | Connect ordinary and standalone CLI requests. Implement the syntax and interpreter codecs, origin rebinding, dependency replay and SCV digest reuse. | Run a moved tree after deleting its original. No parse or lowering on a complete hit. No SCV dependency for loose scripts. |
| P1 · W4 Compiled library pilot | W1 and a qualified library loader | Publish runtime, standard and representative external package variants. Add SPM generation switching, typed interface reads and real export calls. | A fresh installation passes source-free interpreter, JIT and native application tests. Rollback restores the previous generation. |
| P1 · W5 Persistent JIT | W2, W3 | Integrate cached objects with strict JIT and tiered promotion. Add a real writer through a supported command, then the scheduled worker. | Next launch calls the persisted object without codegen. Complete the shipped-writer and execution evidence for TODO 1213 on the branch where it is implemented. |
| P2 · W6 Scale | W4, W5 | Add specialization, hot-reload retirement, bounded profile reuse, general invocation ABI, verified binary mapping and host qualification. | Stress and parity gates pass per provider and platform. |
| P2 · W7 Default switch | W6 for each enabled target | Publish a package coverage inventory. Switch qualified targets to compiled installs and enable proven cache readers. Remove duplicate policy and obsolete writes after a rollback window. | Every advertised package and engine has a receipt. Unqualified combinations remain visibly unsupported or explicitly source-based. |

### Dependency and test coverage

| Work | Evidence required before merging |
|---|---|
| W0 and W1 | T04–T07 and T10 in shadow mode, plus canonical key vectors from the compiler, interpreter and BuildRunner. Verify the old reader cannot accept new kinds. |
| W2 and W5 | T08–T13 with the real backend. For the SMF tracker, require a shipped SMF writer, an admitted manifest and a callable SMF entry. A separate JIT object hit cannot close this issue. |
| W3 | T03–T07 and T15 with interpreter-only execution, then with an optional native provider. |
| W4 | T01, T02, T09 and T12 on installed packages, including upgrade and rollback. |
| W6 and W7 | All 15 tests on applicable paths plus the performance and resource gates below. Record unsupported paths explicitly. |

### First code changes worth reviewing together

- Replace duplicated string-based policy decisions in [the host builder](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/nogc_sync_mut/script_cache/bg_cache_builder.spl#L127-L143) with [the common typed resolver](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/common/script_host/script_compile_config.spl#L323-L347). Test every target kind and explicit format. Preserve the sandbox restriction at the final consumer as well.
- Keep [the existing six-input script key](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/common/script_host/script_compile_config.spl#L458-L472) for migration diagnostics only. Require the full versioned action and verified payload at [script lookup](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/src/lib/nogc_sync_mut/script_cache/bg_cache_builder.spl#L395-L434) and member reuse. Never upgrade a legacy entry by renaming it.
- Introduce the small lookup adapter at `driver_api_interpret.spl`, `standalone_run.spl` and `driver_api_compile_single.spl`. Make each use the same source and dependency service while preserving its execution intent.
- Extend the package facade with a retained reader and a separate callable loader. Keep metadata admission side-effect free. Update the [production entrypoint contract test](https://github.com/ormastes/simple/blob/cc07a827c07e530db73dcbf2239ae27eb9a07f51/test/01_unit/compiler/loader/interpreter_loader_production_entrypoint_contract_test.shs#L7-L26) alongside the new path.
- Use typed worker arguments and frozen inputs for production. Reuse scheduler cancellation, deadlines and budgets. Replace the builder’s assumption of a repository-local `bin/simple` and a shell for installed and cross-platform operation.

### Proposed controls and diagnostics

Reuse `config/script_compile.sdn` and existing flag precedence. These commands illustrate the proposed interface. Check for existing command names and extend their handlers before adding switches.

```sh
simple cache explain ./report.spl
simple cache warm ./report.spl --engine=jit
simple cache stats --json
simple cache verify --strict
simple run --cache=read-only ./report.spl
simple run --cache=off ./report.spl
```

`explain` reports the selected engine, search tiers, variant, missed fact and whether source was rehashed. It must not execute the script, macros or library initializers. `warm` prepares supported artifacts without running program entry. Report training-dependent specializations as pending. `read-only` permits misses and a normal execution path without writes. A separate test-only no-compilation guard makes a hidden rebuild fail. `off` bypasses disposable cache data while preserving the installed package set.

This example shows the proposed receipt for a strict native restart test. The values are illustrative.

```json
{
  "requested": "jit",
  "actual": "jit",
  "artifact": "relocatable_function",
  "tier": "user",
  "source_authority": "pinned_scv",
  "source_bytes_hashed": 0,
  "dependency_replay": "matched",
  "payload_verified": true,
  "parser_calls": 0,
  "lowering_calls": 0,
  "codegen_calls": 0,
  "entry_calls": 1,
  "entry_returned": true,
  "fallback": false
}
```

Record action and payload IDs, producer, runtime, target, cache miss reason, actual provider, bytes mapped, worker starts and elapsed times separately. Count work in child processes too. Suppress private paths and sensitive inputs in shared telemetry.

## 11. Tests and release gates

Add SSpec cases in the existing compiler cache, interpreter, loader, SCV, script cache and SPM suites. For end-to-end cases use the packaged CLI and runtime in fresh processes. A helper-only assertion cannot satisfy an execution gate.

| ID | Experiment | Required result |
|---|---|---|
| T01 | Install from a local bundle, upgrade and roll back. Execute each generation without checkout, library sources, interface scripts, compiler subprocesses or network. | Library call, transitive call, initializer and output match the selected generation. Rollback restores the prior digest. Zero library source opens. |
| T02 | Compile an SDK consumer with a new generic type. Repeat from a different project. | First build specializes once. Second reuses the specialization. Missing template gives a precise error. |
| T03 | Warm A, copy to B, delete A and its L1. Rerun under the same user with a fresh process and no compiler. | Complete hit from L2, zero rebuilds. Output, stack location and current directory refer to B. |
| T04 | Change imports, add an earlier shadow, change a symlink target or remove an optional module. | Only valid layers are reused. Results match clean execution. |
| T05 | Change a private body, public layout, re-export, inline constant, generic body, macro input, aspect or compile-time environment. | Initial conservative misses are allowed. No stale consumer. Narrowing requires an exact list of affected consumers. |
| T06 | Reuse a pinned SCV generation across workers. Repeat after unrelated revision change, dirty overlay and inventory corruption. | Valid references avoid repeated source hashing. Changed or unverifiable inputs revalidate or miss. |
| T07 | Give different bytes the same injected fast-hash result, byte length and coarse timestamp. | Strong identities differ. Old code never executes. |
| T08 | Restart under a different address layout with codegen disabled. Exercise a function with data references and imported calls. | Relocations bind correctly. Native entry executes once. No compiler worker is created. |
| T09 | Change CPU requirements, ABI, GC, runtime, compiler plugin, provider, optimization or instrumentation. | Incompatible code rejected before execution. Compatible lower layers remain available. |
| T10 | Use unsupported program arguments, explicit interpreter, strict JIT without provider, debug capture and restricted web execution. | Existing mode semantics and diagnostics preserved. No implicit downgrade or sandbox escape. |
| T11 | Start 32 processes for one action under one coordinator. Kill the builder during each publication stage. | One normal production job, at most one committed mapping and deterministic recovery after failure. No partial reads. |
| T12 | Truncate or replace an artifact, mismatch a package receipt, alter an entry or supply an untrusted index. | No invalid execution. A confirmed corrupt disposable object is quarantined. Required package errors are surfaced. |
| T13 | Initializer writes a marker, then fails. Repeat with a failing `main` and a normal nonzero exit. | Exactly one marker per invocation. The original result propagates without replay. |
| T14 | Reload during active calls, evict under low disk space and race cleanup with a pinned reader. | Old calls finish safely, new calls see the correct generation and retired memory returns within budget. |
| T15 | Compare cold, interpreter-hit, native-hit and cache-off runs for scripts with different arguments and observable side effects. | Identical output, error behavior and exit status for the same inputs. Each invocation performs its own side effects. |

### Measurement plan

Use a tiny standalone script, an import-heavy CLI, a generic workload, a compute-heavy hot loop and a multi-package application. Include a Unicode path, a read-only working tree and independent SCV checkouts. Compare cache-off, empty store, warm same path, warm moved tree, pinned SCV, changed leaf and changed dependency. Report first import and a fresh process separately from steady-state calls.

- Run at least 30 paired fresh-process samples per workload and condition. Randomize order, pin build and machine configuration, and distinguish filesystem-warm runs from cold storage. Report p50 and p95 for process start to first output and completion.
- Record lookup, hashing, dependency replay, decode, binding, codegen, initialization and execution time. Record peak RSS, private or proportional memory where available, executable bytes, disk growth, file opens, background CPU and eviction counts.
- **Correctness gates** require zero stale executions, zero hidden fallbacks on claimed native hits, zero library source reads on compiled-only installs, zero compile jobs for an exact persisted hit and zero repeated source hashing for an admitted immutable digest reference.
- **Proposed performance gates** target at least 2× faster median startup for a compilation-dominated warm fixture, moved-tree p95 within 10% of same-path p95 under equivalent I/O, and at most 5% median regression for tiny cold scripts. Report absolute times and noise as well. Calibrate before using these as release policy. A low-cost script may be faster to interpret directly.
- **Promotion economics** compare expected future runs × saved startup time against compilation, publication and load overhead. Count work done after the foreground process exits. Suppress native promotion when its measured per-run benefit is nonpositive.

Start with Linux x86-64 and a working Cranelift composition. Qualify Linux AArch64, Windows, macOS, FreeBSD and SimpleOS separately. A platform may ship compiled libraries and interpreter reuse while native JIT replay remains disabled. Use the same conformance suite on each host.

**Rollback.** Disable new writes, then the affected reader or provider. Keep the prior package generation and existing source-development workflow available. Never interpret an unknown artifact version as a legacy format. A cache flush must leave installed applications and libraries intact.

## 12. Definition of done

A clean host installs compiled libraries, runs the same script from two unrelated directories and executes previously compiled JIT code in a fresh process. Independent counters prove which stages were skipped. Editing one consumed input changes the result exactly as a clean run would. Removing every disposable cache changes startup cost only.
</USER_REQUEST>
<ADDITIONAL_METADATA>
The current local time is: 2026-12-26T15:06:41+09:00.
</ADDITIONAL_METADATA>
