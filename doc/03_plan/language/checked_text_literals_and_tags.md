# Checked text literals and attribute tags in Simple

**Final design and rollout plan · 10 December 2026 (Carbon pilot implemented on `release/1.0.0`).** Pilot checked text suffixes (`"..."_ip`, `"..."_ipv4`, `"..."_ipv6`, `"..."_file`), shared dynamic `IpAddr`/`Ipv4Addr`/`Ipv6Addr` `.parse()` APIs, typed attribute tag validation (`@repr`, `@export`, `@target`, optimization hints, `@task`, extensible metadata), `SPL-TAG-001` lint & EasyFix, `--check-literals` CLI flag, and bare-tag migration across `src/` are implemented per the [Carbon Review & Replan](checked_text_literals_and_tags_carbon_review_replan_2026-12-10.md), [Architecture](../../04_architecture/language/checked_text_literals_and_tags_carbon_v1.md), [Detail Design](../../05_design/language/checked_text_literals_and_tags_carbon_design_2026-12-10.md), and SPipe system tests under [`test/03_system/language/policy/`](../../../test/03_system/language/policy/). Earlier source observations below referred to `release/1.0.0` at `cc5f5debeeac483c9bc605a5bb85076ed10d6164`. [Language specification amendment](../../07_guide/language/syntax.md#checked-text-literals-and-attribute-tags)

## Decision

Use a checked name when an attribute selects behavior, and a checked value when a source literal denotes a structured value. Keep ordinary user-facing text as text. A valid IP literal should generate the same observable value and access cost as its equivalent hand-written constant. An invalid IP literal should point to the bad octet even when tests never execute that line. Dynamic input has a fallible parser in every profile.

Build speed comes from doing bounded work once, in the module that changed. Dev validates cheap built-ins during semantic analysis. An expensive validator may be deferred by the editor until its module is requested. Every completed compilation validates the active uses in its compilation scope. The feature never lowers a checked source literal to a runtime panic. General compile-time evaluation and a global suffix scan are unnecessary for the pilot.

## What the release branch already provides

| Existing owner or evidence | Consequence for this change |
|---|---|
| [Postfix unit syntax](../../07_guide/language/units.md) and [constrained-literal checks](../../../src/compiler/10.frontend/core/_ParserPrimary/unit_literal_check.spl) | The frontend already recognizes unit suffixes and can reject out-of-range numeric constants, including constructor and cast forms. Preserve numeric lookup and diagnostics. Reuse the value-type field and add validator metadata for checked text bindings. |
| [Custom string-literal SSpec](../../../test/01_unit/lib/common/custom_literals_spec.spl) | Its header marks generic suffix support in development. Cases describing capitalization and `from` lookup are historical design evidence. Audit actual callers before changing their behavior. |
| [Indexed suffix registry](../../../src/compiler/00.common/suffix_registry.spl) and [tooling registry](../../../src/compiler/90.tools/suffix_registry.spl) | Extend the compiler registry, which already records value type and visibility. Expose its result to tools. Detect ambiguity for checked bindings before accepting a first match. |
| [Filesystem path parser spec](../../../test/01_unit/compiler/parser/path_literal_spec.spl) | The filesystem case yields a Path, requires adjacency, admits raw text and rejects interpolation and triple quotes. Establish how the active frontend selects this case and the lazy-template case before modifying either. |
| [Lazy path system spec](../../../test/03_system/feature/language/lazy_path_literal_spec.spl) | `_path` constructs an inert template. Its resolution can depend on supplied platform inputs later. Eagerly expanding it during compilation would change observable behavior. |
| [Layout attribute parser](../../../src/compiler/00.common/_Attributes/layout_attrs.spl) | The representation attribute has a string-specific reader. Introduce typed lookup per parameter and compare emitted layout before turning on its autofix. |
| [Common network address types](../../../src/lib/common/net/addr.spl) | `IpAddr` has V4 and V6 variants. Their octets are declared as `[u8]`. Verify ownership, array materialization, and target ABI before promising a heap-free constant. |
| [Strictness tiers](../../07_guide/language/strictness_tiers.md) | Dev/Debug/Release select build behavior. Reliable is an independent strictness tier. A Debug build can select reliable checking. Memory tiers remain separately selectable. |

## Behavior by input and profile

The following table applies to opted-in source. A stricter tier takes precedence over a relaxed build default. Proposed diagnostic names below are identities to register against Simple's existing diagnostic catalog.

| Source input | Dev / Debug | Release | Reliable, with any build mode |
|---|---|---|---|
| Valid admitted literal or literal constructor | Typed constant | Same constant | Same constant |
| Malformed admitted literal, including in a dead branch | Compile error at the source span | Same | Same |
| Runtime string, including interpolation | Explicit fallible parse | Same | Same |
| Unknown closed tag or unsupported required target feature | Error with domain or target identified | Same | Same |
| Unknown pass-through metadata tag | Preserve spelling and issue a compatibility warning | Error unless the exact domain/member has an allowance | Same as Release, with the opaque member recorded in qualification output |
| Known quoted tag in a migrated parameter | Accept and suggest the equivalent bare spelling | Same | Same semantic check, style lint follows tier |
| Free text in a documentation or UI parameter | Ordinary text | Ordinary text | Ordinary text |

Reserve the `-Werror` compatibility exemption, if enabled, solely for the default unknown *pass-through metadata* warning during migration. An explicit per-diagnostic deny still wins. Use the established lint configuration for stylistic diagnostics. Source-level suppression never alters semantic errors. A proposed `--check-literals` mode performs the full active-target check without code generation. It is useful for CI and editor diagnostics. It does not select release optimization.

## Compiler and library design

**Frontend and schema.** The attribute owner declares parameter kind, domain owner and version, case-sensitive members, extension policy, and any target capability requirement. Intern the spelling during parsing and resolve it once per occurrence. Downstream passes consume the resolved member identity. Use interned IDs within one compiler session and stable owner/member identities across serialized module boundaries. Preserve original text and span for diagnostics, formatting, and unknown metadata round trips. Resolve extensions from the active package imports. Keep the ordinary attribute expression parser for parameters whose owner declares expressions. Compute spelling suggestions on misses only, within the relevant domain.

**Literal contract.** A visible suffix binding supplies the input kind, result type, grammar version, pure validator and constant representation. The validator receives decoded bytes and explicit target semantics only where its grammar requires them. It returns a typed semantic value or a structured error with a relative byte range. Disallow effects, recursive unbounded evaluation and host I/O. Bound work and report a resource-limit diagnostic separately from invalid input. Use the same pure parsing core for literals and dynamic parsing. A library may wrap that core in its existing runtime error type. No publicly callable unchecked construction path is needed.

**Lowering and ownership.** Parse static text once. Resolve the suffix or selected constructor during semantic analysis, then emit a normal typed constant into HIR/MIR. Retain nominal type and enum discriminant. Constant folding, the interpreter, JIT and AOT consume that value. The backend chooses immediate operands, immutable constant data or relocatable aggregates according to target layout. Never serialize a host pointer or an intern-table slot into a portable cache. A mutable array must never expose a shared writable literal. If the existing public IP layout needs allocation or copying to preserve ownership, withhold its zero-cost qualification. Qualify a representation-compatible lowering or explicitly propose a separate immutable value type and conversion before migration. A silent ABI change is outside this plan.

**Cache and invalidation.** Share validated constants inside a module and reuse successful module analysis. Cheap IPv4 checks need no persistent entry per occurrence. Enable persistent caching for expensive validators only after measuring the benefit. A semantic cache key includes the binding and type identities, transitive validator fingerprint, grammar and cache-format versions, decoded bytes, and any target options the validator observes. A target-layout cache additionally depends on the target ABI and representation version. Use content equality when a fast hash collides. An error cache stores relative offsets and maps them through this occurrence's escape/UTF-8 span map. Editing a validator invalidates its dependents. Editing unrelated code must not rescan all literals or invalidate unrelated modules. Publish completed entries atomically through existing incremental-cache machinery.

## Pilot domains

| Example | Contract to qualify |
|---|---|
| `"127.0.0.1"_ip` | Start with a V4 case of the existing `IpAddr` type, with four decimal octets in network order. Use ASCII decimal digits, range 0–255, exactly four components and no leading zero on a multi-digit component. Reject whitespace, ports and host names. Stage the general `_ip` binding until its published V4/V6 grammar and runtime parser agree. An IPv4-only preview must state its restricted grammar. |
| `"assets/icon.png"_file` | Proposed spelling for a checked filesystem path where the receiving API already uses Path. Prefer the existing checked `_path` route if its guarantees match. The POSIX pilot admits absolute and relative paths and rejects empty input and embedded NUL. Preserve the supplied spelling, including dot segments. Require explicit target grammar in cross-builds, and qualify Windows drive and UNC forms separately. The value proves neither containment nor file existence. |
| `@target(avx512)` | Illustrates a checked target selector. Bind to the driver's actual feature catalog, including feature granularity, before admitting this spelling. Diagnose a misspelled member separately from a member unavailable for the requested target. Preserve existing runtime dispatch and fallback contracts. |
| `@repr("C")` and `@repr(C)` | Migrate a real closed domain with observable output. Equivalence requires matching field offsets, size, alignment, calling convention wherever relevant, and emitted ABI. Verify active target combinations before auto-editing source. |

Use the repository's existing fallible API when one matches the domain. Names such as `IpAddr.parse`, the proposed suffixes, and the proposed flag are design examples until registered and tested. Do not promote an existing effectful or allocating constructor merely because the argument happens to be a literal.

## Diagnostics and migration

Reuse the release plan's `DiagnosticV1` and staged policy for public semantic text. Register one diagnostic owner per condition across the compiler, lint and LSP. The semantic-text boundary rule `SPL-TEXT-001` concerns public API design. A call-site migration hint concerns a particular resolved argument. Deduplicate overlapping fixes and preserve the declaration's policy. [Release semantic-text plan](../release/1.0.0/unit_semantic_text_bool_public_api_plan_2026-11-16.md)

| Finding | Diagnostic or action |
|---|---|
| `"999.0.0.1"_ip` | Proposed `E_INVALID_LITERAL_FORMAT`. Highlight `999`, identify component 1 and its allowed range. Runtime input returns a parse error carrying the same domain reason. |
| `@target(avx521)` in a closed domain | Unknown member error. List a nearby registered spelling only if one exists. An exact but unsupported member gets a target-support diagnostic instead. |
| Future member in an extensible metadata domain | Proposed `W_UNKNOWN_TAG` in compatibility mode. Preserve its qualified spelling end to end. A scoped allowance names the attribute, parameter domain and member. |
| Quoted known tag, or plain text argument with a checked alternative | Offer a lint/EasyFix action after re-resolving the proposed edit. Require identical binding or an explicitly declared equivalent API, effects, ABI, and error handling. Keep suggestions advisory when equivalence is unproved. |
| Unknown suffix, ambiguous imports or dynamic text used as a literal | Distinguish the three cases. Suggest the binding's import, narrowing the imports or calling the fallible parser as appropriate. No guessing by nearest type name. |

1. **Inventory and baseline.** Enumerate suffixes, constructor-like aliases, attribute parameter consumers, old generated source, packages and compiler stages. Classify attribute arguments as closed, pass-through, text or expression. Record legacy unknown-tag behavior, target feature catalog, existing edition, and both path resolution lanes. Capture clean and incremental build baselines before changing defaults.
2. **Add readers before writers.** Extend the semantic registry with a versioned optional contract. Introduce pilot schemas on an opted-in test package. Old packages and generated source continue using the previous spelling. Ensure bootstraps using an older seed read the whole compiler closure. Version serialized interfaces. Old readers must rebuild with compatible output or report an explicit version mismatch.
3. **Qualify the pilot.** Implement one checked address binding plus one closed target or representation selector. Wire interpreter, JIT, native backends, lint and LSP to the same resolver and parsing rules. Run normal compiler entry points and verify the return type, payload, error span and emitted code. Keep the existing in-development SSpec separate from passing coverage.
4. **Migrate producers and callers.** Once all supported readers survive full bootstrap, enable the new spelling in formatters, generators and representative standard library packages. Add public overloads before migrating callers. Change each generator only after its oldest supported consumer accepts the output. Run package opt-in under both legacy and reliable configurations. Track remaining legacy uses by package, use site and disposition.
5. **Promote on evidence.** Change a package or edition default only after compatibility and performance gates pass. Roll back by restoring its prior policy and generator output while dual readers remain available. Version cache entries by policy. Retire the old source contract only in a declared compatibility window after rebuilding old-source fixtures.

## SSpec and performance acceptance

Place executable language-policy scenarios under `test/03_system/language/policy/` and generate their manuals from passing scenarios. Where possible use the same source fixture with the compiler, interpreter, JIT, and every shipping native backend. Bind scenarios to the following oracles. A parser-only test or a skipped test cannot qualify execution.

| Scenario | Observable acceptance |
|---|---|
| Literal / dynamic / constructor | A valid V4 value matches four expected octets and family. Malformed text reports the same domain reason at compile time and through dynamic parse. An ordinary effectful overload runs exactly once per call and retains its return type. Include V6 and compressed notation before promoting the family-wide suffix. |
| Lexing and scope | Exercise multibyte text preceding an error, escaped bytes, raw text, admitted multiline text, interpolation, whitespace/comment separation, numeric suffix reuse and two visible conflicting declarations. LSP and CLI identify the same source range. |
| Active source and build axes | An invalid literal in an ordinary untaken branch fails each build. An excluded platform branch follows existing rules. Run Dev + reliable and Release + moderate to test the two axes independently. |
| Tags and old consumers | Check typo, wrong target, free text, non-tag expressions, domain-scoped allowance, quoted invalid tag, old package with warnings-as-errors and plugin metadata round trip. Compare legacy and migrated representation layouts against the same expected target offsets. |
| Cache, bootstrap and backend | Change unrelated code, the literal, its validator dependency, schema, target triple and ABI. Verify invalidation boundaries, cold/warm equivalence, parallel builds and correct recovery from interrupted writes. Run seed-to-self-host and rebuild emitted source with the oldest supported reader. |
| Constant ownership | Compare native code against an equivalent hand-written *typed* constant inside a loop. Inspect IR and final code for parser calls, validation branches, unwraps and literal allocations. Use observable outputs to prevent dead-code elimination. Mutating one array value must preserve the language's existing aliasing behavior. |

**Measure the cost at the user's edit boundary.** On the same pinned host, backend and toolchain, interleave baseline and candidate runs. Cover hello-world without typed literals, one unrelated source edit, one literal edit, one validator edit, repeated and unique literals in a large package, and full bootstrap. Separate cold caches, warm no-op builds, and warm incremental builds. Record wall time (median and p95), peak RSS, compiled/reused modules, validator invocations, cache bytes, object/executable size and runtime allocations. Measure both a standalone invocation and the persistent build runner.

**Promotion rule.** The target is no attributable regression. Calibrate wall-time repeatability on paired baseline runs before judging the candidate. Publish run counts, raw samples and a paired uncertainty interval. If the interval cannot distinguish the candidate from an unacceptable slowdown under the project's performance budget, collect more data or hold promotion. An agreed noise band measures uncertainty and is never a license to spend it. Require zero extra validation/parser calls and allocations versus the equivalent typed constant, zero validator invocations for an unaffected warm module, and no added runtime validator dependency in a literal-only release fixture. Explain every reproducible increase in RSS, bootstrap closure, cache footprint or stripped output before expanding rollout. Keep the pilot opt-in when any supported target fails.

**Completion evidence.** Publish the exact source and compiler revisions, target, profile and tier, bootstrap receipt, scenario verdicts, diagnostic examples, machine-code comparison, and benchmark samples. A documentation merge records the design. Enabling it by default requires these results.

## Prior art

The literal/dynamic split has precedent in C++ format-string checking. Simple can use the same separation while keeping validation independent of optimization and reusing its own suffix, diagnostic and unit mechanisms. [WG21 P2216R3](https://open-std.org/JTC1/SC22/WG21/docs/papers/2021/p2216r3.html)
