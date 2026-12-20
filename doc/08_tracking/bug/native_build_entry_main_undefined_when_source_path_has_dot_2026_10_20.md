# native-build of an entry whose directory path contains a dot links without `__simple_main`

- Status: FIX IMPLEMENTED, VERIFICATION PENDING (source fix + spec landed in PR #4033, merge ab7088bc82c; workaround in scripts/check/check-stage-binaries-runnable.shs stays until a stage3 rebuild verifies native-build under a dotted dir)
- Date: 2026-10-20
- Platform: aarch64-unknown-linux-gnu
- Severity: P2

## Observation

Pure-Simple bootstrap CLI (diagnostic Stage 2 relink `s2diag17`, sha256
61f1f47a37bc..., `--version` = `simple-bootstrap 1.0.0-rc.1`), run from a
repo root, on the three-line hello world used by the stage-binary runnable
gate (`fn main() -> i64: print "hi"; 0`):

| source path | native-build rc |
|---|---|
| `<tmp>/nodot1/hello.spl` | 0 (binary prints `hi`) |
| `<tmp>/a-b/hello.spl` | 0 |
| `<tmp>/dot.1/hello.spl` | 1 |
| `<tmp>/g.1/sub/hello.spl` | 1 (dot in a grandparent) |

The failing runs end with

```
error: in-process native-build: LLVM native linking failed: Linking failed:
cc linking failed: ld.lld: error: undefined symbol: __simple_main
>>> referenced by simple_entry.c
```

So the entry module's `main` is not emitted as `__simple_main` when any
directory component of the source path contains a `.`. The likely cause is a
module name derived from the path and split on `.`, but this has not been
traced in the source.

## Impact

`check-stage-binaries-runnable.shs` probed from `$TMPROOT/probe.N` under a
`mktemp` directory named `<name>.XXXXXX`, so every pure-Simple bootstrap
binary FAILed its `native-build` probe even when it works.

## Workaround

The gate's probe and temp directories now use `_` instead of `.`
(`# @workaround bug=native_build_entry_main_undefined_when_source_path_has_dot_2026_10_20`).
A `TMPDIR` that itself contains a dot still reproduces it.

## Root-aware source-only repair proposal (2026-10-21, cycle 2)

Status remains OPEN pending qualified-producer execution and higher review.
At source revision `471ccc083397fb17812ba43459b233e7cd3dfde2`, entry-closure
alias loading puts `_driver_canonical_module_name(physical)` first. That
canonicalizer drops all-digit dotted segments, including the `1` in external
`dot.1` and `g.1` paths, while LLVM's requested entry derivation preserves it.
The primary source then fails the actual `llvm_module_is_native_entry`
comparison, and neighboring `dot.1` / `dot.2` identities collide. This is a
source-level mismatch for numeric-dot paths; no every-nonnumeric-dot claim
is established.

Independent cycle-1 review rejected lexical `/src/` or `/examples/` substring
classification: an external `/tmp/foreign/src/dot.1/hello.spl` is still
external, even though shared logical naming strips its host prefix. The
cycle-2 proposal returns physical name and repository-membership proof
together from `_driver_physical_module_identity`, using the existing resolved
path, admitted/current root, root-boundary and repository-relative source
checks. Alias folding consumes that same proof, retaining repository tier
aliases while preserving external shared identities. No lexical substring
is newly treated as evidence of physical repository membership.

The tests were authored before the source change and call actual production
alias APIs and LLVM's entry predicate with negative neighbors. New fixtures
cover real external nested `src` and `examples` paths, distinct `dot.1` and
`dot.2`, and actual existing repository sources in relative/absolute forms.
Every compiler, test, docgen, link and runtime check remains UNRUN under the
source-only protocol. Both existing stage-binary gate workaround tags and
consumer spellings remain unchanged. This proposal requires higher review;
it is not production, bootstrap or Phase3 PASS.

## Resolution (2026-11-05)

PR #4033 (`fix(compiler): preserve external dotted source entry identity`,
merge ab7088bc82c) changed `src/compiler/80.driver/driver_source_loading.spl`
and landed `test/01_unit/compiler/driver/dotted_source_entry_identity_spec.spl`.
Current `driver_entry_closure_core.spl` `_driver_physical_module_identity`
returns (name, repository_member) and only repository sources are
canonicalized (digit-tier dropping), so external `dot.1` paths keep their
identity. Verification pending: native-build of the repro under `<tmp>/dot.1/`
with a rebuilt stage3; then remove the two `@workaround` tags in
`check-stage-binaries-runnable.shs`.

## Fix (2026-11-13) — Windows membership + neighbour-safe entry predicate

On Windows, `dotted_source_entry_identity_spec` passed only 5 of 9 scenarios on the seed. There were two causes:

1. `_driver_physical_module_identity` (`driver_entry_closure_core.spl`) tested
   `resolved.starts_with(root + "/")` on raw `rt_path_absolute` output, which
   uses `\` separators on Windows. No repository source was ever proven a member,
   so `compiler.10.frontend...` was never folded. Paths are now compared on `/`
   separators: the `\?\` prefix is stripped, the root is matched
   case-insensitively, and the case of the relative remainder is kept.
2. `llvm_module_is_native_entry` folded BOTH sides, so `dot.1/hello.spl` and
   `dot.2/hello.spl` became the same native entry. This was not specific to
   Windows. It now matches when the names are equal or when one side is the
   canonical fold of the other.

Seed: 9/9 passed. Neighbour specs `driver_source_loading_spec` (5 failures) and
`entry_closure_authored_path_spec` (1 failure) fail identically with and without
this change. `module_path_naming_scv_root_snapshot_spec` passed 7/7. The native-build
repro under `<tmp>/dot.1/` still needs a rebuilt producer.

## WA-W2-5 Audit (2026-11-26)

- **Classification:** `KEPT-WITH-REASON`
- **Disposition:** Kept `scripts/check/check-stage-binaries-runnable.shs:339,712` (`# @workaround bug=native_build_entry_main_undefined_when_source_path_has_dot_2026_10_20`) and the underscore temp/probe paths (`${SELF_NAME}_XXXXXX`, `probe_$_n`) intact. While the source fix (`PR #4033` + 2026-11-13 Windows fix) is in `src/compiler/80.driver/driver_entry_closure_core.spl` and `src/compiler/00.common/module_path_naming.spl`, native Stage 3 verification under `<tmp>/dot.1/` remains pending (`bug_db.sdn` `fix-implemented-verification-pending`), and `check-stage-binaries-runnable.shs` also probes tracked/historical Stage 1/2 binaries (`bootstrap/**/simple`, `--rev`) predating PR #4033.

## WA-P9 Audit (2026-11-26)

- **Source & driver verification:** Confirmed `module_canonical_fold_name`, `module_surface_admitted_logical_id_v1` (`src/compiler/80.driver/driver_source_parse_streaming.spl`), `driver_entry_closure_core.spl`, and `core_codegen.spl` uniformly preserve canonical identity for dotted paths.
- **Checks run on `release/1.0.0`:** `dotted_source_entry_identity_spec.spl` (9/9 pass), `module_canonical_fold_name_spec.spl` (4/4 pass), `scripts/check/check-stage-binaries-runnable.shs --selftest` (11/11 fixtures pass), `sh -n scripts/check/check-stage-binaries-runnable.shs` (pass).
- **Script disposition:** Kept `scripts/check/check-stage-binaries-runnable.shs:339,712` (`# @workaround bug=native_build_entry_main_undefined_when_source_path_has_dot_2026_10_20`); historical/tracked stage binaries and host `$TMPDIR` probing still depend on it until Stage 3 native `<tmp>/dot.1/` verification qualifies rebuilt producers.

## Windows Stage 3 native evidence (2026-11-29)

The published Windows x86_64 MSVC `rc-1.0.0-rc.68` bootstrap compiler
(`56ad7d154571ca125c7220dd6071a1843fba5731`, executable SHA256
`35ca37211f484d4cc687e0f0242daced83627add92d88a89ffefdcb66cb7c26f`)
contains the prior entry-closure fix. An isolated Git
fixture supplied `plain/hello.spl`, `dot.1/hello.spl`, and `dot.2/hello.spl`.
Each was outside the fixture's `src/` package roots. The process set
`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` and an isolated `SIMPLE_CACHE` and ran
`native-build <entry> --emit-entry-object -o <object>` for each fixture.

The plain case generated a cached x64 COFF object with a defined
`__simple_main`; the explicit destination then refused publication with
`entry-object-destination-root-unavailable`. Both dotted cases kept their
distinct source names through HIR and reached MIR and native scheduling as
`dot.hello`. Both refused with `entry-object dependency ObjectReady
unavailable: dot.hello` before object generation. These outcomes establish the
MIR owner regression and leave link/run verification pending.

`driver_pipeline_lowering.spl` names the physical MIR module through
`mir_layout_canonical_module_name`, which delegates to `hir_symbol_owner_module`.
The older normalizer dropped all numeric segments after converting physical
paths to dotted text. External source owners now keep the numeric segments of
their path-derived names. Repository tier and bare logical alias normalization
retain their existing rules. New unit cases cover both HIR owner names and the
MIR physical schedule.

A four-module rc.68 diagnostic linked and executed the original and repaired
owners together on Windows. The repaired source SHA256 was
`d4146c18eb6bd97bda4078dcc26806ca343013eed2302351eafd1501d7b8c1d8`.
The diagnostic confirmed the old collapse, both repaired `.spl` directory
names, a numeric filename suffix, and the compiler-tier, logical numeric,
std and `.sdn` alias controls. The emitted x86-64 COFF entry references both
owners. It built with local LLVM 23.1.2, pinned runtime source from
`56ad7d154571`, and a 16 GiB diagnostic reserve. The build and executable
both exited 0, with output `dotted-owner-final-pass`.

Retirement still requires a rebuilt producer to link and execute the dotted
fixtures and a compatibility check for the historical stage binaries covered
by the runnable gate.
