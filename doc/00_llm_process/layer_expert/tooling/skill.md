# tooling Layer Expert

## Role

Maintain process knowledge for the `tooling` layer: owned source, architecture links, expected tests, and boundary rules. Use this skill when a task changes `src/tooling` or depends on its public behavior.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Layer Links

- [Source](../../../src/tooling/)
- [Architecture index](../../04_architecture/README.md)
- [Architecture modules](../../04_architecture/architecture_modules.md)
- [Design docs](../../05_design/)
- [Specs](../../06_spec/)

## Update Rule

When project work changes this layer's public contract, source ownership, tests, architecture, or verification requirements, update this skill with current links and handoff notes.

Template: [layer_skill.md](../../template/layer_skill.md)

## Host config (2026-10-09)

Host facts (job ceiling, worker memory, cpu family/features, os, LLVM
root/version, gpu) come from the layered host config, not hardcoded script
values: env `SIMPLE_HOST_<KEY>` > `~/.config/simple/host.sdn` (setup-generated,
untracked) > `config/host/<hostname>.sdn` > `config/host/host_config.sdn`
(tracked, values commented). Reader: `scripts/setup/host-env.shs`
(`--get/--print/--init/--selftest`) and `std.common.config_core.host_config`.
Guide: `doc/07_guide/infra/toolchain/host_config.md`; feature expert:
`doc/00_llm_process/feature_expert/host_config/skill.md`.

## SDN data-file seals (.csm)
Sealed `*.sdn` files carry an empty `X.<algo>_<hex>.csm` sidecar (xxh3 default; policy in
`config/check/sdn_seal_policy.sdn`; states OK/CORRUPT/MERGED_UNSEALED/MISSING/LEGACY). Reseal with
`scripts/check/reseal-sdn-crc32.shs`, verify with `check-sdn-crc32-sealed.shs`. Details:
`doc/00_llm_process/feature_expert/sdn_csm_seals/skill.md`.

## Lint: extern_simple_name_collision (2026-12-01)

Deny-level static rule `src/compiler/90.tools/lint/rules/extern_simple_name_collision_rule.spl`
(owner decision 2026-12-01: forbid, no precedence rule). Measured on seed
2452139b6d7fa17e: a bare call to an `extern fn X` binds a top-level Simple
`fn X` defined ANYWHERE in the program unit (public or private, imported,
aliased, or never imported; its module only has to be loaded): the
interpreter runs the Simple body, the JIT rejects the call as ambiguous. So the rule checks (1) one module seeing both names and
(2) a bare extern call anywhere in the linted file's transitive import closure
while that closure defines a Simple `fn X`. Rename one
side. Imports are read at any indentation; top-level fns under `@when:` count,
methods never do.
Traps: static rule files MUST be named `<rule_id>_rule.spl`
(`static_rule_dispatch_identity_spec`); the table is sorted by id; arrays are
values, so shared mutable state (the reported set) lives on the memo class.
A library file is checked against its own closure only; a collision assembled
by an entry point is reported when that entry is linted.
Baseline: file-level `@allow(extern_simple_name_collision) # reason: ...` (reason on
the SAME line) in each reporting root, todo_db ids 600-606. Before deleting a
colliding private fn, grep for explicit `use m.{name}` importers (diag.print_raw
has five) and run `check-private-import-baseline.shs`.
Limits: host-OS `@when` only; findings land at the importer, not the
definition; cyclic re-exports are incomplete; `#` inside strings reads as a comment.

## `@unsafe` call-site lint (2026-12-01)

- `UNSAFE-CALL-001` (`90.tools/lint/rules/unsafe_call_site_rule.spl`, warn):
  a call to an `@unsafe` fn / extern fn must sit inside an unsafe scope whose
  capabilities cover the callee's (declared ⊆ granted; bare `unsafe:` grants
  all; an `@unsafe` fn body grants its own list). Imports are resolved through
  `use_resolution_module_file` (the W0407 resolver).
- New sites are blocked by the `ci` row `ci-unsafe-call-site-ratchet`
  (`scripts/check/check-unsafe-call-site-ratchet.shs`, sh/awk twin, per-file
  baseline). Keep the twin and the rule in step: change both, and re-run the
  twin's `--selftest` and the spec `test/01_unit/compiler/lint/unsafe_call_site_rule_spec.spl`.
- Trap: in Simple test sources, a `{` inside a string literal is
  interpolation; fixture code containing `use m.{f}` or `"{f(x)}"` must spell
  the braces `{{` / `}}`.
- Gaps: `@unsafe` methods, `__init__` re-exports, qualified `m.f(...)` calls.
  Record: `doc/08_tracking/bug/unsafe_fn_attribute_not_enforced_at_call_sites_2026-12-01.md`.

## Network access gate (2026-12-23)

- `check-private-import-baseline.shs --net-access` (row `local-net-access-owner`; the same
  block is in ormastes/simple-os, only the repository part at its top differs) refuses new
  socket/TLS/DNS/HTTP externs outside their owners (R1), new importers of the low-level network
  modules (R2) and new files in folders whose content moves to the library (R3).
- It judges the range only: a finding the merge-base already had never blocks. Removed a listed
  importer? Delete its line in the same change; the FAIL names it. Whole tree: leave out `--base`.
  The row does not run the fixtures: after editing the mode run `--net-access --selftest`.
- `scripts/check/net_access_baseline.txt` only shrinks. A renamed or split file needs a clean new
  file, not a new line. `announced <date> <lane>|...` lines are for files on running branches.
- Blind: wrappers. Code that calls a listed facade (`sffi.host`, `service.extern`, `http_client`,
  a re-export) has neither an extern nor a low-level import.
