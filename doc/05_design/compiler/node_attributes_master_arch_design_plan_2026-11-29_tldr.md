# Node attributes and async immutable views — TLDR

Proposed consolidated contract; implementation and runtime admission remain pending.
See [full specification](node_attributes_master_arch_design_plan_2026-11-29.md)
and [release execution plan](../../03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md).

- One exact typed schema; reuse canonical `compiler.common.data` V2 ownership.
- `Immutable<T>` is live readonly, `RevisionImmutable<T>` pins a semantic closure,
  and `FrozenImmutable<T>` permanently freezes complete semantic content.
- `NotInit<T>` must finish or discard; omitted required fields need values,
  defaults or registered producers before restricted async publication.
- HIR preserves readiness and authority across APIs; MIR specializes logical
  places into embedded, column or sparse accesses without per-node futures.
- Static layout/profile selection is default; runtime migration requires separate
  qualification. Hot getters do not load profiles, parse SDN or scan schemas.
- Semantic, physical, instrumentation and profile identities invalidate their
  own dependent caches. Published old revisions remain stable.
- Next: reconcile current V2 contracts, define retry/readiness interfaces, map
  executable evidence, then qualify P3 XRay and P4 through existing SHS owners.
