# P4b: cso_03_tui_geometry_dialogs_mouse_spec exceeds a 6 GB cap

Status: OPEN (P2)

Diagnostic only (R8, 2026-12-16). Binary sha256 83cbc9d14b6e6f11ab5603dcf24290ae2bb465be7018095bf75de7a01899061f (P4b hand-linked, aarch64). Under MemoryMax=6G the run is terminated "Memory limit exceeded (6144MiB)" (outcome NOT_RUN). Seed passes 4/4 under 8G.
Repro: `<p4b> test test/01_unit/app/llm_caret/cso_03_tui_geometry_dialogs_mouse_spec.spl` in a 6 GB cgroup. Owner rule: whole build/test must fit 6 GB.

**Caveat (coordinator, 2026-12-16):** the binary was hand-linked from reltip 9906f8a2ea2, 5,409 commits behind the pinned tree 4ded55ccda0, and the stdlib is read as source on every run. The "invalid array handle ... ABI mismatch" therefore most likely comes from a stale binary running against newer stdlib source, not from a self-hosted defect in this code. Re-run on an admitted aarch64 Stage 4 (todo 1445 / AC-12) before triaging or fixing; close this record if that run is clean.
