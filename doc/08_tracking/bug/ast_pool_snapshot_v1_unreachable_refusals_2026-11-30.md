# ast_pool_snapshot_v1: four refusals not reachable from any caller (2026-11-30)

Status: open (owner decision: delete or keep as defence in depth). Kept, not deleted.

`ast_pool_snapshot_parse_v1` (src/compiler/10.frontend/snapshot/ast_pool_snapshot_v1.spl) returns Err for:
the pool capture being refused (line 128), the packed encoder returning nothing (132), the packed blob
failing `view.valid` (135) and a missing body digest (138).

Measured with the 28f/29b seeds: even empty and comment-only source parse and snapshot successfully
(`nodes=0`), so no source text reaches these branches. `expect_panic` does not help: they are `Err`
returns, not panics. They could only be reached by faking the capture/encoder state, which the module
does not expose for injection.

Effect: ast_pool_snapshot_v1 stays at 66.7% decisions / 0% conditions against its 95% target. Options:
(a) delete the four refusals if the encoder contract guarantees success for any capture,
(b) add an injectable encoder/capture seam so the refusals are testable. Not decided here.
