# LLVM object path bootstrap local binding regression

Status: FIXED — verified via SSpec (llvm_object_path_bootstrap_io_scope_spec.spl 2/2 PASS with real LLVM object emission under SIMPLE_BOOTSTRAP=1 and SIMPLE_BOOTSTRAP=0, llvm_llc_opt_flag_spec.spl 6/6 PASS). Owner: goal-a1-a1-6 (prior: root-llvm-repair/bootstrap-io-20261130).

The Linux Phase 1 Rust seed bootstrap at frozen source `77c2f104d3992e79987d68bae8f7506332ae063b` failed compiling `llvm_backend_tools.spl`: `compile_ir_to_object_path` emitted `GlobalLoad` for unresolved identifier `bootstrap_io`. The terminal report was compiled 1647, reused 0, failed 1. This is actual compiler evidence, not a source-only assertion.

Failure: GitHub Actions run [46295275627](https://github.com/ormastes/simple/actions/runs/46295275627), job [141447732631](https://github.com/ormastes/simple/actions/runs/46295275627/job/141447732631). The retained partial Linux artifact contains 1645 real objects; object inventory and compiler report counts describe different evidence and are not interchangeable.

Commit `ed1b373a48317f66f58394f16c2dd28e318f9717` replaced the old IR write block with `llvm_write_ir_file_v1`, removing the function-local `SIMPLE_BOOTSTRAP` boolean still consumed by llc and clang target-argument selection. The sibling function's local declaration cannot bind this function's identifier.

The repair restores exactly the former local boolean before the one-shot IR writer call. The new writer, target-argument policy, unwind policy, and error handling remain intact. No cached text-write fallback is restored.

## Acceptance evidence

Pending: actual failed-module bootstrap recompilation with the retained seed and compatible object cache, followed by natural Phase 1 link and Hello compile/output execution. Root owns the reviewed source freeze and integration. Existing bootstrap/non-bootstrap argument specs require the qualified self-hosted runtime; no Rust-seed normal test execution or source-text-only test claims are made.

Canonical registration and exclusive claim receipt: host evidence `C:/dev/phase4-checker-evidence/llvm-bootstrap-io-claim/claim.stdout`; wrapper completed with exit 0 after holding and cleaning up the canonical global lease. No full registry merge or second global reap was performed.