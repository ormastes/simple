# Requirements: T32 Session Worker (Milestone 4)

Design: `doc/05_design/app/t32_session_worker/design.md`. IDs below are the
allocation for this feature (prefix `REQ-T32WORKER-`); specs cite them via `# @req`.

| ID | Requirement | Spec | Work item |
|----|-------------|------|-----------|
| REQ-T32WORKER-001 | Session IDs are never recycled and carry the owner incarnation | `test/01_unit/app/mcp_t32/session_state_ids_spec.spl` | W1 (landed) |
| REQ-T32WORKER-002 | Two sessions are isolated; a closed handle reaches no other session | `test/02_integration/app/t32_session_worker/t32_session_peers_spec.spl` | W1 (landed) |
| REQ-T32WORKER-003 | An op is bound to one session+core at entry; another client's core switch is not observed | `.../t32_worker_peers_spec.spl` | W2 |
| REQ-T32WORKER-004 | A core the session lacks yields `wrong_core`, not `not_found` | `.../t32_worker_peers_spec.spl` | W2 |
| REQ-T32WORKER-005 | Job finished, job running, target halted and probe disconnected are distinct states; only a halt is a stop | `.../t32_worker_peers_spec.spl` | W4 |
| REQ-T32WORKER-006 | Default close releases the lease only (no Go/Break/SYStem.Down); close/detach/reset are distinct verbs | `.../t32_worker_peers_spec.spl` | W3 |
| REQ-T32WORKER-007 | After owner death the old handle is `owner_lost` and is never resubmitted | `.../t32_session_peers_spec.spl` | W1 (landed) |
| REQ-T32WORKER-008 | Acceptance: job done vs running vs probe disconnect distinguishable | `test/03_system/app/t32_session_worker/t32_session_worker_acceptance_spec.spl` | W4 |
| REQ-T32WORKER-009 | Acceptance: wrong core never silently used | same | W2 |
| REQ-T32WORKER-010 | Acceptance: daemon death reports owner_lost, no resubmit | same | W2 |
| REQ-T32WORKER-011 | Acceptance: CI board lease released on failure | same | W3 |
| REQ-T32WORKER-012 | Acceptance: AREA cursor advances only on rc 0 | same | W5 |

All evidence is synthetic (scripted peers); no board or probe claim is made.
