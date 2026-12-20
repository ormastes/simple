---------------------------- MODULE StartupHostAccess ----------------------------
(*
  Finite-state TLA+ model of startup, prefetch, initial mapping, failure/retry,
  and handoff host-access invariants.
  Architecture: doc/04_architecture/runtime/rt_api/host_access_sosix_hal.md (§7)

  Negative mutation check:
    Set AllowIllegalPostHandoffMap = TRUE in TLC to observe an invariant
    counterexample on NoPostHandoffReentryIntoEarlyMapping.
*)
EXTENDS Naturals

CONSTANTS
  AllowIllegalPostHandoffMap  \* FALSE in qualified model; TRUE produces counterexample

VARIABLES
  phase,            \* "entry" | "prefetch" | "mapping" | "ready" | "failure" | "handoff" | "post_handoff"
  actor,            \* "pure_plan" | "prefetcher" | "startup_adapter" | "normal_entry"
  imageMapped,      \* BOOLEAN
  imageExecuted,    \* BOOLEAN
  handoffDone,      \* BOOLEAN
  lastOp            \* "none" | "plan" | "prefetch_bytes" | "map_initial_image" | "handoff" | "exec_normal" | "illegal_map"

vars == <<phase, actor, imageMapped, imageExecuted, handoffDone, lastOp>>

Init ==
  /\ phase = "entry"
  /\ actor = "pure_plan"
  /\ imageMapped = FALSE
  /\ imageExecuted = FALSE
  /\ handoffDone = FALSE
  /\ lastOp = "none"

PlanStep ==
  /\ phase = "entry"
  /\ handoffDone = FALSE
  /\ phase' = "prefetch"
  /\ actor' = "prefetcher"
  /\ lastOp' = "plan"
  /\ UNCHANGED <<imageMapped, imageExecuted, handoffDone>>

PrefetchBytes ==
  /\ phase = "prefetch"
  /\ handoffDone = FALSE
  /\ phase' = "mapping"
  /\ actor' = "startup_adapter"
  /\ lastOp' = "prefetch_bytes"
  /\ UNCHANGED <<imageMapped, imageExecuted, handoffDone>>

MapInitialImage ==
  /\ phase = "mapping"
  /\ actor = "startup_adapter"
  /\ handoffDone = FALSE
  /\ phase' = "ready"
  /\ imageMapped' = TRUE
  /\ lastOp' = "map_initial_image"
  /\ UNCHANGED <<actor, imageExecuted, handoffDone>>

MappingFailure ==
  /\ phase = "mapping"
  /\ handoffDone = FALSE
  /\ phase' = "failure"
  /\ imageMapped' = FALSE
  /\ lastOp' = "none"
  /\ UNCHANGED <<actor, imageExecuted, handoffDone>>

RetryFromFailure ==
  /\ phase = "failure"
  /\ handoffDone = FALSE
  /\ phase' = "mapping"
  /\ actor' = "startup_adapter"
  /\ lastOp' = "none"
  /\ UNCHANGED <<imageMapped, imageExecuted, handoffDone>>

PerformHandoff ==
  /\ phase = "ready"
  /\ imageMapped = TRUE
  /\ handoffDone = FALSE
  /\ phase' = "handoff"
  /\ actor' = "normal_entry"
  /\ handoffDone' = TRUE
  /\ lastOp' = "handoff"
  /\ UNCHANGED <<imageMapped, imageExecuted>>

EnterNormalRuntime ==
  /\ phase = "handoff"
  /\ handoffDone = TRUE
  /\ phase' = "post_handoff"
  /\ actor' = "normal_entry"
  /\ imageExecuted' = TRUE
  /\ lastOp' = "exec_normal"
  /\ UNCHANGED <<imageMapped, handoffDone>>

IllegalPostHandoffMap ==
  /\ AllowIllegalPostHandoffMap = TRUE
  /\ phase = "post_handoff"
  /\ handoffDone = TRUE
  /\ phase' = "mapping"
  /\ actor' = "normal_entry"
  /\ lastOp' = "illegal_map"
  /\ UNCHANGED <<imageMapped, imageExecuted, handoffDone>>

Next ==
  \/ PlanStep
  \/ PrefetchBytes
  \/ MapInitialImage
  \/ MappingFailure
  \/ RetryFromFailure
  \/ PerformHandoff
  \/ EnterNormalRuntime
  \/ IllegalPostHandoffMap
  \/ UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in {"entry", "prefetch", "mapping", "ready", "failure", "handoff", "post_handoff"}
  /\ actor \in {"pure_plan", "prefetcher", "startup_adapter", "normal_entry"}
  /\ imageMapped \in BOOLEAN
  /\ imageExecuted \in BOOLEAN
  /\ handoffDone \in BOOLEAN

OnlyStartupAdapterMapsBeforeHandoff ==
  (lastOp = "map_initial_image") => (actor = "startup_adapter" /\ handoffDone = FALSE)

NoPostHandoffReentryIntoEarlyMapping ==
  handoffDone => (phase \in {"handoff", "post_handoff"} /\ lastOp # "illegal_map")

PrefetchNeverExecutesImage ==
  (phase = "prefetch" \/ actor = "prefetcher") => imageExecuted = FALSE

=============================================================================
