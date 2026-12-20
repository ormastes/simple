---- MODULE ExtensionLifecycle ----
EXTENDS Naturals, FiniteSets
CONSTANT Guard

Owners == {1, 2}
Generations == 1..2
Requests == 1..3
Owner(r) == IF r = 3 THEN 2 ELSE 1
Capacity == 2

\* Zero denotes no generation. Request IDs are never recycled.
VARIABLES live, prepared, closed, issued, phase, leases, credits, commits, commitAt
vars == <<live, prepared, closed, issued, phase, leases, credits, commits, commitAt>>

Init ==
    /\ live = [o \in Owners |-> 0]
    /\ prepared = [o \in Owners |-> 0]
    /\ closed = {}
    /\ issued = [r \in Requests |-> 0]
    /\ phase = [r \in Requests |-> "unused"]
    /\ leases = [o \in Owners |-> [g \in Generations |-> 0]]
    /\ credits = Capacity
    /\ commits = [r \in Requests |-> 0]
    /\ commitAt = [r \in Requests |-> 0]

\* A provisional generation cannot receive requests. The existing generation
\* remains usable during preparation and survives a failed preparation.
Prepare(o) ==
    /\ o \notin closed
    /\ live[o] < 2
    /\ prepared[o] = 0
    /\ prepared' = [prepared EXCEPT ![o] = live[o] + 1]
    /\ UNCHANGED <<live, closed, issued, phase, leases, credits, commits, commitAt>>

Rollback(o) ==
    /\ prepared[o] # 0
    /\ prepared' = [prepared EXCEPT ![o] = 0]
    /\ UNCHANGED <<live, closed, issued, phase, leases, credits, commits, commitAt>>

\* Old leases retire in place. Only completion or cancellation returns them.
Publish(o) ==
    /\ o \notin closed
    /\ prepared[o] # 0
    /\ live' = [live EXCEPT ![o] = prepared[o]]
    /\ prepared' = [prepared EXCEPT ![o] = 0]
    /\ UNCHANGED <<closed, issued, phase, leases, credits, commits, commitAt>>

Close(o) ==
    /\ o \notin closed
    /\ closed' = closed \cup {o}
    /\ live' = [live EXCEPT ![o] = 0]
    /\ prepared' = [prepared EXCEPT ![o] = 0]
    /\ UNCHANGED <<issued, phase, leases, credits, commits, commitAt>>

Dispatch(r) ==
    LET o == Owner(r) IN
    /\ phase[r] = "unused"
    /\ live[o] # 0
    /\ credits > 0
    /\ issued' = [issued EXCEPT ![r] = live[o]]
    /\ phase' = [phase EXCEPT ![r] = "pending"]
    /\ leases' = [leases EXCEPT ![o][live[o]] = @ + 1]
    /\ credits' = credits - 1
    /\ UNCHANGED <<live, prepared, closed, commits, commitAt>>

Release(r, outcome) ==
    /\ phase[r] = "pending"
    /\ phase' = [phase EXCEPT ![r] = outcome]
    /\ leases' = [leases EXCEPT ![Owner(r)][issued[r]] = @ - 1]
    /\ credits' = credits + 1
    /\ UNCHANGED <<live, prepared, closed, issued>>

Cancel(r) ==
    /\ Release(r, "cancelled")
    /\ UNCHANGED <<commits, commitAt>>

\* Arrival may be delayed across publication, cancellation or close. A replay
\* of a terminal request cannot consume a second lease or commit twice.
Complete(r) ==
    LET current == live[Owner(r)]
        accepted == current # 0 /\ (~Guard \/ issued[r] = current)
    IN
    /\ issued[r] # 0
    /\ IF phase[r] = "pending"
          THEN /\ Release(r, IF accepted THEN "committed" ELSE "refused")
               /\ commits' = [commits EXCEPT ![r] = IF accepted THEN @ + 1 ELSE @]
               /\ commitAt' = [commitAt EXCEPT ![r] = IF accepted THEN current ELSE @]
          ELSE UNCHANGED vars

Next ==
    \/ \E o \in Owners : Prepare(o) \/ Rollback(o) \/ Publish(o) \/ Close(o)
    \/ \E r \in Requests : Dispatch(r) \/ Cancel(r) \/ Complete(r)
    \/ /\ closed = Owners
       /\ credits = Capacity
       /\ UNCHANGED vars

Settle(r) == Cancel(r) \/ Complete(r)

\* Fair delivery or cancellation is an assumption about the environment.
Spec == Init /\ [][Next]_vars /\ \A r \in Requests : WF_vars(Settle(r))

PendingSettles ==
    \A r \in Requests : (phase[r] = "pending") ~> (phase[r] # "pending")

Publication ==
    /\ live \in [Owners -> 0..2]
    /\ prepared \in [Owners -> 0..2]
    /\ \A o \in Owners :
          /\ (o \in closed => live[o] = 0 /\ prepared[o] = 0)
          /\ (prepared[o] # 0 => prepared[o] = live[o] + 1)

Pending == {r \in Requests : phase[r] = "pending"}
Conservation ==
    /\ credits \in 0..Capacity
    /\ credits + Cardinality(Pending) = Capacity
    /\ \A r \in Pending : issued[r] \in Generations
    /\ \A o \in Owners, g \in Generations :
          leases[o][g] = Cardinality({r \in Pending : Owner(r) = o /\ issued[r] = g})

AtMostOnce ==
    \A r \in Requests : commits[r] = (IF phase[r] = "committed" THEN 1 ELSE 0)

\* Compare with the live generation at commit time, never with a later head.
FreshCommit ==
    \A r \in Requests : commits[r] > 0 => commitAt[r] = issued[r] /\ commitAt[r] # 0
====
