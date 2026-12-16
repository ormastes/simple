---- MODULE CachePublication ----
EXTENDS Naturals
CONSTANTS Workers, ReVS
VARIABLES headRev, shownRev, capturedRev, workerDone
vars == <<headRev, shownRev, capturedRev, workerDone>>

Init ==
    /\ headRev = 1
    /\ shownRev = 0
    /\ capturedRev = [w \in Workers |-> 0]
    /\ workerDone = [w \in Workers |-> FALSE]

StartWorker(w) ==
    /\ capturedRev' = [capturedRev EXCEPT ![w] = headRev]
    /\ workerDone' = [workerDone EXCEPT ![w] = FALSE]
    /\ UNCHANGED <<headRev, shownRev>>

EditHead(r) ==
    /\ r > headRev
    /\ headRev' = r
    /\ shownRev' = 0
    /\ UNCHANGED <<capturedRev, workerDone>>

PublishGuarded(w) ==
    /\ capturedRev[w] = headRev
    /\ shownRev' = capturedRev[w]
    /\ workerDone' = [workerDone EXCEPT ![w] = TRUE]
    /\ UNCHANGED <<headRev, capturedRev>>

Next ==
    \/ \E w \in Workers : StartWorker(w) \/ PublishGuarded(w)
    \/ \E r \in ReVS : EditHead(r)
    \/ UNCHANGED vars

TypeOK ==
    /\ headRev \in ReVS
    /\ shownRev \in (ReVS \cup {0})
    /\ workerDone \in [Workers -> BOOLEAN]

NoStaleCachePublish ==
    (shownRev # 0) => (shownRev = headRev)

Spec == Init /\ [][Next]_vars
====
