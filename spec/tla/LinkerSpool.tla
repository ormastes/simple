---- MODULE LinkerSpool ----
EXTENDS Naturals, FiniteSets
CONSTANTS Objects
VARIABLES available, outputCommitted
vars == <<available, outputCommitted>>

Init ==
    /\ available = {}
    /\ outputCommitted = FALSE

EmitObject(o) ==
    /\ o \in Objects
    /\ available' = available \cup {o}
    /\ UNCHANGED outputCommitted

CommitLink ==
    /\ available = Objects
    /\ ~outputCommitted
    /\ outputCommitted' = TRUE
    /\ UNCHANGED available

Next ==
    \/ \E o \in Objects : EmitObject(o)
    \/ CommitLink
    \/ UNCHANGED vars

TypeOK ==
    /\ available \subseteq Objects
    /\ outputCommitted \in BOOLEAN

NoPartialLinkCommit ==
    outputCommitted => (available = Objects)

Spec == Init /\ [][Next]_vars
====
