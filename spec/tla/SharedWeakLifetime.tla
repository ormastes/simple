---- MODULE SharedWeakLifetime ----
EXTENDS Naturals
CONSTANTS MaxStrong
VARIABLES strongCount, weakAlive, freed, resurrected
vars == <<strongCount, weakAlive, freed, resurrected>>

Init ==
    /\ strongCount = 1
    /\ weakAlive = TRUE
    /\ freed = FALSE
    /\ resurrected = FALSE

Retain ==
    /\ strongCount > 0
    /\ ~freed
    /\ strongCount < MaxStrong
    /\ strongCount' = strongCount + 1
    /\ UNCHANGED <<weakAlive, freed, resurrected>>

Release ==
    /\ strongCount > 0
    /\ strongCount' = strongCount - 1
    /\ freed' = (strongCount - 1 = 0)
    /\ UNCHANGED <<weakAlive, resurrected>>

Upgrade ==
    /\ strongCount > 0
    /\ ~freed
    /\ strongCount < MaxStrong
    /\ strongCount' = strongCount + 1
    /\ UNCHANGED <<weakAlive, freed, resurrected>>

Next == Retain \/ Release \/ Upgrade \/ UNCHANGED vars

TypeOK ==
    /\ strongCount \in 0..MaxStrong
    /\ weakAlive \in BOOLEAN
    /\ freed \in BOOLEAN
    /\ resurrected \in BOOLEAN

NoResurrectionAfterDrop ==
    freed => (strongCount = 0 /\ ~resurrected)

Spec == Init /\ [][Next]_vars
====
