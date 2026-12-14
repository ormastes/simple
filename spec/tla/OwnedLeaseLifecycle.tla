---- MODULE OwnedLeaseLifecycle ----
EXTENDS Naturals
CONSTANTS MaxEpoch
VARIABLES ownerEpoch, viewActive, viewEpoch, released
vars == <<ownerEpoch, viewActive, viewEpoch, released>>

Init ==
    /\ ownerEpoch = 1
    /\ viewActive = FALSE
    /\ viewEpoch = 0
    /\ released = FALSE

BeginAccess ==
    /\ ~released
    /\ ~viewActive
    /\ ownerEpoch < MaxEpoch
    /\ ownerEpoch' = ownerEpoch + 1
    /\ viewEpoch' = ownerEpoch + 1
    /\ viewActive' = TRUE
    /\ UNCHANGED released

EndAccess ==
    /\ viewActive
    /\ viewActive' = FALSE
    /\ UNCHANGED <<ownerEpoch, viewEpoch, released>>

ReleaseOwner ==
    /\ ~released
    /\ ~viewActive
    /\ released' = TRUE
    /\ UNCHANGED <<ownerEpoch, viewActive, viewEpoch>>

Next == BeginAccess \/ EndAccess \/ ReleaseOwner \/ UNCHANGED vars

TypeOK ==
    /\ ownerEpoch \in 1..MaxEpoch
    /\ viewEpoch \in 0..MaxEpoch
    /\ viewActive \in BOOLEAN
    /\ released \in BOOLEAN

NoStaleLeaseView ==
    viewActive => (~released /\ viewEpoch = ownerEpoch)

Spec == Init /\ [][Next]_vars
====
