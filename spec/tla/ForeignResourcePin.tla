---- MODULE ForeignResourcePin ----
EXTENDS Naturals
CONSTANTS Resources, MaxPin
VARIABLES alive, pinCount, closed
vars == <<alive, pinCount, closed>>

Init ==
    /\ alive = [r \in Resources |-> TRUE]
    /\ pinCount = [r \in Resources |-> 0]
    /\ closed = [r \in Resources |-> FALSE]

AcquirePin(r) ==
    /\ alive[r]
    /\ ~closed[r]
    /\ pinCount[r] < MaxPin
    /\ pinCount' = [pinCount EXCEPT ![r] = pinCount[r] + 1]
    /\ UNCHANGED <<alive, closed>>

ReleasePin(r) ==
    /\ pinCount[r] > 0
    /\ pinCount' = [pinCount EXCEPT ![r] = pinCount[r] - 1]
    /\ UNCHANGED <<alive, closed>>

CloseResource(r) ==
    /\ alive[r]
    /\ pinCount[r] = 0
    /\ ~closed[r]
    /\ alive' = [alive EXCEPT ![r] = FALSE]
    /\ closed' = [closed EXCEPT ![r] = TRUE]
    /\ UNCHANGED pinCount

Next ==
    \/ \E r \in Resources : AcquirePin(r) \/ ReleasePin(r) \/ CloseResource(r)
    \/ UNCHANGED vars

TypeOK ==
    /\ alive \in [Resources -> BOOLEAN]
    /\ closed \in [Resources -> BOOLEAN]
    /\ pinCount \in [Resources -> 0..MaxPin]

LiveResourceWhilePinned ==
    \A r \in Resources : (pinCount[r] > 0) => (alive[r] /\ ~closed[r])

Spec == Init /\ [][Next]_vars
====
