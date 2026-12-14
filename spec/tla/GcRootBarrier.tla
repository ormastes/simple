---- MODULE GcRootBarrier ----
EXTENDS Naturals, FiniteSets
CONSTANTS Objects
VARIABLES roots, live, collecting
vars == <<roots, live, collecting>>

Init ==
    /\ roots = {1}
    /\ live = Objects
    /\ collecting = FALSE

PinRoot(o) ==
    /\ o \in live
    /\ ~collecting
    /\ roots' = roots \cup {o}
    /\ UNCHANGED <<live, collecting>>

CollectStep(o) ==
    /\ o \in live
    /\ o \notin roots
    /\ collecting' = TRUE
    /\ live' = live \ {o}
    /\ UNCHANGED roots

FinishCollect ==
    /\ collecting
    /\ collecting' = FALSE
    /\ UNCHANGED <<roots, live>>

Next ==
    \/ \E o \in Objects : PinRoot(o) \/ CollectStep(o)
    \/ FinishCollect
    \/ UNCHANGED vars

TypeOK ==
    /\ roots \subseteq Objects
    /\ live \subseteq Objects
    /\ collecting \in BOOLEAN

ReachableRootPreserved ==
    roots \subseteq live

Spec == Init /\ [][Next]_vars
====
