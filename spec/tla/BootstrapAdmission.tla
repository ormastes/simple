---- MODULE BootstrapAdmission ----
EXTENDS Naturals
CONSTANTS Phases
VARIABLES phase, hasTests, promoted
vars == <<phase, hasTests, promoted>>

Init ==
    /\ phase = 1
    /\ hasTests = FALSE
    /\ promoted = FALSE

AdvancePhase(nextP) ==
    /\ nextP = phase + 1
    /\ nextP <= 4
    /\ phase' = nextP
    /\ UNCHANGED <<hasTests, promoted>>

RecordTests ==
    /\ phase >= 3
    /\ hasTests' = TRUE
    /\ UNCHANGED <<phase, promoted>>

Promote ==
    /\ phase = 4
    /\ hasTests
    /\ promoted' = TRUE
    /\ UNCHANGED <<phase, hasTests>>

Next ==
    \/ \E p \in Phases : AdvancePhase(p)
    \/ RecordTests
    \/ Promote
    \/ UNCHANGED vars

TypeOK ==
    /\ phase \in Phases
    /\ hasTests \in BOOLEAN
    /\ promoted \in BOOLEAN

NoPhaseIdentityBypass ==
    promoted => (phase = 4 /\ hasTests)

Spec == Init /\ [][Next]_vars
====
