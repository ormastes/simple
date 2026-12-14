---- MODULE AsyncLoanBoundary ----
EXTENDS Naturals
CONSTANTS Tasks
VARIABLES phase, activeLoans
vars == <<phase, activeLoans>>

Init ==
    /\ phase = [t \in Tasks |-> "Running"]
    /\ activeLoans = [t \in Tasks |-> 0]

BeginShortLoan(t) ==
    /\ phase[t] = "Running"
    /\ activeLoans[t] < 2
    /\ activeLoans' = [activeLoans EXCEPT ![t] = activeLoans[t] + 1]
    /\ UNCHANGED phase

EndShortLoan(t) ==
    /\ phase[t] = "Running"
    /\ activeLoans[t] > 0
    /\ activeLoans' = [activeLoans EXCEPT ![t] = activeLoans[t] - 1]
    /\ UNCHANGED phase

Suspend(t) ==
    /\ phase[t] = "Running"
    /\ activeLoans[t] = 0
    /\ phase' = [phase EXCEPT ![t] = "Suspended"]
    /\ UNCHANGED activeLoans

Resume(t) ==
    /\ phase[t] = "Suspended"
    /\ phase' = [phase EXCEPT ![t] = "Running"]
    /\ UNCHANGED activeLoans

Next ==
    \/ \E t \in Tasks : BeginShortLoan(t) \/ EndShortLoan(t) \/ Suspend(t) \/ Resume(t)
    \/ UNCHANGED vars

TypeOK ==
    /\ phase \in [Tasks -> {"Running", "Suspended"}]
    /\ activeLoans \in [Tasks -> 0..2]

NoLoanAcrossSuspend ==
    \A t \in Tasks : (phase[t] = "Suspended") => (activeLoans[t] = 0)

Spec == Init /\ [][Next]_vars
====
