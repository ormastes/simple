---- MODULE ShortBorrowLease ----
EXTENDS Naturals, FiniteSets
CONSTANTS Owners, Loans, MaxEpoch
VARIABLES ownerAlive, activeLoans, loanEpoch, epochCounter
vars == <<ownerAlive, activeLoans, loanEpoch, epochCounter>>

Init ==
    /\ ownerAlive = [o \in Owners |-> TRUE]
    /\ activeLoans = [o \in Owners |-> {}]
    /\ loanEpoch = [l \in Loans |-> 0]
    /\ epochCounter = 1

AcquireShared(o, l) ==
    /\ ownerAlive[o]
    /\ epochCounter <= MaxEpoch
    /\ l \notin activeLoans[o]
    /\ activeLoans' = [activeLoans EXCEPT ![o] = activeLoans[o] \cup {l}]
    /\ loanEpoch' = [loanEpoch EXCEPT ![l] = epochCounter]
    /\ epochCounter' = epochCounter + 1
    /\ UNCHANGED ownerAlive

EndLoan(o, l) ==
    /\ l \in activeLoans[o]
    /\ activeLoans' = [activeLoans EXCEPT ![o] = activeLoans[o] \ {l}]
    /\ loanEpoch' = [loanEpoch EXCEPT ![l] = 0]
    /\ UNCHANGED <<ownerAlive, epochCounter>>

DropOwner(o) ==
    /\ ownerAlive[o]
    /\ activeLoans[o] = {}
    /\ ownerAlive' = [ownerAlive EXCEPT ![o] = FALSE]
    /\ UNCHANGED <<activeLoans, loanEpoch, epochCounter>>

Next ==
    \/ \E o \in Owners, l \in Loans : AcquireShared(o, l) \/ EndLoan(o, l)
    \/ \E o \in Owners : DropOwner(o)
    \/ UNCHANGED vars

TypeOK ==
    /\ ownerAlive \in [Owners -> BOOLEAN]
    /\ activeLoans \in [Owners -> SUBSET Loans]
    /\ epochCounter \in 1..(MaxEpoch + 1)

NoConflictingLoans ==
    \A o \in Owners : (~ownerAlive[o]) => (activeLoans[o] = {})

Spec == Init /\ [][Next]_vars
====
