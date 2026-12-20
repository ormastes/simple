---- MODULE Publication ----
EXTENDS Naturals
CONSTANT Guard
Workers == {1, 2}
None == 2
VARIABLES head, pending, shown
vars == <<head, pending, shown>>
Init == /\ head = 0 /\ pending = [w \in Workers |-> None] /\ shown = None
Start(w) == /\ pending[w] = None
            /\ pending' = [pending EXCEPT ![w] = head]
            /\ UNCHANGED <<head, shown>>
Edit == /\ head = 0 /\ head' = 1 /\ shown' = None /\ UNCHANGED pending
Finish(w) == /\ pending[w] # None
             /\ shown' = IF ~Guard \/ pending[w] = head THEN pending[w] ELSE shown
             /\ pending' = [pending EXCEPT ![w] = None]
             /\ UNCHANGED head
Next == Edit \/ \E w \in Workers : Start(w) \/ Finish(w)
Spec == Init /\ [][Next]_vars
Fresh == shown = None \/ shown = head
====
