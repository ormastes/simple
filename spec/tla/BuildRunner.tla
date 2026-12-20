---- MODULE BuildRunner ----
EXTENDS Naturals, FiniteSets
CONSTANTS Tasks, Workers, NoWorker, Deps
VARIABLES state, owner
vars == <<state, owner>>
ExampleDeps == [t \in Tasks |-> IF t = 3 THEN {1, 2} ELSE {}]
Init == /\ state = [t \in Tasks |-> "Pending"]
        /\ owner = [t \in Tasks |-> NoWorker]
Ready(t) == \A d \in Deps[t] : state[d] = "Published"
Free(w) == \A t \in Tasks : owner[t] # w
Start(t, w) == /\ state[t] = "Pending"
               /\ Ready(t)
               /\ Free(w)
               /\ state' = [state EXCEPT ![t] = "Running"]
               /\ owner' = [owner EXCEPT ![t] = w]
Publish(t) == /\ state[t] = "Running"
              /\ Ready(t)
              /\ state' = [state EXCEPT ![t] = "Published"]
              /\ owner' = [owner EXCEPT ![t] = NoWorker]
Fail(t) == /\ state[t] = "Running"
           /\ state' = [state EXCEPT ![t] = "Failed"]
           /\ owner' = [owner EXCEPT ![t] = NoWorker]
Cancel(t) == /\ state[t] = "Pending"
             /\ \E d \in Deps[t] : state[d] \in {"Failed", "Cancelled"}
             /\ state' = [state EXCEPT ![t] = "Cancelled"]
             /\ UNCHANGED owner
Work == \/ \E t \in Tasks, w \in Workers : Start(t,w)
        \/ \E t \in Tasks : Publish(t) \/ Fail(t) \/ Cancel(t)
Terminal == \A t \in Tasks : state[t] \in {"Published", "Failed", "Cancelled"}
Next == Work \/ (Terminal /\ UNCHANGED vars)
TypeOK == /\ state \in [Tasks -> {"Pending", "Running", "Published", "Failed", "Cancelled"}]
          /\ owner \in [Tasks -> (Workers \cup {NoWorker})]
NoInvalidPublication == \A t \in Tasks : state[t] = "Published" => Ready(t)
OwnerMatchesState == \A t \in Tasks : (owner[t] # NoWorker) <=> (state[t] = "Running")
SingleOwner == \A w \in Workers : Cardinality({t \in Tasks : owner[t] = w}) <= 1
UniqueActiveClaim == SingleOwner /\ NoInvalidPublication
NoStuckNonterminal == Terminal \/ ENABLED Work
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)
Completion == <>Terminal
====
