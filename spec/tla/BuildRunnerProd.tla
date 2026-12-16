---- MODULE BuildRunnerProd ----
EXTENDS Naturals, FiniteSets
CONSTANTS Tasks, Workers, NoWorker, MaxEpoch, MaxRetries, Deps
VARIABLES state, owner, taskEpoch, globalEpoch, retries, publishedEpoch, activeCache, evictedTasks
vars == <<state, owner, taskEpoch, globalEpoch, retries, publishedEpoch, activeCache, evictedTasks>>
ExampleDeps == [t \in Tasks |-> IF t = 3 THEN {1, 2} ELSE {}]

Init == /\ state = [t \in Tasks |-> "Pending"]
        /\ owner = [t \in Tasks |-> NoWorker]
        /\ taskEpoch = [t \in Tasks |-> 0]
        /\ globalEpoch = 1
        /\ retries = [t \in Tasks |-> 0]
        /\ publishedEpoch = [t \in Tasks |-> 0]
        /\ activeCache = {}
        /\ evictedTasks = {}

Ready(t) == \A d \in Deps[t] : state[d] = "Published"
Free(w) == \A t \in Tasks : owner[t] # w

Start(t, w) == /\ state[t] = "Pending"
               /\ Ready(t)
               /\ Free(w)
               /\ globalEpoch <= MaxEpoch
               /\ state' = [state EXCEPT ![t] = "Running"]
               /\ owner' = [owner EXCEPT ![t] = w]
               /\ taskEpoch' = [taskEpoch EXCEPT ![t] = globalEpoch]
               /\ globalEpoch' = globalEpoch + 1
               /\ UNCHANGED <<retries, publishedEpoch, activeCache, evictedTasks>>

Publish(t) == /\ state[t] = "Running"
              /\ Ready(t)
              /\ taskEpoch[t] > publishedEpoch[t]
              /\ state' = [state EXCEPT ![t] = "Published"]
              /\ owner' = [owner EXCEPT ![t] = NoWorker]
              /\ publishedEpoch' = [publishedEpoch EXCEPT ![t] = taskEpoch[t]]
              /\ activeCache' = activeCache \cup {t}
              /\ evictedTasks' = evictedTasks \ {t}
              /\ UNCHANGED <<taskEpoch, globalEpoch, retries>>

RetryOrExhaust(t) == /\ state[t] = "Running"
                     /\ owner' = [owner EXCEPT ![t] = NoWorker]
                     /\ IF retries[t] < MaxRetries /\ globalEpoch <= MaxEpoch
                        THEN /\ state' = [state EXCEPT ![t] = "Pending"]
                             /\ retries' = [retries EXCEPT ![t] = retries[t] + 1]
                        ELSE /\ state' = [state EXCEPT ![t] = "Failed"]
                             /\ UNCHANGED retries
                     /\ UNCHANGED <<taskEpoch, globalEpoch, publishedEpoch, activeCache, evictedTasks>>

WorkerCrash(w) == /\ \E t \in Tasks : owner[t] = w /\ state[t] = "Running"
                  /\ owner' = [t \in Tasks |-> IF owner[t] = w THEN NoWorker ELSE owner[t]]
                  /\ state' = [t \in Tasks |->
                                  IF owner[t] = w /\ state[t] = "Running"
                                  THEN IF retries[t] < MaxRetries /\ globalEpoch <= MaxEpoch
                                       THEN "Pending"
                                       ELSE "Failed"
                                  ELSE state[t]]
                  /\ retries' = [t \in Tasks |->
                                  IF owner[t] = w /\ state[t] = "Running" /\ retries[t] < MaxRetries /\ globalEpoch <= MaxEpoch
                                  THEN retries[t] + 1
                                  ELSE retries[t]]
                  /\ UNCHANGED <<taskEpoch, globalEpoch, publishedEpoch, activeCache, evictedTasks>>

Cancel(t) == /\ state[t] = "Pending"
             /\ ((\E d \in Deps[t] : state[d] \in {"Failed", "Cancelled"}) \/ globalEpoch > MaxEpoch)
             /\ state' = [state EXCEPT ![t] = "Cancelled"]
             /\ UNCHANGED <<owner, taskEpoch, globalEpoch, retries, publishedEpoch, activeCache, evictedTasks>>

EvictCache(t) == /\ t \notin activeCache
                 /\ state[t] # "Published"
                 /\ t \notin evictedTasks
                 /\ evictedTasks' = evictedTasks \cup {t}
                 /\ UNCHANGED <<state, owner, taskEpoch, globalEpoch, retries, publishedEpoch, activeCache>>

Work == \/ \E t \in Tasks, w \in Workers : Start(t, w)
        \/ \E w \in Workers : WorkerCrash(w)
        \/ \E t \in Tasks : Publish(t) \/ RetryOrExhaust(t) \/ Cancel(t) \/ EvictCache(t)

Terminal == \A t \in Tasks : state[t] \in {"Published", "Failed", "Cancelled"}
Next == Work \/ (Terminal /\ UNCHANGED vars)
NoInvalidPublication == \A t \in Tasks : state[t] = "Published" => Ready(t)
NoStalePublication == \A t \in Tasks : state[t] = "Published" => publishedEpoch[t] = taskEpoch[t]
SingleOwner == \A w \in Workers : Cardinality({t \in Tasks : owner[t] = w}) <= 1
MonotonicBatchPass == \A t \in Tasks : state[t] = "Published" => publishedEpoch[t] > 0
NoEvictActiveSessionEntries == (activeCache \cap evictedTasks) = {}
TypeOK == globalEpoch >= 1
UniqueActiveClaim == SingleOwner /\ NoInvalidPublication
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)
Completion == <>Terminal
====
