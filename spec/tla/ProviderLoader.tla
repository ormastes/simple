---- MODULE ProviderLoader ----
EXTENDS Naturals
CONSTANTS Epochs, AbiValid, MaxHandles
VARIABLES activeEpoch, handles, unloaded, rollbackEpoch
vars == <<activeEpoch, handles, unloaded, rollbackEpoch>>

Init == /\ activeEpoch = 1
        /\ handles = [e \in Epochs |-> 0]
        /\ unloaded = [e \in Epochs |-> FALSE]
        /\ rollbackEpoch = 1

Acquire(e) == /\ e = activeEpoch
              /\ ~unloaded[e]
              /\ handles[e] < MaxHandles
              /\ handles' = [handles EXCEPT ![e] = handles[e] + 1]
              /\ UNCHANGED <<activeEpoch, unloaded, rollbackEpoch>>

Release(e) == /\ handles[e] > 0
              /\ handles' = [handles EXCEPT ![e] = handles[e] - 1]
              /\ UNCHANGED <<activeEpoch, unloaded, rollbackEpoch>>

Activate(e) == /\ e > activeEpoch
               /\ e \in AbiValid
               /\ ~unloaded[e]
               /\ rollbackEpoch' = activeEpoch
               /\ activeEpoch' = e
               /\ UNCHANGED <<handles, unloaded>>

Rollback == /\ activeEpoch # rollbackEpoch
            /\ ~unloaded[rollbackEpoch]
            /\ activeEpoch' = rollbackEpoch
            /\ UNCHANGED <<handles, unloaded, rollbackEpoch>>

Unload(e) == /\ e # activeEpoch
             /\ e # rollbackEpoch
             /\ handles[e] = 0
             /\ ~unloaded[e]
             /\ unloaded' = [unloaded EXCEPT ![e] = TRUE]
             /\ UNCHANGED <<activeEpoch, handles, rollbackEpoch>>

Work == \E e \in Epochs : Acquire(e) \/ Release(e) \/ Activate(e) \/ Unload(e) \/ Rollback
Next == Work \/ UNCHANGED vars
NoUnloadInUse == \A e \in Epochs : unloaded[e] => handles[e] = 0
ActiveNotUnloaded == ~unloaded[activeEpoch]
ActiveAbiValid == activeEpoch \in AbiValid
TypeOK == activeEpoch \in Epochs /\ rollbackEpoch \in Epochs
NeverUnloadActiveGeneration == NoUnloadInUse /\ ActiveNotUnloaded
Spec == Init /\ [][Next]_vars
====
