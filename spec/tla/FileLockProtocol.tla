---- MODULE FileLockProtocol ----
EXTENDS Naturals, FiniteSets
CONSTANTS Clients, NoClient, MaxEpoch
VARIABLES lockOwner, lockEpoch, clientEpoch, procState
vars == <<lockOwner, lockEpoch, clientEpoch, procState>>

Init == /\ lockOwner = NoClient
        /\ lockEpoch = 0
        /\ clientEpoch = [c \in Clients |-> 0]
        /\ procState = [c \in Clients |-> "Alive"]

AcquireAtomic(c) == /\ procState[c] = "Alive"
                    /\ lockOwner = NoClient
                    /\ lockEpoch < MaxEpoch
                    /\ lockOwner' = c
                    /\ lockEpoch' = lockEpoch + 1
                    /\ clientEpoch' = [clientEpoch EXCEPT ![c] = lockEpoch + 1]
                    /\ UNCHANGED procState

ReleaseOwn(c) == /\ procState[c] = "Alive"
                 /\ lockOwner = c
                 /\ clientEpoch[c] = lockEpoch
                 /\ lockOwner' = NoClient
                 /\ UNCHANGED <<lockEpoch, clientEpoch, procState>>

StopProc(c) == /\ procState[c] = "Alive"
               /\ procState' = [procState EXCEPT ![c] = "Stopped"]
               /\ UNCHANGED <<lockOwner, lockEpoch, clientEpoch>>

DieProc(c) == /\ procState[c] \in {"Alive", "Stopped"}
              /\ procState' = [procState EXCEPT ![c] = "Dead"]
              /\ UNCHANGED <<lockOwner, lockEpoch, clientEpoch>>

ReclaimDeadLock(c) == /\ procState[c] = "Alive"
                      /\ lockOwner # NoClient
                      /\ procState[lockOwner] = "Dead"
                      /\ lockOwner' = NoClient
                      /\ UNCHANGED <<lockEpoch, clientEpoch, procState>>

Work == \E c \in Clients :
            AcquireAtomic(c) \/ ReleaseOwn(c) \/ StopProc(c) \/ DieProc(c) \/ ReclaimDeadLock(c)
Next == Work \/ UNCHANGED vars
TypeOK == lockEpoch \in 0..MaxEpoch
MutualExclusion == \A c1, c2 \in Clients :
    (clientEpoch[c1] = lockEpoch /\ lockOwner = c1 /\ clientEpoch[c2] = lockEpoch /\ lockOwner = c2) => c1 = c2
NoStaleRelease == \A c \in Clients : lockOwner = c => clientEpoch[c] = lockEpoch
ReclaimGuardSafety == \A c \in Clients :
    (lockOwner = c /\ procState[c] \in {"Alive", "Stopped"}) => clientEpoch[c] = lockEpoch
Spec == Init /\ [][Next]_vars
====
