---- MODULE FileLockProtocol ----
EXTENDS Naturals, FiniteSets
CONSTANTS Clients, NoClient, MaxEpoch
VARIABLES lockOwner, lockEpoch, clientEpoch
vars == <<lockOwner, lockEpoch, clientEpoch>>

Init == /\ lockOwner = NoClient
        /\ lockEpoch = 0
        /\ clientEpoch = [c \in Clients |-> 0]

AcquireAtomic(c) == /\ lockOwner = NoClient
                    /\ lockEpoch < MaxEpoch
                    /\ lockOwner' = c
                    /\ lockEpoch' = lockEpoch + 1
                    /\ clientEpoch' = [clientEpoch EXCEPT ![c] = lockEpoch + 1]

ReleaseOwn(c) == /\ lockOwner = c
                 /\ clientEpoch[c] = lockEpoch
                 /\ lockOwner' = NoClient
                 /\ UNCHANGED <<lockEpoch, clientEpoch>>

Work == \E c \in Clients : AcquireAtomic(c) \/ ReleaseOwn(c)
Next == Work \/ UNCHANGED vars
MutualExclusion == \A c1, c2 \in Clients :
    (clientEpoch[c1] = lockEpoch /\ lockOwner = c1 /\ clientEpoch[c2] = lockEpoch /\ lockOwner = c2) => c1 = c2
NoStaleRelease == \A c \in Clients : lockOwner = c => clientEpoch[c] = lockEpoch
Spec == Init /\ [][Next]_vars
====
