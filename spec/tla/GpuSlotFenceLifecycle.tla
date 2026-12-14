------------------------ MODULE GpuSlotFenceLifecycle ------------------------
EXTENDS Naturals

CONSTANTS Slots, MaxEpoch

VARIABLES
    slotState,
    consumerRefs,
    daemonEpoch,
    slotEpoch,
    fenceSignaled

vars == <<slotState, consumerRefs, daemonEpoch, slotEpoch, fenceSignaled>>

States == {"Free", "Encoding", "Submitted", "Completed", "Presented", "Retired"}

TypeOK ==
    /\ slotState \in [Slots -> States]
    /\ consumerRefs \in [Slots -> 0..2]
    /\ daemonEpoch \in 1..MaxEpoch
    /\ slotEpoch \in [Slots -> 1..MaxEpoch]
    /\ fenceSignaled \in [Slots -> BOOLEAN]

NoSlotReuseBeforeRetirement ==
    \A s \in Slots :
        (slotState[s] \in {"Encoding", "Submitted", "Completed", "Presented"})
            => (consumerRefs[s] > 0)

FenceCompletionPrecedesPresent ==
    \A s \in Slots :
        (slotState[s] \in {"Completed", "Presented"}) => fenceSignaled[s]

NoStaleEpochCompletionAccepted ==
    \A s \in Slots :
        (slotState[s] = "Presented") => (slotEpoch[s] = daemonEpoch)

Init ==
    /\ slotState = [s \in Slots |-> "Free"]
    /\ consumerRefs = [s \in Slots |-> 0]
    /\ daemonEpoch = 1
    /\ slotEpoch = [s \in Slots |-> 1]
    /\ fenceSignaled = [s \in Slots |-> FALSE]

AcquireSlot(s) ==
    /\ slotState[s] \in {"Free", "Retired"}
    /\ consumerRefs[s] = 0
    /\ slotState' = [slotState EXCEPT ![s] = "Encoding"]
    /\ consumerRefs' = [consumerRefs EXCEPT ![s] = 2]
    /\ slotEpoch' = [slotEpoch EXCEPT ![s] = daemonEpoch]
    /\ fenceSignaled' = [fenceSignaled EXCEPT ![s] = FALSE]
    /\ UNCHANGED daemonEpoch

SubmitSlot(s) ==
    /\ slotState[s] = "Encoding"
    /\ slotState' = [slotState EXCEPT ![s] = "Submitted"]
    /\ UNCHANGED <<consumerRefs, daemonEpoch, slotEpoch, fenceSignaled>>

SignalFence(s) ==
    /\ slotState[s] = "Submitted"
    /\ slotEpoch[s] = daemonEpoch
    /\ fenceSignaled' = [fenceSignaled EXCEPT ![s] = TRUE]
    /\ slotState' = [slotState EXCEPT ![s] = "Completed"]
    /\ UNCHANGED <<consumerRefs, daemonEpoch, slotEpoch>>

PresentSlot(s) ==
    /\ slotState[s] = "Completed"
    /\ fenceSignaled[s]
    /\ slotEpoch[s] = daemonEpoch
    /\ consumerRefs[s] >= 1
    /\ slotState' = [slotState EXCEPT ![s] = "Presented"]
    /\ consumerRefs' = [consumerRefs EXCEPT ![s] = @ - 1]
    /\ UNCHANGED <<daemonEpoch, slotEpoch, fenceSignaled>>

ReleaseConsumer(s) ==
    /\ slotState[s] \in {"Encoding", "Submitted", "Completed", "Presented"}
    /\ consumerRefs[s] > 0
    /\ LET nextRefs == consumerRefs[s] - 1
       IN /\ consumerRefs' = [consumerRefs EXCEPT ![s] = nextRefs]
          /\ slotState' = [slotState EXCEPT ![s] = IF nextRefs = 0 THEN "Retired" ELSE @]
    /\ UNCHANGED <<daemonEpoch, slotEpoch, fenceSignaled>>

DaemonCrashRestart ==
    /\ daemonEpoch < MaxEpoch
    /\ daemonEpoch' = daemonEpoch + 1
    /\ slotState' = [s \in Slots |-> "Free"]
    /\ consumerRefs' = [s \in Slots |-> 0]
    /\ slotEpoch' = [s \in Slots |-> daemonEpoch + 1]
    /\ fenceSignaled' = [s \in Slots |-> FALSE]

Next ==
    \/ \E s \in Slots : AcquireSlot(s)
    \/ \E s \in Slots : SubmitSlot(s)
    \/ \E s \in Slots : SignalFence(s)
    \/ \E s \in Slots : PresentSlot(s)
    \/ \E s \in Slots : ReleaseConsumer(s)
    \/ DaemonCrashRestart

Spec == Init /\ [][Next]_vars /\ WF_vars(\E s \in Slots : ReleaseConsumer(s))

EventualSlotRetirement ==
    [](\A s \in Slots : (consumerRefs[s] > 0) => <>(consumerRefs[s] = 0))

=============================================================================
