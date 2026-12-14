------------------------ MODULE WmFocusCaptureQueue ------------------------
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Windows, MaxQueue, EdgeReserve, MaxGen

VARIABLES
    liveWindows,
    focusedWin,
    capturedWin,
    presentedGen,
    windowGen,
    queueDepth,
    reservedEdges,
    overflowResyncPending

vars == <<liveWindows, focusedWin, capturedWin, presentedGen, windowGen,
          queueDepth, reservedEdges, overflowResyncPending>>

NullWin == 0

TypeOK ==
    /\ liveWindows \subseteq Windows
    /\ focusedWin \in Windows \cup {NullWin}
    /\ capturedWin \in Windows \cup {NullWin}
    /\ windowGen \in [Windows -> 1..MaxGen]
    /\ presentedGen \in [Windows -> 0..MaxGen]
    /\ queueDepth \in 0..MaxQueue
    /\ reservedEdges \in 0..EdgeReserve
    /\ overflowResyncPending \in BOOLEAN

CaptureImpliesLiveWindow ==
    (capturedWin # NullWin) => (capturedWin \in liveWindows)

FocusImpliesLiveWindow ==
    (focusedWin # NullWin) => (focusedWin \in liveWindows)

NoStaleGenerationPresented ==
    \A w \in Windows : presentedGen[w] <= windowGen[w]

DiscreteEdgeCapacityPreserved ==
    reservedEdges <= queueDepth /\ queueDepth <= MaxQueue

DisconnectedClientOwnsNothing ==
    \A w \in Windows \ liveWindows : capturedWin # w /\ focusedWin # w

Init ==
    /\ liveWindows = {}
    /\ focusedWin = NullWin
    /\ capturedWin = NullWin
    /\ windowGen = [w \in Windows |-> 1]
    /\ presentedGen = [w \in Windows |-> 0]
    /\ queueDepth = 0
    /\ reservedEdges = 0
    /\ overflowResyncPending = FALSE

OpenWindow(w) ==
    /\ w \in Windows \ liveWindows
    /\ liveWindows' = liveWindows \cup {w}
    /\ focusedWin' = IF focusedWin = NullWin THEN w ELSE focusedWin
    /\ UNCHANGED <<capturedWin, presentedGen, windowGen, queueDepth,
                 reservedEdges, overflowResyncPending>>

CloseWindowOrDisconnect(w) ==
    /\ w \in liveWindows
    /\ liveWindows' = liveWindows \ {w}
    /\ capturedWin' = IF capturedWin = w THEN NullWin ELSE capturedWin
    /\ focusedWin' = IF focusedWin = w THEN NullWin ELSE focusedWin
    /\ UNCHANGED <<presentedGen, windowGen, queueDepth, reservedEdges, overflowResyncPending>>

PointerDown(w) ==
    /\ w \in liveWindows
    /\ capturedWin = NullWin
    /\ reservedEdges < EdgeReserve
    /\ queueDepth < MaxQueue
    /\ capturedWin' = w
    /\ focusedWin' = w
    /\ reservedEdges' = reservedEdges + 1
    /\ queueDepth' = queueDepth + 1
    /\ UNCHANGED <<liveWindows, presentedGen, windowGen, overflowResyncPending>>

PointerMoveCoalesce ==
    /\ capturedWin \in liveWindows
    /\ queueDepth <= MaxQueue
    /\ UNCHANGED vars

PointerUp ==
    /\ capturedWin # NullWin
    /\ capturedWin' = NullWin
    /\ reservedEdges' = IF reservedEdges > 0 THEN reservedEdges - 1 ELSE 0
    /\ queueDepth' = IF queueDepth > 0 THEN queueDepth - 1 ELSE 0
    /\ UNCHANGED <<liveWindows, focusedWin, presentedGen, windowGen, overflowResyncPending>>

DeviceOverflowResync ==
    /\ capturedWin' = NullWin
    /\ overflowResyncPending' = FALSE
    /\ queueDepth' = reservedEdges
    /\ UNCHANGED <<liveWindows, focusedWin, presentedGen, windowGen, reservedEdges>>

AdmitFrame(w, gen) ==
    /\ w \in liveWindows
    /\ gen <= windowGen[w]
    /\ gen >= presentedGen[w]
    /\ presentedGen' = [presentedGen EXCEPT ![w] = gen]
    /\ UNCHANGED <<liveWindows, focusedWin, capturedWin, windowGen,
                 queueDepth, reservedEdges, overflowResyncPending>>

BumpGeneration(w) ==
    /\ w \in liveWindows
    /\ windowGen[w] < MaxGen
    /\ windowGen' = [windowGen EXCEPT ![w] = @ + 1]
    /\ UNCHANGED <<liveWindows, focusedWin, capturedWin, presentedGen,
                 queueDepth, reservedEdges, overflowResyncPending>>

Next ==
    \/ \E w \in Windows : OpenWindow(w)
    \/ \E w \in Windows : CloseWindowOrDisconnect(w)
    \/ \E w \in Windows : PointerDown(w)
    \/ PointerMoveCoalesce
    \/ PointerUp
    \/ DeviceOverflowResync
    \/ \E w \in Windows, g \in 1..MaxGen : AdmitFrame(w, g)
    \/ \E w \in Windows : BumpGeneration(w)

Spec == Init /\ [][Next]_vars /\ WF_vars(PointerUp)

EventualCaptureRelease ==
    []((capturedWin # NullWin) => <>(capturedWin = NullWin))

=============================================================================
