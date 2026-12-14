---- MODULE InterpreterJitTransition ----
EXTENDS Naturals
CONSTANTS MaxVal
VARIABLES activeEngine, interpState, jitState, codeEpoch
vars == <<activeEngine, interpState, jitState, codeEpoch>>

Init ==
    /\ activeEngine = "Interpreter"
    /\ interpState = 0
    /\ jitState = 0
    /\ codeEpoch = 1

StepInterp ==
    /\ activeEngine = "Interpreter"
    /\ interpState < MaxVal
    /\ interpState' = interpState + 1
    /\ UNCHANGED <<activeEngine, jitState, codeEpoch>>

EnterJit ==
    /\ activeEngine = "Interpreter"
    /\ jitState' = interpState
    /\ activeEngine' = "Jit"
    /\ UNCHANGED <<interpState, codeEpoch>>

StepJit ==
    /\ activeEngine = "Jit"
    /\ jitState < MaxVal
    /\ jitState' = jitState + 1
    /\ UNCHANGED <<activeEngine, interpState, codeEpoch>>

ExitToInterp ==
    /\ activeEngine = "Jit"
    /\ interpState' = jitState
    /\ activeEngine' = "Interpreter"
    /\ UNCHANGED <<jitState, codeEpoch>>

Next == StepInterp \/ EnterJit \/ StepJit \/ ExitToInterp \/ UNCHANGED vars

TypeOK ==
    /\ activeEngine \in {"Interpreter", "Jit"}
    /\ interpState \in 0..MaxVal
    /\ jitState \in 0..MaxVal
    /\ codeEpoch \in 1..4

TransitionStateEquivalent ==
    (activeEngine = "Jit") => (jitState >= interpState)

Spec == Init /\ [][Next]_vars
====
