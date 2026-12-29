import OwnershipFlow.Core

/-! FV-PIPE-01: Fused vs split pipeline schedules preserve defined results and cleanup order. -/
namespace OwnershipFlow.ScheduleEquivalence

abbrev Value := Nat
abbrev StageId := Nat

structure StageOp where
  id : StageId
  delta : Nat
  succeeds : Bool
  deriving DecidableEq, Repr

structure PipeOutcome where
  value : Option Value
  cleaned : List StageId
  deriving DecidableEq, Repr

def runSplitGo (v : Value) (acquired : List StageId) : List StageOp → PipeOutcome
  | [] => { value := some v, cleaned := acquired }
  | op :: rest =>
    if op.succeeds then
      runSplitGo (v + op.delta) (op.id :: acquired) rest
    else
      { value := none, cleaned := op.id :: acquired }

def runSplit (initial : Value) (ops : List StageOp) : PipeOutcome :=
  runSplitGo initial [] ops

def stepFused (acc : PipeOutcome) (op : StageOp) : PipeOutcome :=
  match acc.value with
  | none => acc
  | some v =>
    if op.succeeds then
      { value := some (v + op.delta), cleaned := op.id :: acc.cleaned }
    else
      { value := none, cleaned := op.id :: acc.cleaned }

def runFusedGo (acc : PipeOutcome) : List StageOp → PipeOutcome
  | [] => acc
  | op :: rest => runFusedGo (stepFused acc op) rest

def runFused (initial : Value) (ops : List StageOp) : PipeOutcome :=
  runFusedGo { value := some initial, cleaned := [] } ops

/-- FV-PIPE-01: Core simulation lemma relating split and fused execution states. -/
theorem fused_go_equals_split_go (v : Value) (acquired : List StageId) (ops : List StageOp) :
    runFusedGo { value := some v, cleaned := acquired } ops =
    runSplitGo v acquired ops := by
  induction ops generalizing v acquired with
  | nil => rfl
  | cons op rest ih =>
    simp only [runFusedGo, stepFused, runSplitGo]
    cases hok : op.succeeds
    · simp only [Bool.false_eq_true, if_false]
      clear ih
      induction rest with
      | nil => rfl
      | cons _ tl iht =>
        simp only [runFusedGo, stepFused]
        exact iht
    · simp only [if_true]
      exact ih (v + op.delta) (op.id :: acquired)

/-- FV-PIPE-01: Fused and split schedules produce identical values and cleanup orders. -/
theorem fused_equals_split_outcome (initial : Value) (ops : List StageOp) :
    runFused initial ops = runSplit initial ops :=
  fused_go_equals_split_go initial [] ops

/-- FV-PIPE-01: Fused and split schedules produce the exact same defined result value. -/
theorem fused_equals_split_result (initial : Value) (ops : List StageOp) :
    (runFused initial ops).value = (runSplit initial ops).value := by
  rw [fused_equals_split_outcome]

/-- FV-PIPE-01: Fused and split schedules produce the exact same reverse cleanup trace. -/
theorem fused_equals_split_cleanup_order (initial : Value) (ops : List StageOp) :
    (runFused initial ops).cleaned = (runSplit initial ops).cleaned := by
  rw [fused_equals_split_outcome]

/-- FV-PIPE-01: Failing stage aborts cleanly with its prefix cleaned in reverse order. -/
theorem failing_stage_stops_and_cleans_prefix (v : Value) (acquired : List StageId)
    (op : StageOp) (rest : List StageOp) (hfail : op.succeeds = false) :
    runSplitGo v acquired (op :: rest) = { value := none, cleaned := op.id :: acquired } := by
  simp [runSplitGo, hfail]

end OwnershipFlow.ScheduleEquivalence
