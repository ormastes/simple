namespace AsyncCompile
-- Model a compile-time "async" check: a pipeline of effects that must be non-blocking.
inductive Effect
  | compute
  | io
  | wait

def is_async (e : Effect) : Bool :=
  match e with
  | Effect.wait => false
  -- Explicit: compute and io are async-safe
  | Effect.compute => true
  | Effect.io => true

def pipelineSafe (es : List Effect) : Prop :=
  ∀ e, e ∈ es → is_async e = true

theorem append_safe (a : List Effect) (b : List Effect) :
  pipelineSafe a → pipelineSafe b → pipelineSafe (a ++ b) := by
  intro ha hb e hmem
  apply List.mem_append.mp hmem |> Or.elim
  · intro h; exact ha _ h
  · intro h; exact hb _ h

theorem wait_detected (e : Effect) :
  pipelineSafe [e] → e ≠ Effect.wait := by
  intro h
  have hw : is_async e = true := h _ (by simp)
  cases e <;> simp_all [is_async]

theorem wait_pipeline_not_safe :
  ¬ pipelineSafe [Effect.wait] := by
  intro h
  have hw : is_async Effect.wait = true := h _ (by simp)
  simp [is_async] at hw

/-! ## Plan 8 §9.1 Obligations (Claim Class: ModelOnly)
    Async suspension corollary linked to L-BOR-06 (short loans across wait forbidden). -/

def frameLoansAllowedAtAwait (activeShortLoans : Nat) : Bool :=
  activeShortLoans == 0

theorem async_suspension_no_short_loan (n : Nat) :
    frameLoansAllowedAtAwait (n + 1) = false := rfl

example : frameLoansAllowedAtAwait 0 = true := rfl

#print axioms async_suspension_no_short_loan

end AsyncCompile
