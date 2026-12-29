import OwnershipFlow.Core

/-! FV-BOR-01: Short-scope borrow access within live owner and lexical scope bounds. -/
namespace OwnershipFlow.BorrowScope

abbrev ScopeDepth := Nat
abbrev LoanId := Nat

structure Loan where
  id : LoanId
  owner : OwnershipFlow.Place
  scope : ScopeDepth
  deriving DecidableEq, Repr

structure ScopeEnv where
  currentDepth : ScopeDepth
  liveOwners : List OwnershipFlow.Place
  activeLoans : List Loan
  deriving DecidableEq, Repr

def inScope (env : ScopeEnv) (loan : Loan) : Bool :=
  decide (loan.scope ≤ env.currentDepth)

def ownerLive (env : ScopeEnv) (loan : Loan) : Bool :=
  decide (loan.owner ∈ env.liveOwners)

def borrowAccessValid (env : ScopeEnv) (loan : Loan) : Bool :=
  inScope env loan && ownerLive env loan

def pushScope (env : ScopeEnv) : ScopeEnv :=
  { env with currentDepth := env.currentDepth + 1 }

def popScope (env : ScopeEnv) : ScopeEnv :=
  let nextDepth := env.currentDepth - 1
  { currentDepth := nextDepth
    liveOwners := env.liveOwners
    activeLoans := env.activeLoans.filter (fun l => decide (l.scope ≤ nextDepth)) }

def dropOwnerPlace (env : ScopeEnv) (p : OwnershipFlow.Place) : ScopeEnv :=
  { env with liveOwners := env.liveOwners.filter (fun o => decide (o ≠ p)) }

/-- FV-BOR-01: Valid borrow access guarantees both scope inclusion and owner liveness. -/
theorem valid_borrow_implies_scope_and_live (env : ScopeEnv) (loan : Loan)
    (h : borrowAccessValid env loan = true) :
    loan.scope ≤ env.currentDepth ∧ loan.owner ∈ env.liveOwners := by
  simp only [borrowAccessValid, Bool.and_eq_true, inScope, ownerLive, decide_eq_true_eq] at h
  exact h

/-- FV-BOR-01: A loan created beyond the current lexical depth cannot be accessed. -/
theorem exited_scope_rejects_borrow_access (env : ScopeEnv) (loan : Loan)
    (h : env.currentDepth < loan.scope) :
    borrowAccessValid env loan = false := by
  have hle : ¬ (loan.scope ≤ env.currentDepth) := by omega
  simp [borrowAccessValid, inScope, hle]

/-- FV-BOR-01: Dropping a loan's owner invalidates subsequent borrow access. -/
theorem dropped_owner_rejects_borrow_access (env : ScopeEnv) (loan : Loan) :
    borrowAccessValid (dropOwnerPlace env loan.owner) loan = false := by
  have hnotmem : loan.owner ∉ (dropOwnerPlace env loan.owner).liveOwners := by
    simp [dropOwnerPlace]
  simp [borrowAccessValid, ownerLive, hnotmem]

/-- FV-BOR-01: Entering a nested lexical scope preserves validity of outer short borrows. -/
theorem nested_scope_preserves_valid_borrow (env : ScopeEnv) (loan : Loan)
    (h : borrowAccessValid env loan = true) :
    borrowAccessValid (pushScope env) loan = true := by
  rcases valid_borrow_implies_scope_and_live env loan h with ⟨hscope, hlive⟩
  simp only [borrowAccessValid, inScope, ownerLive, pushScope, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, hlive⟩

/-- FV-BOR-01: Popping a scope retires every loan allocated strictly at the popped depth. -/
theorem pop_scope_retires_inner_loans (env : ScopeEnv) (loan : Loan)
    (hdepth : loan.scope = env.currentDepth) (hpos : 0 < env.currentDepth) :
    loan ∉ (popScope env).activeLoans := by
  simp only [popScope, List.mem_filter, decide_eq_true_eq, not_and]
  intro _
  omega

/-- FV-BOR-01: Returning a loan whose scope equals an inner frame escapes and is rejected. -/
theorem escape_to_outer_scope_rejected (outerDepth innerDepth : ScopeDepth) (loan : Loan)
    (hinner : loan.scope = innerDepth) (hescape : outerDepth < innerDepth)
    (owners : List OwnershipFlow.Place) (loans : List Loan) :
    borrowAccessValid { currentDepth := outerDepth, liveOwners := owners, activeLoans := loans } loan = false := by
  exact exited_scope_rejects_borrow_access _ loan (by omega)

end OwnershipFlow.BorrowScope
