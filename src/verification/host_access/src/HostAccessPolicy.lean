/-
  Formal policy model for Simple Host Access through SoSIX and HAL.
  Corresponds to:
    - doc/04_architecture/runtime/rt_api/host_access_sosix_hal.md (§7)
    - src/compiler/00.common/host_access/policy.spl
-/

namespace HostAccess

inductive OriginKind where
  | pureSimple
  | pureForeignMath
  | sosixIntrinsic
  | libcOsSffi
  | halMmio
  | halPortIo
  | halAsmSyscall
  | dynamicLookup
  | unknown
  deriving DecidableEq, Repr

inductive DecisionStatus where
  | approved
  | denied
  | unresolved
  deriving DecidableEq, Repr

structure Grant where
  id : String
  role : String
  binding : String
  executionDomain : String
  target : String
  phase : String
  operation : String
  nativeBindings : List String
  permittedEntries : List String
  active : Bool
  deriving DecidableEq, Repr

structure Request where
  moduleBinding : String
  symbol : String
  origin : OriginKind
  executionDomain : String
  target : String
  phase : String
  entry : String
  declaredTagId : Option String
  deriving DecidableEq, Repr

def targetCompatible (grantTarget reqTarget : String) : Bool :=
  grantTarget == "*" || grantTarget == reqTarget

def narrowTarget (parentTarget childTarget : String) : Option String :=
  if parentTarget == "*" then some childTarget
  else if childTarget == parentTarget then some parentTarget
  else none

def intersectStrings (xs ys : List String) : List String :=
  xs.filter (fun x => ys.elem x)

def grantMatchesRequest (g : Grant) (r : Request) : Bool :=
  g.active &&
  g.binding == r.moduleBinding &&
  g.executionDomain == r.executionDomain &&
  targetCompatible g.target r.target &&
  (g.phase == "*" || g.phase == r.phase) &&
  g.nativeBindings.elem r.symbol &&
  (r.entry == "" || g.permittedEntries.elem r.entry)

def findMatchingGrant (grants : List Grant) (r : Request) : Option Grant :=
  grants.find? (fun g => grantMatchesRequest g r)

def evaluateGrant (grants : List Grant) (r : Request) : DecisionStatus :=
  match r.origin with
  | OriginKind.pureSimple => DecisionStatus.approved
  | OriginKind.pureForeignMath => DecisionStatus.approved
  | OriginKind.unknown => DecisionStatus.unresolved
  | _ =>
    match r.declaredTagId with
    | some tagId =>
      match grants.find? (fun g => g.id == tagId && grantMatchesRequest g r) with
      | some _ => DecisionStatus.approved
      | none => DecisionStatus.denied
    | none =>
      if r.origin == OriginKind.dynamicLookup then
        DecisionStatus.unresolved
      else
        match findMatchingGrant grants r with
        | some _ => DecisionStatus.approved
        | none => DecisionStatus.denied

def narrowGrant (pg cg : Grant) : Option Grant :=
  if pg.id == cg.id &&
     pg.role == cg.role &&
     pg.binding == cg.binding &&
     pg.executionDomain == cg.executionDomain &&
     pg.operation == cg.operation &&
     (pg.phase == "*" || pg.phase == cg.phase) then
    match narrowTarget pg.target cg.target with
    | some effTarget =>
      let effBindings := intersectStrings pg.nativeBindings cg.nativeBindings
      let effEntries := intersectStrings pg.permittedEntries cg.permittedEntries
      if effBindings.isEmpty || effEntries.isEmpty then none
      else some {
        id := pg.id,
        role := pg.role,
        binding := pg.binding,
        executionDomain := pg.executionDomain,
        target := effTarget,
        phase := cg.phase,
        operation := pg.operation,
        nativeBindings := effBindings,
        permittedEntries := effEntries,
        active := pg.active && cg.active
      }
    | none => none
  else none

def narrowPolicy (parent child : List Grant) : List Grant :=
  child.filterMap (fun cg =>
    match parent.find? (fun pg => pg.id == cg.id) with
    | some pg => narrowGrant pg cg
    | none => none)

def isNativeOrigin (o : OriginKind) : Bool :=
  match o with
  | OriginKind.pureSimple => false
  | OriginKind.pureForeignMath => false
  | _ => true

/-- Theorem 1: Unknown foreign origins can never be approved (even with tags or grants). -/
theorem unknown_origin_never_approved (grants : List Grant) (r : Request)
    (h : r.origin = OriginKind.unknown) :
    evaluateGrant grants r ≠ DecisionStatus.approved := by
  simp [evaluateGrant, h]

/-- Lemma: list membership after filter implies membership in original list. -/
private theorem mem_intersect_left {x : String} {xs ys : List String}
    (h : (intersectStrings xs ys).elem x = true) : xs.elem x = true := by
  simp [intersectStrings] at h
  exact List.elem_eq_true_of_mem h.1

/-- Lemma: if narrowTarget succeeds, parent target compatibility implies request compatibility. -/
private theorem narrowTarget_compat {pt ct rt et : String}
    (hn : narrowTarget pt ct = some et)
    (hc : targetCompatible et rt = true) :
    targetCompatible pt rt = true := by
  unfold narrowTarget at hn
  split at hn
  · simp [targetCompatible, *]
  · split at hn
    · cases hn
      simpa [targetCompatible, *] using hc
    · cases hn

/-- Theorem 2: Narrowing a grant never increases authority for any request. -/
theorem narrowGrant_sound {pg cg ng : Grant} {r : Request}
    (hn : narrowGrant pg cg = some ng)
    (hm : grantMatchesRequest ng r = true) :
    grantMatchesRequest pg r = true := by
  unfold narrowGrant at hn
  split at hn
  · rename_i hfields
    cases hnt : narrowTarget pg.target cg.target with
    | none => simp [hnt] at hn
    | some et =>
      simp [hnt] at hn
      split at hn
      · cases hn
      · cases hn
        simp [grantMatchesRequest] at hm ⊢
        rcases hfields with ⟨⟨⟨⟨⟨hid, hrole⟩, hbind⟩, hdom⟩, hop⟩, hphase⟩
        rcases hm with ⟨⟨⟨⟨⟨⟨hact, hmbind⟩, hmdom⟩, hmtgt⟩, hmphase⟩, hmsym⟩, hment⟩
        refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · simp_all [Bool.and_eq_true]
        · simpa [hbind] using hmbind
        · simpa [hdom] using hmdom
        · exact narrowTarget_compat hnt hmtgt
        · cases hphase with
          | inl hp => simp [hp]
          | inr hp => simpa [hp] using hmphase
        · exact mem_intersect_left hmsym
        · cases hment with
          | inl he => exact Or.inl he
          | inr he => exact Or.inr (mem_intersect_left he)
  · cases hn

/-- Theorem 3: Every approved non-pure native edge is backed by an active grant in the policy. -/
theorem approved_requires_active_grant (grants : List Grant) (r : Request)
    (hnat : isNativeOrigin r.origin = true)
    (hunk : r.origin ≠ OriginKind.unknown)
    (happ : evaluateGrant grants r = DecisionStatus.approved) :
    ∃ g, g ∈ grants ∧ g.active = true ∧ grantMatchesRequest g r = true := by
  cases ho : r.origin <;> simp [ho, isNativeOrigin] at hnat hunk
  all_goals
    simp [evaluateGrant, ho] at happ
    split at happ
    · rename_i tagId
      split at happ
      · rename_i g hfind
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp [Bool.and_eq_true] at hpred
        have hact : g.active = true := by
          have hm := hpred.2
          simp [grantMatchesRequest, Bool.and_eq_true] at hm
          exact hm.1.1.1.1.1.1
        exact ⟨g, hmem, hact, hpred.2⟩
      · cases happ
    · split at happ
      · cases happ
      · split at happ
        · rename_i g hfind
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          have hact : g.active = true := by
            simp [grantMatchesRequest, Bool.and_eq_true] at hpred
            exact hpred.1.1.1.1.1.1
          exact ⟨g, hmem, hact, hpred⟩
        · cases happ

end HostAccess
