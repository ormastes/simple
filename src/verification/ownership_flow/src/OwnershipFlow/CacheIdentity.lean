import OwnershipFlow.Core

/-! FV-CACHE-01: Cache identity invariance — a hit requires exact input identity
    and complete matching semantic dependencies. -/
namespace OwnershipFlow.CacheIdentity

abbrev Digest := BitVec 256

structure DepDigest where
  name : String
  digest : Digest
  deriving DecidableEq, Repr

structure CacheKey where
  sourceDigest : Digest
  compilerDigest : Digest
  targetTriple : String
  dependencies : List DepDigest
  deriving DecidableEq, Repr

structure CacheEntry where
  key : CacheKey
  artifactDigest : Digest
  deriving DecidableEq, Repr

def keyMatches (entry : CacheEntry) (query : CacheKey) : Bool :=
  decide (entry.key = query)

def cacheLookup (entries : List CacheEntry) (query : CacheKey) : Option CacheEntry :=
  match entries with
  | [] => none
  | entry :: rest =>
    if keyMatches entry query then some entry else cacheLookup rest query

/-- FV-CACHE-01: A cache hit guarantees exact identity of source, compiler, target, and deps. -/
theorem cache_hit_implies_exact_identity (entries : List CacheEntry) (query : CacheKey)
    (hit : CacheEntry) (h : cacheLookup entries query = some hit) :
    hit ∈ entries ∧ hit.key = query := by
  induction entries with
  | nil => simp [cacheLookup] at h
  | cons entry rest ih =>
    unfold cacheLookup at h
    split at h
    · rename_i hm
      injection h with heq
      rw [← heq]
      simp only [keyMatches, decide_eq_true_eq] at hm
      exact ⟨List.mem_cons_self, hm⟩
    · rcases ih h with ⟨hmem, hkey⟩
      exact ⟨List.mem_cons_of_mem entry hmem, hkey⟩

/-- FV-CACHE-01: Changing the source digest prevents a stale cache hit. -/
theorem changed_source_digest_misses (entry : CacheEntry) (query : CacheKey)
    (hdiff : entry.key.sourceDigest ≠ query.sourceDigest) :
    cacheLookup [entry] query = none := by
  have hne : entry.key ≠ query := fun heq => hdiff (by rw [heq])
  simp [cacheLookup, keyMatches, hne]

/-- FV-CACHE-01: Changing the compiler digest prevents a stale cache hit. -/
theorem changed_compiler_digest_misses (entry : CacheEntry) (query : CacheKey)
    (hdiff : entry.key.compilerDigest ≠ query.compilerDigest) :
    cacheLookup [entry] query = none := by
  have hne : entry.key ≠ query := fun heq => hdiff (by rw [heq])
  simp [cacheLookup, keyMatches, hne]

/-- FV-CACHE-01: Changing semantic dependencies prevents a stale cache hit. -/
theorem changed_dependency_misses (entry : CacheEntry) (query : CacheKey)
    (hdiff : entry.key.dependencies ≠ query.dependencies) :
    cacheLookup [entry] query = none := by
  have hne : entry.key ≠ query := fun heq => hdiff (by rw [heq])
  simp [cacheLookup, keyMatches, hne]

/-- FV-CACHE-01: Changing target triple prevents a cross-target cache hit. -/
theorem changed_target_misses (entry : CacheEntry) (query : CacheKey)
    (hdiff : entry.key.targetTriple ≠ query.targetTriple) :
    cacheLookup [entry] query = none := by
  have hne : entry.key ≠ query := fun heq => hdiff (by rw [heq])
  simp [cacheLookup, keyMatches, hne]

/-- FV-CACHE-01: Cache identity matching is reflexive. -/
theorem key_matches_refl (entry : CacheEntry) :
    keyMatches entry entry.key = true := by
  simp [keyMatches]

end OwnershipFlow.CacheIdentity
