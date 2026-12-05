import AFSyntheticKBOrder
import Mathlib.Computability.Primrec.List

/-! The branch extracted by Kleene--Brouwer descent has an explicit
two-number-quantifier graph relative to the stream of finite-word codes.
No hyperarithmetic or Turing-jump theorem is used or asserted. -/
namespace AFKBBranchGraph

open AFKleeneBrouwer

/-- Read a finite coordinate of an exactly decoded natural word name. -/
def lookup (code k : ℕ) : Option ℕ :=
  (AFSyntheticKBOrder.decodeWord code).bind (fun w => w[k]?)

@[simp] theorem lookup_encode (w : List ℕ) (k : ℕ) :
    lookup (Encodable.encode w) k = w[k]? := by
  simp [lookup]

theorem lookup_primrec : Primrec₂ lookup := by
  apply Primrec₂.mk
  unfold lookup AFSyntheticKBOrder.decodeWord
  refine Primrec.option_bind ((Primrec.decode₂ (α := List ℕ)).comp Primrec.fst) ?_
  apply Primrec₂.mk
  exact Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp Primrec.fst)

/-- The graph matrix uses a single oracle lookup for the word name and
otherwise only a finite natural-code operation. -/
def sees (code k i : ℕ) : Bool := decide (lookup code k = some i)

@[simp] theorem sees_iff (code k i : ℕ) :
    sees code k i = true ↔ lookup code k = some i := by
  simp [sees]

theorem sees_primrec : Primrec (fun p : ℕ × ℕ × ℕ => sees p.1 p.2.1 p.2.2) :=
  (Primrec.eq.comp (lookup_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))).decide

def wordName (d : Descending) (n : ℕ) : ℕ := Encodable.encode (d.nodes n)

private theorem prefix_lookup (f : ℕ → ℕ) (k : ℕ) :
    (wordPrefix f (k+1))[k]? = some (f k) := by
  simp only [wordPrefix,List.getElem?_map,List.getElem?_range (Nat.lt_succ_self k),
    Option.map_some]

/-- A concrete cutoff is inherited from the existing exact prefix theorem. -/
theorem eventually_coordinate (d : Descending) (k : ℕ) :
    ∀ n ≥ start d (k+1), (d.nodes n)[k]? = some (branch d k) := by
  intro n hn
  have h := exact_prefix_at d (k+1) (n-start d (k+1))
  rw [Nat.add_sub_of_le hn] at h
  rw [h,List.getElem?_append_left]
  · exact prefix_lookup _ _
  · simp [wordPrefix]

theorem eventually_coded_coordinate (d : Descending) (k : ℕ) :
    ∀ n ≥ start d (k+1), lookup (wordName d n) k = some (branch d k) := by
  intro n hn
  simpa only [wordName,lookup_encode] using eventually_coordinate d k n hn

/-- This is an arithmetic graph formula in the coded descending tape D.
The displayed matrix is the concrete Boolean test, not an existentially
specified decision procedure. -/
theorem branch_graph_iff (d : Descending) (k i : ℕ) :
    branch d k = i ↔ ∃ N, ∀ n ≥ N, sees (wordName d n) k i = true := by
  constructor
  · intro hi
    refine ⟨start d (k+1),fun n hn => (sees_iff _ _ _).mpr ?_⟩
    rw [eventually_coded_coordinate d k n hn,hi]
  · rintro ⟨N,hN⟩
    let n := max N (start d (k+1))
    have hc := eventually_coded_coordinate d k n (le_max_right _ _)
    have hi := (sees_iff _ _ _).mp (hN n (le_max_left _ _))
    exact Option.some.inj (hc.symm.trans hi)

/-- The complementary graph also has an existential-universal number
formula, by uniqueness of the eventually constant coordinate. -/
theorem branch_ne_graph_iff (d : Descending) (k i : ℕ) :
    branch d k ≠ i ↔
      ∃ N, ∀ n ≥ N, sees (wordName d n) k i = false := by
  constructor
  · intro hne
    refine ⟨start d (k+1),fun n hn => ?_⟩
    have hc := eventually_coded_coordinate d k n hn
    simp [sees,hc,hne]
  · rintro ⟨N,hN⟩ he
    let n := max N (start d (k+1))
    have ht := (sees_iff _ _ _).mpr
      ((eventually_coded_coordinate d k n (le_max_right _ _)).trans (congrArg some he))
    rw [hN n (le_max_left _ _)] at ht
    contradiction

/-- The universal number stability query on a coded tape. Its complement
asks for one finite counterexample and is the only kind of halting query
needed by the elementary first-jump algorithm. -/
def StableAt (D : ℕ → ℕ) (k N : ℕ) : Prop :=
  ∀ t, lookup (D (N+t)) k = lookup (D N) k

theorem stableAt_iff_no_change (D : ℕ → ℕ) (k N : ℕ) :
    StableAt D k N ↔ ¬ ∃ t, lookup (D (N+t)) k ≠ lookup (D N) k := by
  simp [StableAt]

theorem stableAt_exists (d : Descending) (k : ℕ) :
    ∃ N, StableAt (wordName d) k N := by
  let N := start d (k+1)
  refine ⟨N,fun t => ?_⟩
  rw [eventually_coded_coordinate d k (N+t) (Nat.le_add_right N t),
    eventually_coded_coordinate d k N le_rfl]

theorem coordinate_at_stable (d : Descending) (k N : ℕ)
    (h : StableAt (wordName d) k N) :
    lookup (wordName d N) k = some (branch d k) := by
  let cutoff := start d (k+1)
  exact (h cutoff).symm.trans
    (eventually_coded_coordinate d k (N+cutoff) (Nat.le_add_left cutoff N))

#guard lookup (Encodable.encode [3,7]) 1 == some 7
#guard sees (Encodable.encode [3,7]) 1 7
#guard !(sees (Encodable.encode [3,7]) 2 7)

end AFKBBranchGraph

#print axioms AFKBBranchGraph.lookup_primrec
#print axioms AFKBBranchGraph.sees_primrec
#print axioms AFKBBranchGraph.eventually_coordinate
#print axioms AFKBBranchGraph.branch_graph_iff
#print axioms AFKBBranchGraph.branch_ne_graph_iff
#print axioms AFKBBranchGraph.coordinate_at_stable
