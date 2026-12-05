import MarkedRay
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-! Extracting and extending marked morphisms in an additive direct sum. The
extension is deliberately allowed to kill the other summands. -/
namespace AFPrimeObstruction

private theorem exists_prime_above (b : ℕ) : ∃ p, b < p ∧ p.Prime := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (b+1)
  exact ⟨p, by omega, hpp⟩

/-- Enumerate primes above a finite cutoff by repeated least-prime search.
This is a computable definition, independent of the target orders. -/
def primeAbove (b : ℕ) : ℕ → ℕ
  | 0 => Nat.find (exists_prime_above b)
  | n+1 => Nat.find (exists_prime_above (primeAbove b n))

theorem primeAbove_prime (b n : ℕ) : (primeAbove b n).Prime := by
  cases n with
  | zero => exact (Nat.find_spec (exists_prime_above b)).2
  | succ n => exact (Nat.find_spec (exists_prime_above (primeAbove b n))).2

theorem primeAbove_strictMono (b : ℕ) : StrictMono (primeAbove b) :=
  strictMono_nat_of_lt_succ (fun n => (Nat.find_spec (exists_prime_above (primeAbove b n))).1)

theorem primeAbove_gt (b n : ℕ) : b < primeAbove b n :=
  (Nat.find_spec (exists_prime_above b)).1.trans_le ((primeAbove_strictMono b).monotone (Nat.zero_le n))

def PrimeTags.above (b : ℕ) : PrimeTags :=
  ⟨primeAbove b, primeAbove_prime b, (primeAbove_strictMono b).injective⟩

noncomputable section

open DirectSum

section DirectSum
variable {I : Type*} (H : I → Type*) [∀ i, AddCommGroup (H i)] [DecidableEq I]

/-- The coordinate restriction of an endomorphism. -/
def summandMap (i j : I) (F : (⨁ k, H k) →+ (⨁ k, H k)) : H i →+ H j :=
  (DFinsupp.evalAddMonoidHom j).comp (F.comp (DirectSum.of H i))

/-- Extend a map on one summand by zero on all other source coordinates. -/
def extendSummand (i j : I) (f : H i →+ H j) : (⨁ k, H k) →+ (⨁ k, H k) :=
  (DirectSum.of H j).comp (f.comp (DFinsupp.evalAddMonoidHom i))

@[simp] theorem extendSummand_of (i j : I) (f : H i →+ H j) (x : H i) :
    extendSummand H i j f (DirectSum.of H i x) = DirectSum.of H j (f x) := by
  change DirectSum.of H j (f ((DirectSum.of H i x) i)) = _
  rw [DirectSum.of_eq_same]

@[simp] theorem summandMap_extendSummand (i j : I) (f : H i →+ H j) :
    summandMap H i j (extendSummand H i j f) = f := by
  ext x
  change extendSummand H i j f (DirectSum.of H i x) j = f x
  rw [extendSummand_of, DirectSum.of_eq_same]

/-- A marked equation in the whole sum is exactly equivalent to a marked
equation between the two specified summands. The direction from left to right
uses the target projection, so it does not require injectivity of either map. -/
theorem markedEnd_iff (i j : I) (x : H i) (y : H j) :
    (∃ F : (⨁ k, H k) →+ (⨁ k, H k), F (DirectSum.of H i x) = DirectSum.of H j y) ↔
      ∃ f : H i →+ H j, f x = y := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨summandMap H i j F, ?_⟩
    change F (DirectSum.of H i x) j = y
    rw [hF, DirectSum.of_eq_same]
  · rintro ⟨f, hf⟩
    exact ⟨extendSummand H i j f, by rw [extendSummand_of, hf]⟩

end DirectSum

/-- No nonzero element is divisible by every power of p inside the group. -/
def PrimeReduced (p : ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, Height p x → x = 0

theorem primeReduced_directSum {I : Type*} (H : I → Type*) [∀ i, AddCommGroup (H i)]
    (p : ℕ) (h : ∀ i, PrimeReduced p (H i)) : PrimeReduced p (⨁ i, H i) := by
  intro x hx
  ext i
  exact h i (x i) (hx.map (DFinsupp.evalAddMonoidHom i))

/-- A tagged tree group is p-reduced at every prime omitted by its tags. -/
theorem primeReduced_treeGroup {V : Type*} (T : Grading V) (P : PrimeTags)
    {p : ℕ} (hp : p.Prime) (havoid : ∀ n, P.tag n ≠ p) :
    PrimeReduced p (treeGroup T P) := by
  classical
  intro x hx
  apply Subtype.ext
  apply Finsupp.ext
  intro v
  change (x : V →₀ ℚ) v = 0
  apply annihilate_closure hp.one_lt (Finsupp.applyAddHom v) _ (height_subtype.mp hx)
  intro s hs
  change Atom T P s at hs
  have each (a : V) (n k : ℕ) :
      (Finsupp.single a (unitFrac (P.tag n) k) : V →₀ ℚ) v ∈ localRats p := by
    by_cases hav : a = v
    · rw [hav, Finsupp.single_eq_same]
      simpa only [Int.cast_one, one_mul] using weighted_frac_local hp (P.prime n) k
        (1 : ℤ) (fun he => False.elim (havoid n he))
    · rw [Finsupp.single_apply, ite_eq_right hav]
      exact (localRats p).zero_mem
  cases hs with
  | vertex a k => exact each a _ k
  | edge a ha k =>
    exact (localRats p).add_mem (each (T.parent a) _ k) (each a _ k)

theorem primeReduced_descending {α : Type*} [Preorder α] (P : PrimeTags)
    {p : ℕ} (hp : p.Prime) (havoid : ∀ n, P.tag n ≠ p) :
    PrimeReduced p (AFTreeSupport.treeGroup (α := α) P.tag) := by
  rw [← descending_group_eq α P]
  exact primeReduced_treeGroup (descendingGrading α) P hp havoid

theorem threeReduced_descending {α : Type*} [Preorder α] (P : PrimeTags)
    (havoid : ∀ n, P.tag n ≠ 3) :
    PrimeReduced 3 (AFTreeSupport.treeGroup (α := α) P.tag) :=
  primeReduced_descending P Nat.prime_three havoid

theorem threeReduced_ray (P : PrimeTags) (havoid : ∀ n, P.tag n ≠ 3) :
    PrimeReduced 3 (RayGroup P) :=
  primeReduced_treeGroup ray P Nat.prime_three havoid

section MarkedAmbient

variable {I : Type*} (α : I → Type) [∀ i, Preorder (α i)] (P : PrimeTags)

/-- Reserve the `none` coordinate for the fixed ray group. -/
def MarkedFamily : Option I → Type
  | none => RayGroup P
  | some i => AFTreeSupport.treeGroup (α := α i) P.tag

instance (k : Option I) : AddCommGroup (MarkedFamily α P k) := by
  cases k with
  | none => exact inferInstanceAs (AddCommGroup (RayGroup P))
  | some i => exact inferInstanceAs
      (AddCommGroup (AFTreeSupport.treeGroup (α := α i) P.tag))

abbrev MarkedAmbient (α : I → Type) [∀ i, Preorder (α i)] (P : PrimeTags) := ⨁ i, MarkedFamily α P i

/-- Distinguished fixed-source vector. -/
def ambientRayRoot [DecidableEq I] : MarkedAmbient α P :=
  DirectSum.of (MarkedFamily α P) none (rayRoot P)

/-- Distinguished vector of the selected target coordinate. -/
def ambientDescendingRoot [DecidableEq I] (i : I) : MarkedAmbient α P :=
  DirectSum.of (MarkedFamily α P) (some i) (descendingRoot (α i) P)

/-- One common ambient group, one fixed source mark, and one target mark
per input order. No effectiveness hypotheses are made here. -/
theorem ambientMarkedEnd_iff_not_wellFounded [DecidableEq I] (i : I) :
    (∃ F : MarkedAmbient α P →+ MarkedAmbient α P,
      F (ambientRayRoot α P) = ambientDescendingRoot α P i) ↔
      ¬ WellFounded ((· < ·) : α i → α i → Prop) :=
  (markedEnd_iff (MarkedFamily α P) none (some i) (rayRoot P) (descendingRoot (α i) P)).trans
    (markedRayHom_iff_not_wellFounded (α i) P)

theorem threeReduced_markedAmbient (havoid : ∀ n, P.tag n ≠ 3) :
    PrimeReduced 3 (MarkedAmbient α P) := by
  apply primeReduced_directSum
  intro i
  cases i with
  | none => exact threeReduced_ray P havoid
  | some i => exact threeReduced_descending P havoid

/-- A uniform computable choice of tags for the 3-reduced construction. -/
theorem threeReduced_markedAmbient_standard :
    PrimeReduced 3 (MarkedAmbient α (PrimeTags.above 3)) :=
  threeReduced_markedAmbient α _ (fun n => (primeAbove_gt 3 n).ne')

end MarkedAmbient

end
end AFPrimeObstruction

#print axioms AFPrimeObstruction.summandMap_extendSummand
#print axioms AFPrimeObstruction.markedEnd_iff
#print axioms AFPrimeObstruction.primeReduced_directSum
#print axioms AFPrimeObstruction.primeReduced_treeGroup
#print axioms AFPrimeObstruction.primeReduced_descending
#print axioms AFPrimeObstruction.threeReduced_descending
#print axioms AFPrimeObstruction.threeReduced_ray
#print axioms AFPrimeObstruction.ambientMarkedEnd_iff_not_wellFounded
#print axioms AFPrimeObstruction.threeReduced_markedAmbient
#print axioms AFPrimeObstruction.primeAbove_gt
#print axioms AFPrimeObstruction.threeReduced_markedAmbient_standard
