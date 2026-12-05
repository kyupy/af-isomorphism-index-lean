import PrimeObstruction
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! The local support obstructions in Downey–Montalbán, §2, for arbitrary
possibly infinitely branching graded parent systems. Only the local parent/degree
axiom is needed; disconnected components or multiple level-zero vertices do no harm. -/
namespace AFPrimeObstruction
noncomputable section

structure Grading (V : Type*) where
  depth : V → ℕ
  parent : V → V
  depth_parent : ∀ v, 0 < depth v → depth (parent v) + 1 = depth v

structure PrimeTags where
  tag : ℕ → ℕ
  prime : ∀ i, (tag i).Prime
  inj : Function.Injective tag

variable {V : Type*} (T : Grading V) (P : PrimeTags)

/-- Denominator power carried by an atom of the indicated tag. -/
def unitFrac (q k : ℕ) : ℚ := 1 / (q : ℚ)^k

inductive Atom : (V →₀ ℚ) → Prop where
  | vertex (v : V) (k : ℕ) :
      Atom (Finsupp.single v (unitFrac (P.tag (2*T.depth v)) k))
  | edge (v : V) (hv : 0 < T.depth v) (k : ℕ) :
      Atom (Finsupp.single (T.parent v) (unitFrac (P.tag (2*T.depth v-1)) k) +
            Finsupp.single v (unitFrac (P.tag (2*T.depth v-1)) k))

def treeGroup : AddSubgroup (V →₀ ℚ) := AddSubgroup.closure {x | Atom T P x}

/-- Integer weights give a rational additive functional even for infinitely many
nonzero weights: each vector has finite support. -/
def form (w : V → ℤ) : (V →₀ ℚ) →+ ℚ :=
  Finsupp.liftAddHom (fun v => AddMonoidHom.mulLeft (w v : ℚ))

@[simp] theorem form_single (w : V → ℤ) (v : V) (x : ℚ) :
    form w (Finsupp.single v x) = (w v : ℚ) * x :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem form_eq (w : V → ℤ) (x : V →₀ ℚ) :
    form w x = ∑ v ∈ x.support, (w v : ℚ) * x v := rfl

theorem weighted_frac_local {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (k : ℕ)
    (a : ℤ) (ha : q = p → a = 0) : (a : ℚ) * unitFrac q k ∈ localRats p := by
  by_cases heq : q = p
  · simp [ha heq]
  · have hc := (Nat.coprime_primes hp hq).mpr (Ne.symm heq)
    refine ⟨q^k, a, pow_pos hq.pos _, hc.pow_right k, ?_⟩
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    simp [unitFrac, hq']

/-- A functional annihilating the integral direction of each atom with tag
`i` vanishes on every vector of infinite height at that prime. -/
theorem tree_form_zero (i : ℕ) (w : V → ℤ)
    (hv : ∀ v, 2*T.depth v = i → w v = 0)
    (he : ∀ v, 0 < T.depth v → 2*T.depth v-1 = i → w (T.parent v) + w v = 0)
    {x : V →₀ ℚ} (hx : InfiniteHeight (treeGroup T P) (P.tag i) x) : form w x = 0 := by
  apply annihilate_closure (P.prime i).one_lt (form w) _ hx
  intro s hs
  change Atom T P s at hs
  cases hs with
  | vertex v k =>
    simpa only [form_single] using weighted_frac_local (P.prime i) (P.prime _) k (w v)
      (fun hh => hv v (P.inj hh))
  | edge v h k =>
    rw [map_add, form_single, form_single, ← add_mul, ← Int.cast_add]
    exact weighted_frac_local (P.prime i) (P.prime _) k _ (fun hh => he v h (P.inj hh))

private def pointWeight [DecidableEq V] (a v : V) : ℤ := if v = a then 1 else 0

private theorem point_form [DecidableEq V] (a : V) (x : V →₀ ℚ) :
    form (pointWeight a) x = x a := by
  rw [form_eq]
  simp only [pointWeight, apply_ite Int.cast, Int.cast_one, Int.cast_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq']
  split
  · rfl
  · exact (Finsupp.notMem_support_iff.mp ‹_›).symm

/-- A vector of infinite height at the even tag has support only on that level
(Downey–Montalbán, Lemma 2.3). -/
theorem even_support {n : ℕ} {x : V →₀ ℚ}
    (hx : InfiniteHeight (treeGroup T P) (P.tag (2*n)) x) {a : V}
    (ha : x a ≠ 0) : T.depth a = n := by
  classical
  by_contra h
  apply ha
  rw [← point_form a]
  apply tree_form_zero T P (2*n) _ _ _ hx
  · intro v hv
    have hne : v ≠ a := by rintro rfl; omega
    simp [pointWeight, hne]
  · intro v hp hv
    omega

/-- Boolean predicate identifying genuine children. The root's arbitrary parent
field is intentionally ignored. -/
def Grading.Child (T : Grading V) (a v : V) : Prop := 0 < T.depth v ∧ T.parent v = a

instance [DecidableEq V] (a v : V) : Decidable (T.Child a v) :=
  inferInstanceAs (Decidable (0 < T.depth v ∧ T.parent v = a))

private def flowWeight [DecidableEq V] (a v : V) : ℤ :=
  pointWeight a v - (if T.Child a v then 1 else 0)

private theorem flow_form [DecidableEq V] (a : V) (x : V →₀ ℚ) :
    form (flowWeight T a) x =
      x a - ∑ v ∈ x.support, if T.Child a v then x v else 0 := by
  rw [← point_form a x, form_eq, form_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : T.Child a v <;> simp [flowWeight, h, sub_mul]

/-- Infinite odd-tag divisibility implies an exact conservation equation at
every vertex on the lower of the two relevant levels. -/
theorem odd_balance [DecidableEq V] {n : ℕ} {x : V →₀ ℚ}
    (hx : InfiniteHeight (treeGroup T P) (P.tag (2*n+1)) x) (a : V)
    (ha : T.depth a = n) :
    x a = ∑ v ∈ x.support, if T.Child a v then x v else 0 := by
  apply sub_eq_zero.mp
  rw [← flow_form]
  apply tree_form_zero T P (2*n+1) _ _ _ hx
  · intro v h; omega
  · intro v hp he
    have hd := T.depth_parent v hp
    have hva : v ≠ a := by rintro rfl; omega
    have hpar : ¬T.Child a (T.parent v) := by
      rintro ⟨hpos, hh⟩
      have hh' := T.depth_parent (T.parent v) hpos
      rw [hh] at hh'
      omega
    by_cases h : T.parent v = a
    · have hc : T.Child a v := ⟨hp, h⟩
      rw [h] at hpar
      simp [flowWeight, pointWeight, hpar, hc, h, hva]
    · have hc : ¬T.Child a v := fun c => h c.2
      simp [flowWeight, pointWeight, hpar, hc, h, hva]

/-- The support form of Downey–Montalbán, Lemma 2.4; no bound on branching. -/
theorem odd_child {n : ℕ} {x : V →₀ ℚ}
    (hx : InfiniteHeight (treeGroup T P) (P.tag (2*n+1)) x) {a : V}
    (ha : T.depth a = n) (hne : x a ≠ 0) :
    ∃ v, T.Child a v ∧ x v ≠ 0 := by
  classical
  rw [odd_balance T P hx a ha] at hne
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hc : T.Child a v
  · exact ⟨v, hc, by simpa [hc] using hv⟩
  · simp [hc] at hv

end
end AFPrimeObstruction
