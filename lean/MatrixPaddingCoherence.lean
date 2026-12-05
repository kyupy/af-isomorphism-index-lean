import MatrixBlockDensity

/-! Coordinate formulas and elementary coherence for finite zero padding and permutations. -/
namespace AFAlgebraicLimit.Amplification

open scoped Matrix
noncomputable section
variable {A : Type*} [CStarAlgebra A]

def paddedIndex {m k : ℕ} (h : m ≤ k) : Fin m ⊕ Fin (k-m) ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

theorem padTo_apply_coordinates {m k : ℕ} (h : m ≤ k) (x : FinMatrix A m) (a b : Fin k) :
    padTo h x a b =
      if ha : a.val < m then if hb : b.val < m then x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0 else 0 := by
  let E := paddedIndex h
  change sumBlocks x (0 : FinMatrix A (k-m)) (E.symm a) (E.symm b) = _
  have ha := congrArg Fin.val (E.apply_symm_apply a)
  have hb := congrArg Fin.val (E.apply_symm_apply b)
  rcases ea : E.symm a with i | i <;> rcases eb : E.symm b with j | j
  · rw [ea] at ha
    rw [eb] at hb
    change i.val = a.val at ha
    change j.val = b.val at hb
    have ia : a.val < m := ha ▸ i.isLt
    have jb : b.val < m := hb ▸ j.isLt
    rw [dite_eq_left ia, dite_eq_left jb]
    change x i j = _
    rw [show i = ⟨a.val, ia⟩ from Fin.ext ha, show j = ⟨b.val, jb⟩ from Fin.ext hb]
  · rw [eb] at hb
    change m + j.val = b.val at hb
    change (0 : A) = _
    by_cases ha' : a.val < m
    · rw [dite_eq_left ha', dite_eq_right (by omega)]
    · rw [dite_eq_right ha']
  · rw [ea] at ha
    change m + i.val = a.val at ha
    change (0 : A) = _
    rw [dite_eq_right (by omega)]
  · rw [ea] at ha
    change m + i.val = a.val at ha
    change (0 : A) = _
    rw [dite_eq_right (by omega)]

@[simp] theorem padTo_refl {m : ℕ} (x : FinMatrix A m) : padTo (le_refl m) x = x := by
  ext a b
  rw [padTo_apply_coordinates, dite_eq_left a.isLt, dite_eq_left b.isLt]

theorem padTo_trans {m k l : ℕ} (h : m ≤ k) (g : k ≤ l) (x : FinMatrix A m) :
    padTo g (padTo h x) = padTo (h.trans g) x := by
  ext a b
  rw [padTo_apply_coordinates, padTo_apply_coordinates (h.trans g)]
  by_cases ha : a.val < k
  · by_cases hb : b.val < k
    · rw [dite_eq_left ha, dite_eq_left hb, padTo_apply_coordinates]
    · rw [dite_eq_left ha, dite_eq_right hb]
      by_cases ha' : a.val < m
      · rw [dite_eq_left ha', dite_eq_right (by omega)]
      · rw [dite_eq_right ha']
  · rw [dite_eq_right ha, dite_eq_right (by omega)]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Permutation matrix with its single 1 in row i at column e.symm i. -/
def indexUnitary (e : Equiv.Perm n) : CStarMatrix n n A :=
  CStarMatrix.ofMatrix fun i j => if e.symm i = j then 1 else 0

lemma indexUnitary_mul_apply (e : Equiv.Perm n) (x : CStarMatrix n n A) (i j : n) :
    (indexUnitary e * x : CStarMatrix n n A) i j = x (e.symm i) j := by
  rw [CStarMatrix.mul_apply]
  change (∑ a, (if e.symm i = a then (1 : A) else 0) * x a j) = _
  simp [ite_mul, eq_comm]

lemma mul_indexUnitary_star_apply (e : Equiv.Perm n) (x : CStarMatrix n n A) (i j : n) :
    (x * star (indexUnitary e) : CStarMatrix n n A) i j = x i (e.symm j) := by
  rw [CStarMatrix.mul_apply]
  have he (a : n) : star (indexUnitary (A := A) e) a j =
      if e.symm j = a then 1 else 0 := by
    rw [CStarMatrix.star_apply]
    change star (if e.symm j = a then (1 : A) else 0) = _
    split <;> simp
  simp only [he, mul_ite, mul_one, mul_zero]
  simp [eq_comm]

omit [Fintype n] in
lemma indexUnitary_star (e : Equiv.Perm n) : star (indexUnitary (A := A) e) = indexUnitary e.symm := by
  ext i j
  rw [CStarMatrix.star_apply]
  change star (if e.symm j = i then (1 : A) else 0) =
    if e i = j then 1 else 0
  have he : e.symm j = i ↔ e i = j := ⟨fun h => (congrArg e h).symm.trans (e.apply_symm_apply j),
    fun h => e.symm_apply_eq.mpr h.symm⟩
  by_cases h : e i = j
  · simp [h, he.mpr h]
  · simp [h, mt he.mp h]

theorem indexUnitary_mul_star (e : Equiv.Perm n) :
    indexUnitary (A := A) e * star (indexUnitary e) = 1 := by
  ext i j
  rw [indexUnitary_mul_apply, indexUnitary_star, CStarMatrix.one_apply]
  change (if e (e.symm i) = j then (1 : A) else 0) = if i = j then 1 else 0
  simp

theorem indexUnitary_star_mul (e : Equiv.Perm n) :
    star (indexUnitary (A := A) e) * indexUnitary e = 1 := by
  simpa only [indexUnitary_star, Equiv.symm_symm] using indexUnitary_mul_star (A := A) e.symm

theorem reindex_unitary_conjugacy (e : Equiv.Perm n) (x : CStarMatrix n n A) :
    indexUnitary e * x * star (indexUnitary e) = CStarMatrix.reindexₐ ℂ A e x := by
  ext i j
  rw [mul_indexUnitary_star_apply, indexUnitary_mul_apply]
  rfl

end
end AFAlgebraicLimit.Amplification

#print axioms AFAlgebraicLimit.Amplification.padTo_refl
#print axioms AFAlgebraicLimit.Amplification.padTo_trans
#print axioms AFAlgebraicLimit.Amplification.reindex_unitary_conjugacy
