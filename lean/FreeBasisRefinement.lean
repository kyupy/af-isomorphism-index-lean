import PairedRefinement
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact balanced row algebra for a supplied finite free kernel basis. -/

namespace AFFreeBasisRefinement

open Matrix AFEffectiveScaled AFEffectiveBratteli AFStageExtension AFStageScheduler
open AFRelationQueue AFPureRefinement
open scoped BigOperators

abbrev Row (k : ℕ) := Fin 2 ⊕ (Fin k ⊕ Fin k)

def rowEquiv (k : ℕ) : Row k ≃ Fin (2+(k+k)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def cut {k : ℕ} (A : ℤ) (b : Fin k → ℤ) : Row k → ℤ
  | .inl j => if j = 0 then A - ∑ l, b l else A
  | .inr (.inl j) => A + b j
  | .inr (.inr _) => A

def rowValue {G : Type*} [AddCommGroup G] {k : ℕ} (pad : ℕ)
    (δ : G) (H : Fin k → G) : Row k → G
  | .inl j => if j = 0 then δ else pad • δ
  | .inr (.inl j) => δ + H j
  | .inr (.inr j) => δ - H j

private theorem pair_balance {G : Type*} [AddCommGroup G] (A b : ℤ) (δ h : G) :
    (A+b) • (δ+h) + A • (δ-h) = (2*A+b) • δ + b • h := by
  simp only [two_mul, sub_eq_add_neg, zsmul_add, add_zsmul, smul_neg]
  abel

/-- The correction row exactly cancels the trace cost of the added kernel
coordinates. The filler is one pure row with a multiple of the small trace. -/
theorem reconstruct {G : Type*} [AddCommGroup G] {k : ℕ} (pad : ℕ)
    (δ : G) (H : Fin k → G) (A : ℤ) (b : Fin k → ℤ) :
    (∑ j, cut A b j • rowValue pad δ H j) =
      (A * ((2*k+1+pad : ℕ) : ℤ)) • δ + ∑ i, b i • H i := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_sum_type]
  change (cut A b (.inl 0) • rowValue pad δ H (.inl 0) +
      cut A b (.inl 1) • rowValue pad δ H (.inl 1)) +
    ((∑ i, (A+b i) • (δ+H i)) + ∑ i, A • (δ-H i)) = _
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cut, rowValue, ite_true, h10, ite_false]
  rw [← Finset.sum_add_distrib]
  simp_rw [pair_balance A]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have hc : (∑ j, (2*A+b j)) = (k : ℤ)*(2*A) + ∑ j, b j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hc, ← natCast_zsmul, ← mul_zsmul, ← add_zsmul, ← add_assoc, ← add_zsmul]
  congr 2
  push_cast
  ring

def load {k : ℕ} (b : Fin k → ℤ) : ℤ := ∑ j, |b j|

theorem cut_pos {k : ℕ} {A : ℤ} {b : Fin k → ℤ} (h : load b < A) (row : Row k) :
    0 < cut A b row := by
  have h₀ : 0 ≤ load b := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  cases row with
  | inl j =>
    by_cases hj : j = 0
    · simp only [cut, ite_eq_left hj]
      have e := (le_abs_self (∑ j, b j)).trans (Finset.abs_sum_le_sum_abs _ _)
      exact sub_pos.mpr (e.trans_lt h)
    · simp only [cut, ite_eq_right hj]
      exact h₀.trans_lt h
  | inr j =>
    cases j with
    | inl l =>
      have hl : |b l| ≤ load b := Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j)) (Finset.mem_univ l)
      have he : -(load b) ≤ b l := (neg_le_neg hl).trans (neg_abs_le _)
      change 0 < A+b l
      omega
    | inr _ => exact h₀.trans_lt h

/-- Every row acts linearly on the old coordinates. Hence a signed relation
annihilating all the supplied coordinates is sent to literal zero. -/
theorem cut_linear {I : Type*} [Fintype I] {k : ℕ} (v A : I → ℤ)
    (b : I → Fin k → ℤ) (row : Row k) :
    (∑ i, v i * cut (A i) (b i) row) =
      cut (∑ i, v i * A i) (fun j ↦ ∑ i, v i * b i j) row := by
  cases row with
  | inl j =>
    by_cases hj : j = 0
    · simp only [cut, ite_eq_left hj, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ v i * b i j)]
    · simp only [cut, ite_eq_right hj]
  | inr j =>
    cases j <;> simp only [cut, mul_add, Finset.sum_add_distrib]

theorem cut_zero {I : Type*} [Fintype I] {k : ℕ} (v A : I → ℤ)
    (b : I → Fin k → ℤ) (ha : (∑ i, v i * A i) = 0)
    (hb : ∀ j, (∑ i, v i * b i j) = 0) (row : Row k) :
    (∑ i, v i * cut (A i) (b i) row) = 0 := by
  rw [cut_linear, ha]
  simp_rw [hb]
  cases row with
  | inl j => simp [cut]
  | inr j => cases j <;> simp [cut]

theorem coordinate_sum {G I : Type*} [AddCommGroup G] [Fintype I] {k : ℕ}
    (v A : I → ℤ) (b : I → Fin k → ℤ) (q : G) (H : Fin k → G) :
    (∑ i, v i • (A i • q + ∑ j, b i j • H j)) =
      (∑ i, v i*A i) • q + ∑ j, (∑ i, v i*b i j) • H j := by
  simp_rw [zsmul_add, Finset.smul_sum, ← mul_zsmul, Finset.sum_smul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ (v i*b i j) • H j)]

/-- A positive-trace anchor separates the trace coordinate; the supplied
independence certificate then separates all kernel coordinates. -/
theorem zero_coordinates {G I : Type*} [AddCommGroup G] [Fintype I] {k : ℕ}
    (τ : G →+ ℚ) (q : G) (H : Fin k → G) (hq : 0 < τ q) (htr : ∀ j, τ (H j) = 0)
    (hind : ∀ b : Fin k → ℤ, (∑ j, b j • H j) = 0 → b = 0)
    (v A : I → ℤ) (b : I → Fin k → ℤ)
    (h : (∑ i, v i • (A i • q + ∑ j, b i j • H j)) = 0) :
    (∑ i, v i*A i) = 0 ∧ ∀ j, (∑ i, v i*b i j) = 0 := by
  rw [coordinate_sum] at h
  have ht := congrArg τ h
  simp only [map_zero, map_add, map_zsmul, map_sum, htr, mul_zero,
    Finset.sum_const_zero, add_zero, zsmul_eq_mul] at ht
  have ha : (∑ i, v i*A i) = 0 := by
    have ha' := (mul_eq_zero.mp ht).resolve_right hq.ne'
    exact_mod_cast ha'
  rw [ha, zero_zsmul, zero_add] at h
  exact ⟨ha, fun j ↦ congrFun (hind _ h) j⟩

#print axioms reconstruct
#print axioms cut_pos
#print axioms cut_linear
#print axioms cut_zero
#print axioms coordinate_sum
#print axioms zero_coordinates

end AFFreeBasisRefinement
