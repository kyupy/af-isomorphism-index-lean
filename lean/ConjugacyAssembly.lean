import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Unitary assembly from matched anchor projections

A matrix unit system is determined up to unitary conjugacy by partial isometries
between one diagonal projection per source block. This is the finite algebraic
assembly step in a finite-dimensional uniqueness argument.
-/

open scoped BigOperators
open Matrix

namespace AFFiniteConjugacy

section Algebraic
variable {D K A : Type*} [Fintype D] [DecidableEq D] [Ring A] [StarRing A]
variable (block : D → K) (a b : D → A) (P Q v : K → A)
variable
    (gramA : ∀ i j, star (a i) * a j = if i = j then P (block i) else 0)
    (gramB : ∀ i j, star (b i) * b j = if i = j then Q (block i) else 0)
    (partA : ∑ i, a i * star (a i) = 1)
    (partB : ∑ i, b i * star (b i) = 1)
    (vP : ∀ k, v k * P k = v k) (Qv : ∀ k, Q k * v k = v k)
    (svv : ∀ k, star (v k) * v k = P k) (vsv : ∀ k, v k * star (v k) = Q k)
    (aP : ∀ i, a i * P (block i) = a i)
    (bQ : ∀ i, b i * Q (block i) = b i)

/-- The summands of the intertwining unitary, one for each diagonal matrix unit. -/
def tile (i : D) : A := b i * v (block i) * star (a i)

omit [Fintype D] [DecidableEq D] in
theorem star_tile (i : D) :
    star (tile block a b v i) = tile block b a (fun k => star (v k)) i := by
  simp [tile, mul_assoc]

include gramA vP in
omit [Fintype D] in
theorem tile_mul_col (i j : D) :
    tile block a b v i * a j = if i = j then b i * v (block i) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [tile, mul_assoc, gramA, ite_eq_left rfl, mul_assoc, vP, ite_eq_left rfl]
  · rw [tile, mul_assoc, gramA, ite_eq_right hij, mul_zero, ite_eq_right hij]

include gramB Qv svv aP in
/-- A one-sided calculation. Swapping the column systems and taking adjoints
yields the other side, so it suffices to verify this identity once. -/
theorem star_sum_tile_mul (i : D) :
    star (tile block a b v i) * (∑ j, tile block a b v j) = a i * star (a i) := by
  rw [star_tile, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp only [tile]
    calc
      _ = (a i * star (v (block i))) * ((star (b i) * b i) * v (block i)) * star (a i) := by
        simp only [mul_assoc]
      _ = a i * star (a i) := by rw [gramB, ite_eq_left rfl, Qv, mul_assoc (a i), svv, aP]
  · intro j _ hn
    simp only [tile]
    calc
      _ = (a i * star (v (block i))) * ((star (b i) * b j) * (v (block j) * star (a j))) := by
        simp only [mul_assoc]
      _ = 0 := by rw [gramB, ite_eq_right hn.symm, zero_mul, mul_zero]
  · simp

include gramA gramB partA partB vP Qv svv vsv aP bQ in
/-- The assembled operator is unitary. -/
theorem sum_tile_unitary :
    (∑ i, tile block a b v i) ∈ unitary A := by
  rw [Unitary.mem_iff]
  have Pstarv : ∀ k, P k * star (v k) = star (v k) := by
    intro k
    have h := congrArg star (vP k)
    have hP : star (P k) = P k := by rw [← svv, star_mul, star_star]
    simpa only [star_mul, hP] using h
  have swap :
      (∑ i, tile block b a (fun k => star (v k)) i) = star (∑ i, tile block a b v i) := by
    rw [star_sum]
    simp only [star_tile]
  constructor
  · rw [star_sum, Finset.sum_mul]
    simp only [star_sum_tile_mul block a b P Q v gramB Qv svv aP, partA]
  · have h :
      star (∑ i, tile block b a (fun k => star (v k)) i) *
        (∑ i, tile block b a (fun k => star (v k)) i) = 1 := by
      rw [star_sum, Finset.sum_mul]
      simp only [star_sum_tile_mul block b a Q P (fun k => star (v k))
        gramA Pstarv (by simpa only [star_star] using vsv) bQ, partB]
    simpa only [swap, star_star] using h

include gramA vP vsv bQ in
/-- Conjugation transports the matrix unit indexed by any two columns of the
same source block. -/
theorem sum_tile_conjugates (i j : D) (same : block i = block j) :
    (∑ l, tile block a b v l) * (a i * star (a j)) * star (∑ l, tile block a b v l)
      = b i * star (b j) := by
  have E (k : D) : (∑ l, tile block a b v l) * a k = b k * v (block k) := by
    rw [Finset.sum_mul]
    simp [tile_mul_col block a b P v gramA vP]
  rw [← mul_assoc, mul_assoc ((∑ l, tile block a b v l) * a i), ← star_mul, E i, E j, ← same]
  simp only [star_mul]
  rw [← mul_assoc (b i * v (block i)), mul_assoc (b i), vsv, bQ]

end Algebraic

section Stages
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]

abbrev Stage (N : I → Type*) := (k : I) → Matrix (N k) (N k) ℂ

/-- The matrix unit eᵢⱼ in a selected block, zero in all other blocks. -/
def matrixUnit (k : I) (i j : N k) : Stage N :=
  Pi.single k (Matrix.single i j 1)

omit [Fintype I] [∀ k, Fintype (N k)] in
private theorem star_matrixUnit (k : I) (i j : N k) :
    star (matrixUnit k i j) = matrixUnit k j i := by
  simp [matrixUnit, Matrix.star_eq_conjTranspose]

omit [Fintype I] in
private theorem matrixUnit_mul_same (k : I) (i j l : N k) :
    matrixUnit k i j * matrixUnit k j l = matrixUnit k i l := by
  simp [matrixUnit, ← Pi.single_mul]

omit [Fintype I] in
private theorem matrixUnit_mul_bad (k : I) (i j l t : N k) (h : j ≠ l) :
    matrixUnit k i j * matrixUnit k l t = 0 := by
  simp [matrixUnit, ← Pi.single_mul, h]

omit [Fintype I] in
private theorem matrixUnit_mul_other (k l : I) (h : k ≠ l) (i j : N k) (r s : N l) :
    matrixUnit k i j * matrixUnit l r s = 0 := by
  funext t
  by_cases ht : t = k
  · subst t
    simp [matrixUnit, Pi.single_eq_of_ne h]
  · simp [matrixUnit, Pi.single_eq_of_ne ht]

omit [Fintype I] in
/-- Fiberwise orthogonality of all matrix-unit columns anchored at `p`. -/
theorem matrixUnit_column_gram (p : ∀ k, N k) (i j : Σ k, N k) :
    star (matrixUnit i.1 i.2 (p i.1)) * matrixUnit j.1 j.2 (p j.1) =
      if i = j then matrixUnit i.1 (p i.1) (p i.1) else 0 := by
  rw [star_matrixUnit]
  rcases i with ⟨k, i⟩
  rcases j with ⟨l, j⟩
  by_cases hkl : k = l
  · subst l
    by_cases hij : i = j
    · subst j
      simp [matrixUnit_mul_same]
    · have h' : (⟨k, i⟩ : Σ k, N k) ≠ ⟨k, j⟩ := by simpa using hij
      rw [ite_eq_right h', matrixUnit_mul_bad k (p k) i j (p k) hij]
  · have h' : (⟨k, i⟩ : Σ k, N k) ≠ ⟨l, j⟩ := fun h => hkl (congrArg Sigma.fst h)
    rw [ite_eq_right h', matrixUnit_mul_other k l hkl]

/-- The diagonal matrix units in all blocks sum to the unital stage's identity. -/
theorem matrixUnit_sum_diag : (∑ i : Σ k, N k, matrixUnit i.1 i.2 i.2) = 1 := by
  funext k
  rw [Fintype.sum_sigma, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp only [Finset.sum_apply, matrixUnit, Pi.single_eq_same, Pi.one_apply]
    exact Matrix.sum_single_one
  · intro t _ ht
    simp [Finset.sum_apply, matrixUnit, Pi.single_eq_of_ne ht.symm]
  · simp

/-- Matrix-unit expansion of the entire finite product. -/
theorem stage_eq_sum (x : Stage N) :
    x = ∑ k, ∑ i : N k, ∑ j : N k, x k i j • matrixUnit k i j := by
  funext t
  rw [Finset.sum_apply, Finset.sum_eq_single t]
  · simp only [Finset.sum_apply, Pi.smul_apply, matrixUnit, Pi.single_eq_same, Matrix.smul_single,
      smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single (x t)
  · intro k _ h
    simp [Finset.sum_apply, matrixUnit, Pi.single_eq_of_ne h.symm]
  · simp

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Actual representations of a finite product of complex matrices are
unitarily conjugate whenever the two images of one rank-one matrix unit per
block have a chosen partial isometry connecting them. Only this hypothesis
needs finite-dimensional projection uniqueness when the target is a matrix algebra. -/
theorem star_hom_conjugates_of_anchors (φ ψ : Stage N →⋆ₐ[ℂ] A) (p : ∀ k, N k)
    (v : I → A)
    (svv : ∀ k, star (v k) * v k = φ (matrixUnit k (p k) (p k)))
    (vsv : ∀ k, v k * star (v k) = ψ (matrixUnit k (p k) (p k)))
    (vP : ∀ k, v k * φ (matrixUnit k (p k) (p k)) = v k)
    (Qv : ∀ k, ψ (matrixUnit k (p k) (p k)) * v k = v k) :
    ∃ u : unitary A, ∀ x, (u : A) * φ x * star (u : A) = ψ x := by
  let D := Σ k, N k
  let col (i : D) := matrixUnit i.1 i.2 (p i.1)
  let a (i : D) := φ (col i)
  let b (i : D) := ψ (col i)
  let P (k : I) := φ (matrixUnit k (p k) (p k))
  let Q (k : I) := ψ (matrixUnit k (p k) (p k))
  have colGram (f : Stage N →⋆ₐ[ℂ] A) (i j : D) :
      star (f (col i)) * f (col j) = if i = j then f (matrixUnit i.1 (p i.1) (p i.1)) else 0 := by
    rw [← map_star, ← map_mul]
    unfold col
    rw [matrixUnit_column_gram]
    by_cases h : i = j <;> simp [h]
  have colDiag (f : Stage N →⋆ₐ[ℂ] A) : (∑ i : D, f (col i) * star (f (col i))) = 1 := by
    simp only [← map_star, ← map_mul, col, star_matrixUnit, matrixUnit_mul_same, ← map_sum]
    rw [matrixUnit_sum_diag (N := N), map_one]
  have colMul (f : Stage N →⋆ₐ[ℂ] A) (i : D) :
      f (col i) * f (matrixUnit i.1 (p i.1) (p i.1)) = f (col i) := by
    change f (matrixUnit i.1 i.2 (p i.1)) * f (matrixUnit i.1 (p i.1) (p i.1)) =
      f (matrixUnit i.1 i.2 (p i.1))
    rw [← map_mul, matrixUnit_mul_same]
  let U : A := ∑ i : D, tile Sigma.fst a b v i
  have hU : U ∈ unitary A := sum_tile_unitary Sigma.fst a b P Q v
    (colGram φ) (colGram ψ) (colDiag φ) (colDiag ψ) vP Qv svv vsv (colMul φ) (colMul ψ)
  refine ⟨⟨U, hU⟩, ?_⟩
  have hunit (k : I) (i j : N k) : U * φ (matrixUnit k i j) * star U = ψ (matrixUnit k i j) := by
    have h := sum_tile_conjugates Sigma.fst a b P Q v (colGram φ) vP vsv (colMul ψ)
      (⟨k,i⟩ : D) (⟨k,j⟩ : D) rfl
    change U * (φ (matrixUnit k i (p k)) * star (φ (matrixUnit k j (p k)))) * star U =
      ψ (matrixUnit k i (p k)) * star (ψ (matrixUnit k j (p k))) at h
    simpa only [← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul_same] using h
  intro x
  change U * φ x * star U = ψ x
  conv_lhs => rw [stage_eq_sum x]
  conv_rhs => rw [stage_eq_sum x]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hunit]

end Stages
end AFFiniteConjugacy

#print axioms AFFiniteConjugacy.sum_tile_unitary
#print axioms AFFiniteConjugacy.sum_tile_conjugates
#print axioms AFFiniteConjugacy.matrixUnit_column_gram
#print axioms AFFiniteConjugacy.matrixUnit_sum_diag
#print axioms AFFiniteConjugacy.stage_eq_sum
#print axioms AFFiniteConjugacy.star_hom_conjugates_of_anchors
