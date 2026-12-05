import BratteliStages
import DoubleSquare
import Mathlib.Algebra.Star.Subalgebra

/-!
# A single anchored move between finite-dimensional stages

Start from an existing match of the old stages. The move selects a larger
stage on one side; a prescribed compatible multiplicity matrix gives a
reply inside a larger target stage. Unitary adjustment makes the reply
agree exactly on the old matched algebra, preserving its anchors.
-/

open scoped BigOperators
open Matrix

namespace AFFiniteMove
open AFBratteli
open AFFiniteConjugacy (matrixUnit product_repr_conjugates_of_trace)
open AFFiniteConjugacy.Exactification (postConj postConj_apply postConj_injective_iff)

section BlockTrace
variable {J : Type*}
variable {b : J → ℕ}
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Inner adjustment of a reply preserves all target-block matrix traces. -/
theorem trace_postConj (u : unitary (Stage b))
    (f : A →⋆ₐ[ℂ] Stage b) (x : A) (j : J) :
    (postConj u f x j).trace = (f x j).trace := by
  rw [postConj_apply]
  have hu := congrFun (Unitary.coe_star_mul_self u) j
  change star ((u : Stage b) j) * (u : Stage b) j = 1 at hu
  change (((u : Stage b) j) * f x j * star ((u : Stage b) j)).trace = _
  rw [Matrix.trace_mul_cycle, hu, one_mul]

end BlockTrace

section Move
variable {I I' K J : Type*}
variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {d : I → ℕ} {d' : I' → ℕ} {a : K → ℕ} {b : J → ℕ}

/-- Left extension from an old match: an actual injective reply in the target
stage, with the prescribed rank multiplicities, exists once the prescribed
matrix's composite agrees on the old block generators. Restricting to the
range gives an actual finite-dimensional matched algebra. The conclusion
preserves all old anchors, not just rank-one data. A move on the right is
obtained by swapping the two sides and using the inverse of the old match. -/
theorem extend_anchored_stage
    (h : Stage d ≃⋆ₐ[ℂ] Stage d')
    (iLeft : Stage d →⋆ₐ[ℂ] Stage a) (iRight : Stage d' →⋆ₐ[ℂ] Stage b)
    (p : ∀ i, Fin (d i))
    (n : Matrix K I ℕ) {m : Matrix J K ℕ} (hm : UnitalDims a b m)
    (cover : ∀ k, ∃ j, 0 < m j k)
    (leftMult : ∀ i k, (iLeft (matrixUnit i (p i) (p i)) k).trace = (n k i : ℂ))
    (matchOld : ∀ i j, (iRight (h (matrixUnit i (p i) (p i))) j).trace = ((m * n) j i : ℂ)) :
    ∃ φ : Stage a →⋆ₐ[ℂ] Stage b,
      Function.Injective φ ∧
      (∀ x : Stage d, φ (iLeft x) = iRight (h x)) ∧
      (∀ k (q : Fin (a k)) j, (φ (matrixUnit k q q) j).trace = (m j k : ℂ)) ∧
      (∃ E : Stage a ≃⋆ₐ[ℂ] φ.range, ∀ y : Stage a, (E y : Stage b) = φ y) := by
  let candidate : Stage a →⋆ₐ[ℂ] Stage b := lift hm
  let target : Stage d →⋆ₐ[ℂ] Stage b := iRight.comp h.toStarAlgHom
  have same (i : I) (j : J) :
      ((candidate.comp iLeft) (matrixUnit i (p i) (p i)) j).trace =
        (target (matrixUnit i (p i) (p i)) j).trace := by
    change (lift hm (iLeft (matrixUnit i (p i) (p i))) j).trace =
      (iRight (h (matrixUnit i (p i) (p i))) j).trace
    rw [trace_lift, matchOld]
    simp only [leftMult, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
  obtain ⟨u, hu⟩ := product_repr_conjugates_of_trace
    (N := fun i => Fin (d i)) (T := fun j => Fin (b j)) (candidate.comp iLeft) target p same
  let φ := postConj u candidate
  have hi : Function.Injective φ :=
    (postConj_injective_iff u candidate).2 (lift_injective hm cover)
  refine ⟨φ, hi, ?_, ?_, StarAlgEquiv.ofInjective φ hi, fun _ => rfl⟩
  · exact hu
  · intro k q j
    change (postConj u candidate (matrixUnit k q q) j).trace = _
    rw [trace_postConj]
    exact trace_rankOne_lift hm k q j

end Move
end AFFiniteMove

#print axioms AFFiniteMove.trace_postConj
#print axioms AFFiniteMove.extend_anchored_stage
