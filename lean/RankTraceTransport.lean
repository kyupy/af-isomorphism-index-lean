import RankRefinement

/-!
The exact trace test for a reply realizing a prescribed multiplicity
matrix. The two traces may be restrictions of traces on different
ambient algebras. Their compatibility is an explicit input.
-/

open scoped BigOperators
open Matrix

namespace AFFiniteMove
open AFBratteli
open AFFiniteConjugacy (matrixUnit)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {a : I → ℕ} {b : J → ℕ}

/-- A reply preserves the entire cyclic trace iff the source rank-one
weights are the pullback of the target rank-one weights through its
prescribed multiplicity matrix. Normalization and positivity are not
needed here, and stage-to-ambient weight compatibility is not assumed
unless supplied by the caller. -/
theorem preserves_trace_iff_mult_weights
    (f : Stage a →⋆ₐ[ℂ] Stage b)
    (p : ∀ i, Fin (a i)) (q : ∀ j, Fin (b j))
    (m : Matrix J I ℕ) (mult : MatchesMultiplicity f p m)
    (τ : Stage a →ₗ[ℂ] ℂ) (σ : Stage b →ₗ[ℂ] ℂ)
    (cycτ : AFTracialStage.Cyclic τ) (cycσ : AFTracialStage.Cyclic σ) :
    (∀ x, τ x = σ (f x)) ↔
    (∀ i, τ (matrixUnit i (p i) (p i)) =
      ∑ j, (m j i : ℂ) * σ (matrixUnit j (q j) (q j))) := by
  have hσ (i : I) :
      σ (f (matrixUnit i (p i) (p i))) =
        ∑ j, (m j i : ℂ) * σ (matrixUnit j (q j) (q j)) := by
    have h := AFTracialStage.cyclic_stage_apply (N := fun j => Fin (b j))
      σ cycσ q (f (matrixUnit i (p i) (p i)))
    change σ (f (matrixUnit i (p i) (p i))) =
      ∑ j, (f (matrixUnit i (p i) (p i)) j).trace * σ (matrixUnit j (q j) (q j)) at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    rw [mult i j]
  have ht : AFTracialStage.Cyclic (σ.comp f.toAlgHom.toLinearMap) :=
    AFTracialStage.cyclic_comp σ cycσ f.toAlgHom
  have h := AFTracialStage.cyclic_stage_eq_iff (N := fun i => Fin (a i))
    τ (σ.comp f.toAlgHom.toLinearMap) cycτ ht p
  change (∀ x, τ x = (σ.comp f.toAlgHom.toLinearMap) x) ↔ _
  rw [← LinearMap.ext_iff]
  change (τ = σ.comp f.toAlgHom.toLinearMap) ↔ _
  refine h.trans (forall_congr' (fun i => ?_))
  change (τ (matrixUnit i (p i) (p i)) = σ (f (matrixUnit i (p i) (p i)))) ↔ _
  rw [hσ]

end AFFiniteMove

#print axioms AFFiniteMove.preserves_trace_iff_mult_weights
