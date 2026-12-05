import RecoveredFinalComposition
import RecoveredRealSyntax

namespace AFRecoveredHeadline

open AFRecoveredUniformFamily AFRecoveredFixedTarget AFScheduledMatrix
open AFContinuousGame.StandardTracial
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

theorem tree_family_real_tracial_theory (F : Family) {trees : ℕ → List ℕ → Bool} {r : ℕ}
    (h : SourceSpec F trees r) (e : ℕ) :
    IsSimpleRing (Algebra F e) ∧
    (∃! σ : Algebra F e →L[ℂ] ℂ,
      AFTracialStage.Cyclic σ.toLinearMap ∧ (∀ x, 0 ≤ σ (star x * x)) ∧ σ 1 = 1) ∧
    (∀ φ : RealExpression (Fin.elim0 : Fin 0 → ℝ≥0),
      φ.value (computedAFTrace (Pad F e) labels).toLinearMap (fun i ↦ i.elim0) =
        φ.value (computedAFTrace (Pad F r) labels).toLinearMap (fun i ↦ i.elim0)) ∧
    (Nonempty (Algebra F e ≃⋆ₐ[ℂ] Algebra F r) ↔ HasBranch (trees e)) := by
  obtain ⟨hs, ht, _, hi⟩ := AFRecoveredFinalComposition.tree_family_end_to_end F h e
  exact ⟨hs, ht, AFRecoveredFixedTheory.same_real_tracial_sentences F e r, hi⟩

end AFRecoveredHeadline

#print axioms AFRecoveredHeadline.tree_family_real_tracial_theory
