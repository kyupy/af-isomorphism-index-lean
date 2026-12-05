import AFReserveRecoveredStage
import AFRecoveredHeadline

/-! End-to-end checkpoint on the exact recovered reserve family. The one-sided
positive Harrison classifier is explicit; the result uses the existing
completed-algebra and normalized real tracial sentence theorems. -/
namespace AFReserveRecoveredEndToEnd

open AFReserveRecoveredStage AFRecoveredUniformFamily AFRecoveredOmegaSourceSpec
open AFKleeneBrouwer AFScheduledMatrix AFContinuousGame.StandardTracial
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

theorem conditional_fixed_target {trees : ℕ → Tree} {κ : Ordinal.{0}}
    (h : Primrec₂ (fun i s => (trees i).accepts s))
    (hκ : ∀ ⦃a b : Ordinal.{0}⦄, a < κ → b < κ → a + b < κ)
    (classifier : PositiveClassifier trees κ) :
    Staged trees ∧
      AFRecoveredFixedTarget.SourceSpec (recovered trees) (sourceTrees (shifted trees)) 0 ∧
      ∀ i,
        IsSimpleRing (Algebra (recovered trees) (i + 1)) ∧
        (∃! σ : Algebra (recovered trees) (i + 1) →L[ℂ] ℂ,
          AFTracialStage.Cyclic σ.toLinearMap ∧ (∀ x, 0 ≤ σ (star x * x)) ∧ σ 1 = 1) ∧
        (∀ φ : RealExpression (Fin.elim0 : Fin 0 → ℝ≥0),
          φ.value (computedAFTrace (Pad (recovered trees) (i + 1)) labels).toLinearMap
            (fun j ↦ j.elim0) =
          φ.value (computedAFTrace (Pad (recovered trees) 0) labels).toLinearMap
            (fun j ↦ j.elim0)) ∧
        (Nonempty (Algebra (recovered trees) (i + 1) ≃⋆ₐ[ℂ] Algebra (recovered trees) 0) ↔
          HasBranch (trees i)) := by
  let spec := conditional_source h hκ classifier
  exact ⟨staged h, spec, fun i =>
    AFRecoveredHeadline.tree_family_real_tracial_theory (recovered trees) spec (i + 1)⟩

end AFReserveRecoveredEndToEnd
