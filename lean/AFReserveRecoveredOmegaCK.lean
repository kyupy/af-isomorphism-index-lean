import AFReserveRecoveredEndToEnd
import AFChurchKleeneSum

/-! The same actual recovered AF endpoint at the verified Church–Kleene
ordinal. The only remaining mathematical input beyond a uniform PR tree
family is the one-sided classifier on its positive synchronized trees. -/
namespace AFReserveRecoveredEndToEnd

open AFReserveRecoveredStage AFRecoveredUniformFamily AFRecoveredOmegaSourceSpec
open AFKleeneBrouwer AFScheduledMatrix AFContinuousGame.StandardTracial
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

theorem conditional_fixed_target_omegaCK {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s))
    (classifier : PositiveClassifier trees AFChurchKleene.omegaCK) :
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
  exact conditional_fixed_target h (fun _ _ ha hb => AFChurchKleeneSum.add_lt_omegaCK ha hb) classifier

end AFReserveRecoveredEndToEnd
