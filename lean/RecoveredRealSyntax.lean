import RecoveredFixedTheory
import StandardRealTracialFormula
import CompletedTraceStates

/-! The recovered computably coded completions have the same actual
named trace theory in the full ordinary real-valued finitary syntax. -/
namespace AFRecoveredFixedTheory

open AFRecoveredUniformFamily AFScheduledMatrix AFContinuousGame
open AFContinuousGame.StandardTracial AFAlgebraicLimit
open scoped NNReal Matrix.Norms.L2Operator

noncomputable section

private theorem output_nontrivial (F : Family) (e : ℕ) : Nontrivial (Algebra F e) := by
  let T := computedAFTrace (Pad F e) labels
  have h1 : T 1 = 1 :=
    IsometricSequence.normalizedCompletedTrace_one (computedIdentification (Pad F e) labels).trace
      (isometricSequence (computedChain (Pad F e) labels)) (stagePoint (computedChain (Pad F e) labels))
      (analytic_rank_law (computedChain (Pad F e) labels)) (computedTrace_positive (Pad F e) labels)
      (computedTrace_unit (Pad F e) labels)
  refine ⟨⟨0,1,?_⟩⟩
  intro he
  have hz := congrArg T he
  rw [map_zero, h1] at hz
  exact zero_ne_one hz

theorem same_standard_tracial_sentences (F : Family) (e r : ℕ)
    (φ : Expression (Fin.elim0 : Fin 0 → ℝ≥0)) :
    φ.value (computedAFTrace (Pad F e) labels).toLinearMap (fun i ↦ i.elim0) =
      φ.value (computedAFTrace (Pad F r) labels).toLinearMap (fun i ↦ i.elim0) := by
  rw [← Expression.compile_eval φ (computedAFTrace (Pad F e) labels),
    ← Expression.compile_eval φ (computedAFTrace (Pad F r) labels)]
  exact same_named_tracial_theory F e r φ.compile

/-- No restriction on finite continuous connectives, including real-valued
ones that are not globally bounded or uniformly continuous. No SourceSpec
or branch hypothesis is needed for the language comparison. -/
theorem same_real_tracial_sentences (F : Family) (e r : ℕ)
    (φ : RealExpression (Fin.elim0 : Fin 0 → ℝ≥0)) :
    φ.value (computedAFTrace (Pad F e) labels).toLinearMap (fun i ↦ i.elim0) =
      φ.value (computedAFTrace (Pad F r) labels).toLinearMap (fun i ↦ i.elim0) := by
  let : Nontrivial (Algebra F e) := output_nontrivial F e
  let : Nontrivial (Algebra F r) := output_nontrivial F r
  let τX := computedAFTrace (Pad F e) labels
  let τY := computedAFTrace (Pad F r) labels
  let T : ℝ≥0 := max ‖τX‖₊ ‖τY‖₊
  obtain ⟨R, ψ, hψ⟩ := φ.exists_normalized T
  have hX : ‖τX‖ ≤ (T : ℝ) := by exact_mod_cast le_max_left ‖τX‖₊ ‖τY‖₊
  have hY : ‖τY‖ ≤ (T : ℝ) := by exact_mod_cast le_max_right ‖τX‖₊ ‖τY‖₊
  obtain ⟨bX, eX⟩ := hψ _ τX hX (fun i ↦ i.elim0)
  obtain ⟨bY, eY⟩ := hψ _ τY hY (fun i ↦ i.elim0)
  have h := same_standard_tracial_sentences F e r ψ
  change ψ.value τX.toLinearMap (fun i ↦ i.elim0) =
    ψ.value τY.toLinearMap (fun i ↦ i.elim0) at h
  rw [eX, eY] at h
  rw [← signedNormalize_recover R.property bX, ← signedNormalize_recover R.property bY, h]

end
end AFRecoveredFixedTheory

#print axioms AFRecoveredFixedTheory.same_standard_tracial_sentences
#print axioms AFRecoveredFixedTheory.same_real_tracial_sentences
