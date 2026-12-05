import NormalizedStageTraces
import FiniteRankMetric

/-! Positivity and unit normalization of the distinguished trace in the
actual completed matrix model. Uniqueness and simplicity are separate. -/

open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace AFAlgebraicLimit.IsometricSequence

noncomputable section

open UniformSpace
open AFPrimeObstruction.FiniteStageExtraction
open AFPrimeObstruction.FiniteRankLift
open AFContinuousGame.CanonicalRankGame AFBratteli
open AFAlgebraicLimit.WeightedStages

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {R : RankSystem I} (t : RankLimit R →+ ℚ)

private theorem matrixTraceFamily_agrees_weighted (n : ℕ) (x : AFBratteli.Stage (R.dim n)) :
    matrixTraceFamily t n x = AFPrimeObstruction.FiniteRankLift.weightedTrace
      (quotientWeights R t n) x := by
  rw [matrixTraceFamily, weightedTraceLin_apply]
  rfl

variable (D : IsometricSequence (fun n => AFBratteli.Stage (R.dim n)))
  (p : ∀ n j, Fin (R.dim n j))
  (rankLaw : ∀ {i j} (h : i ≤ j) k,
    R.move h (Pi.single k 1) =
      castRank (fun l => actualMult (D.map h) (p i) l k))
variable (positive : ∀ x, LimitCone R x → 0 ≤ t x) (unit : t (rankUnit R) = 1)

@[simp] theorem normalizedCompletedTrace_one :
    D.normalizedCompletedTrace t p rankLaw positive unit 1 = 1 := by
  rw [← map_one (D.completedLeg 0)]
  change D.completedTrace (matrixTraceFamily t) (D.matrixTraceFamily_coherent t p rankLaw) 1 _ (D.completedLeg 0 1) = 1
  rw [D.completedTrace_leg, matrixTraceFamily_agrees_weighted, weightedTrace_one,
    quotientWeights_scaled t unit, Rat.cast_one]

/-- The normalized trace is nonnegative on every star square, including
elements represented only in the completion rather than a finite stage. -/
theorem normalizedCompletedTrace_star_mul_self_nonneg (z : D.Completed) :
    0 ≤ D.normalizedCompletedTrace t p rankLaw positive unit (star z * z) := by
  let τ := D.normalizedCompletedTrace t p rankLaw positive unit
  change 0 ≤ τ (star z * z)
  have hc : Continuous (fun y : D.Completed => τ (star y * y)) :=
    τ.continuous.comp (continuous_star.mul continuous_id)
  refine Completion.induction_on z ?_ ?_
  · change IsClosed {a : D.Completed | 0 ≤ τ (star a * a)}
    simp only [Complex.nonneg_iff, Set.ofPred_and]
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hc))
  · intro z
    obtain ⟨i, x, rfl⟩ := D.leg_covered z
    change 0 ≤ τ (star (D.completedLeg i x) * D.completedLeg i x)
    rw [← map_star, ← map_mul]
    change 0 ≤ D.completedTrace (matrixTraceFamily t) (D.matrixTraceFamily_coherent t p rankLaw) 1 _
      (D.completedLeg i (star x * x))
    rw [D.completedTrace_leg, matrixTraceFamily_agrees_weighted]
    exact weightedTrace_sq_nonneg _ (quotientWeights_nonneg t positive i) x

end
end AFAlgebraicLimit.IsometricSequence

#print axioms AFAlgebraicLimit.IsometricSequence.normalizedCompletedTrace_one
#print axioms AFAlgebraicLimit.IsometricSequence.normalizedCompletedTrace_star_mul_self_nonneg
