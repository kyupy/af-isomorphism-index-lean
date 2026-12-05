import CompletedSequentialUnion
import CanonicalRankCharts
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! Bridge the canonical completion of an actual finite matrix nesting to
the matrix-realization interface of the tracial rank-to-metric theorem. -/

open scoped BigOperators Matrix.Norms.L2Operator

namespace AFAlgebraicLimit.IsometricSequence

noncomputable section
universe u

open UniformSpace
open AFContinuousGame AFContinuousGame.CanonicalRankGame
open AFPrimeObstruction.FiniteStageExtraction
open AFBratteli AFAlgebraicLimit.WeightedStages

section DenseChain

variable {S : ℕ → Type} [∀ n, CStarAlgebra (S n)] [∀ n, FiniteDimensional ℂ (S n)]
  (D : IsometricSequence S)

/-- The actual subalgebra ranges in the completion form an increasing
norm-dense finite-dimensional chain. -/
def completedStageChain : TracialStageChain D.Completed where
  obj n := (D.completedLeg n).range
  mono i j h := by
    rintro _ ⟨x, rfl⟩
    exact ⟨D.map h x, D.completedLeg_coherent h x⟩
  finite n :=
    Module.Finite.equiv (StarAlgEquiv.ofInjective (D.completedLeg n)
      (D.completedLeg_isometry n).injective).toAlgEquiv.toLinearEquiv
  dense := D.completedLegs_dense

end DenseChain

section MatrixPresentation

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {R : RankSystem I}
variable (D : IsometricSequence (fun n => Stage (R.dim n))) (t : RankLimit R →+ ℚ)
variable (p : ∀ n j, Fin (R.dim n j))
variable (rankLaw : ∀ {i j} (h : i ≤ j) k,
  R.move h (Pi.single k 1) = castRank (fun l => actualMult (D.map h) (p i) l k))

/-- The canonical complex linear form at each stage, weighted by the
given additive trace of its canonical rank generators. -/
def matrixTraceFamily (n : ℕ) : Stage (R.dim n) →ₗ[ℂ] ℂ :=
  weightedTraceLin (fun j => (quotientWeights R t n j : ℂ))

include p rankLaw
/-- The canonical rank law alone gives exact trace compatibility along
all actual transitions, with no agreement postulate at the completion. -/
theorem matrixTraceFamily_coherent {i j : ℕ} (h : i ≤ j) (x : Stage (R.dim i)) :
    matrixTraceFamily t j (D.map h x) = matrixTraceFamily t i x := by
  apply weightedTraceLin_coherent (D.map h) (p i) (p j)
    (actualMult (D.map h) (p i)) (matches_actualMult (D.map h) (p i)) _ _ _ x
  intro k
  let m : I j → I i → ℕ := fun l k => actualMult (D.map h) (p i) l k
  have hc : R.move h (Pi.single k 1) = castRank (fun l => m l k) := rankLaw h k
  have he := quotient_weight_formula R t j (castRank (fun l => m l k))
  have hco : rankLeg R j (castRank (fun l => m l k)) = rankLeg R i (Pi.single k 1) := by
    rw [← hc, rankLeg_coherent]
  rw [hco] at he
  change quotientWeights R t i k = _ at he
  simp only [castRank, Int.cast_natCast] at he
  change (quotientWeights R t i k : ℂ) =
    ∑ l, (m l k : ℂ) * (quotientWeights R t j l : ℂ)
  exact_mod_cast (show quotientWeights R t i k =
    ∑ l, (m l k : ℚ) * quotientWeights R t j l from
    he.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)))

/-- The bounded weighted trace in the actual canonical completion. -/
def completedMatrixTrace (M : ℝ)
    (bound : ∀ i x, ‖matrixTraceFamily t i x‖ ≤ M * ‖x‖) :
    D.Completed →L[ℂ] ℂ :=
  D.completedTrace (matrixTraceFamily t) (D.matrixTraceFamily_coherent t p rankLaw) M bound

/-- The rank-to-metric game's true analytic presentation is supplied by an
actual matrix sequence, its checked canonical rank transition law, and a
common bound on the rank-weighted stage trace forms. -/
def completedMatrixPresentation (M : ℝ)
    (bound : ∀ i x, ‖matrixTraceFamily t i x‖ ≤ M * ‖x‖) :
    MatrixChainRealization R D.completedStageChain t
      (D.completedMatrixTrace t p rankLaw M bound).toLinearMap where
  leg := D.completedLeg
  injective i := (D.completedLeg_isometry i).injective
  onto _ := rfl
  point := p
  transition h := D.map h
  coherent h := StarAlgHom.ext (D.completedLeg_coherent h)
  rank_transition h k := rankLaw h k
  cyclic := D.completedTrace_cyclic (matrixTraceFamily t)
    (D.matrixTraceFamily_coherent t p rankLaw) M bound (fun i => weightedTraceLin_cyclic _)
  trace_leg i j := by
    change D.completedTrace (matrixTraceFamily t)
      (D.matrixTraceFamily_coherent t p rankLaw) M bound
      (D.completedLeg i (AFFiniteConjugacy.matrixUnit j (p i j) (p i j))) = _
    rw [D.completedTrace_leg]
    exact weightedTraceLin_rankOne _ j (p i j)

end MatrixPresentation
end
end AFAlgebraicLimit.IsometricSequence

#print axioms AFAlgebraicLimit.IsometricSequence.completedStageChain
#print axioms AFAlgebraicLimit.IsometricSequence.matrixTraceFamily_coherent
#print axioms AFAlgebraicLimit.IsometricSequence.completedMatrixPresentation
