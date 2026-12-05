import RecoveredAmbientNames

/-! Exact Gaussian-rational trace output for every valid natural name in the
actual scheduled AF completion. -/

namespace AFDenseSymbolTrace

open AFDenseStageCode AFExecutablePresentation AFRecoveredAmbientNames AFScheduledMatrix
open AFAlgebraicLimit AFAlgebraicLimit.IsometricSequence AFAlgebraicLimit.WeightedStages
open AFPrimeObstruction.FiniteStageExtraction
open scoped Matrix.Norms.L2Operator

variable (α : Type) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
  (p : ℕ → ℕ)

theorem canonicalWeight_eq (n : ℕ) (j : Fin (blocks α p n)) :
    quotientWeights (computedRankSystem α p) (computedIdentification α p).trace n j =
      weight α p n j := by
  rw [weight_exact]
  change AFTraceKernel.traceQ (AFBasisAvailability.limitIso α p (toSchedulerLimit (computedChain α p)
    (rankLeg (computedRankSystem α p) n (Pi.single j 1)))) = _
  rw [toSchedulerLimit_leg]
  change AFTraceKernel.traceQ (AFSchedulerLimit.evalLimit (computedChain α p)
    (AFSchedulerLimit.of (computedChain α p) n (Pi.single j 1))) = _
  rw [AFSchedulerLimit.evalLimit_of, AFSchedulerLimit.evaluate_at]
  have h : (∑ k : Fin (blocks α p n), (Pi.single j (1 : ℤ) : Fin (blocks α p n) → ℤ) k •
      AFEffectiveScaled.value α p (className α p n k)) =
      AFEffectiveScaled.value α p (className α p n j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  exact congrArg AFTraceKernel.traceQ h

/-- The normalized ambient trace on a dense symbol is a literal Gaussian
rational, with the executable rank-one stage weights. -/
theorem denote_trace (x : Symbol α p) :
    scalar (denseTrace (weight α p x.1) x.2) =
      computedAFTrace α p (denote α p x) := by
  rw [denseTrace_interpret]
  let R := computedRankSystem α p
  let t := (computedIdentification α p).trace
  let D : IsometricSequence (fun n => AFBratteli.Stage (R.dim n)) := Seq α p
  let y : AFBratteli.Stage (R.dim x.1) :=
    permute (ordering α p x.1) (interpret x.2)
  have he : D.normalizedCompletedTrace t (stagePoint (computedChain α p))
      (analytic_rank_law (computedChain α p)) (computedTrace_positive α p)
      (computedTrace_unit α p) (D.completedLeg x.1 y) = matrixTraceFamily t x.1 y := by
    unfold normalizedCompletedTrace completedMatrixTrace
    exact D.completedTrace_leg (matrixTraceFamily t)
      (D.matrixTraceFamily_coherent t (stagePoint (computedChain α p))
        (analytic_rank_law (computedChain α p))) 1 _ x.1 y
  change _ = D.normalizedCompletedTrace t (stagePoint (computedChain α p))
    (analytic_rank_law (computedChain α p)) (computedTrace_positive α p)
    (computedTrace_unit α p) (D.completedLeg x.1 y)
  rw [he, matrixTraceFamily, weightedTraceLin_apply]
  change (∑ j, (weight α p x.1 j : ℂ) * (interpret x.2 j).trace) =
    ∑ j, (quotientWeights (computedRankSystem α p) (computedIdentification α p).trace
      x.1 j : ℂ) * (permute (ordering α p x.1) (interpret x.2) j).trace
  simp only [canonicalWeight_eq, trace_permute]

def rawTrace (n : ℕ) : Option QI :=
  (parseSymbol α p n).map fun x => denseTrace (weight α p x.1) x.2

theorem rawTrace_decode (n : ℕ) :
    (rawTrace α p n).map scalar =
      (decode α p n).map (computedAFTrace α p) := by
  cases hn : parseSymbol α p n <;>
    simp only [rawTrace, decode, hn, Option.map_none, Option.map_some, denote_trace]

#print axioms canonicalWeight_eq
#print axioms rawTrace_decode

end AFDenseSymbolTrace
