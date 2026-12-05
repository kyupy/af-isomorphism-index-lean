import ScheduledMatrixLifts
import BasisAvailability
import PaddedMatrixTheory

/-! Actual AF completions of the effective scheduled sequence, and their
canonical ordered rank presentations. -/

open scoped Ordinal Matrix.Norms.L2Operator

namespace AFScheduledMatrix

noncomputable section
open AFSchedulerLimit AFEffectiveScaled
open AFAlgebraicLimit AFAlgebraicLimit.IsometricSequence
open AFPrimeObstruction.FiniteStageExtraction AFPrimeObstruction.ScaledRankBatch
open AFContinuousGame AFContinuousGame.CanonicalRankGame

variable {α : Type} [Preorder α] [DecidableLT α] [Encodable α]
  {p : ℕ → ℕ} (c : Chain α p)

private theorem natLinearDirected :
    DirectedSystem (Ranks c) (fun {i j} h =>
      ((transition c i j h).toNatLinearMap : Ranks c i → Ranks c j)) where
  map_self := by
    intro i x
    change transition c i i le_rfl x = x
    rw [transition_apply, composite_self, Matrix.one_mulVec]
  map_map := by
    intro k j i h g x
    change transition c j k g (transition c i j h x) = transition c i k (h.trans g) x
    simp only [transition_apply]
    rw [Matrix.mulVec_mulVec, composite_trans c h g]

/-- Use Mathlib's checked comparison of the direct-sum and disjoint-union
quotient models of the same directed system. -/
def toSchedulerLimit : RankLimit (rankSystem c) ≃+ Limit c := by
  letI := natLinearDirected c
  exact (Module.DirectLimit.linearEquiv (Ranks c)
    (fun i j h => (transition c i j h).toNatLinearMap)).symm.toAddEquiv

@[simp] theorem toSchedulerLimit_leg (i : ℕ) (x : Ranks c i) :
    toSchedulerLimit c (rankLeg (rankSystem c) i x) = of c i x := rfl

@[simp] theorem toSchedulerLimit_unit :
    toSchedulerLimit c (rankUnit (rankSystem c)) = limitUnit c := rfl

/-- The two quotient models have the same positive cone, not just the
same underlying group. -/
theorem toSchedulerLimit_positive (x : RankLimit (rankSystem c)) :
    LimitCone (rankSystem c) x ↔ Positive c (toSchedulerLimit c x) := by
  constructor
  · rintro ⟨i, v, hv⟩
    change rankLeg (rankSystem c) i (castRank v) = x at hv
    refine ⟨i, castRank v, fun k => Int.natCast_nonneg _, ?_⟩
    exact (toSchedulerLimit_leg c i (castRank v)).symm.trans (congrArg (toSchedulerLimit c) hv)
  · rintro ⟨i, v, hnonneg, he⟩
    let n : Dim (Blocks c) i := fun k => (v k).toNat
    have hn : castRank n = v := funext (fun k => Int.toNat_of_nonneg (hnonneg k))
    refine ⟨i, n, (toSchedulerLimit c).injective ?_⟩
    change toSchedulerLimit c (rankLeg (rankSystem c) i (castRank n)) = toSchedulerLimit c x
    rw [hn, toSchedulerLimit_leg]
    exact he

variable (α) [DecidableEq α] (p)

/-- The computed chain, exact (possibly nonmonic) rank maps, and the
specific scaled strict tree group from the effective construction. -/
abbrev computedChain := AFBasisAvailability.chain α p
abbrev computedRankSystem := rankSystem (computedChain α p)

/-- Identify the analytic chart's canonical rank system with the
scheduled strict split tree group, including cone and marked unit. -/
def computedIdentification :
    QuotientIdentification (computedRankSystem α p) (AFBasisAvailability.Kernel α p) where
  equiv := (toSchedulerLimit (computedChain α p)).trans (AFBasisAvailability.limitIso α p)
  unit_eq := by
    change AFBasisAvailability.limitIso α p
      (toSchedulerLimit (computedChain α p) (rankUnit (computedRankSystem α p))) = _
    rw [toSchedulerLimit_unit, AFBasisAvailability.limit_unit]
  cone_iff x := by
    rw [toSchedulerLimit_positive]
    change Positive (computedChain α p) (toSchedulerLimit (computedChain α p) x) ↔
      AFTraceKernel.Pos (AFBasisAvailability.limitIso α p (toSchedulerLimit (computedChain α p) x))
    simpa only [AFSchedulerLimit.Le, sub_zero, map_zero, AFTraceKernel.Pos] using
      AFBasisAvailability.limit_order α p 0 (toSchedulerLimit (computedChain α p) x)

/-- Actual ambient unital C*-algebra of the computed finite matrix stages. -/
abbrev ComputedAF := (isometricSequence (computedChain α p)).Completed

theorem computedTrace_positive (x : RankLimit (computedRankSystem α p))
    (hx : LimitCone (computedRankSystem α p) x) : 0 ≤ (computedIdentification α p).trace x := by
  change 0 ≤ AFTraceKernel.traceQ ((computedIdentification α p).equiv x)
  rcases (AFTraceKernel.cone _).mp (((computedIdentification α p).cone_iff x).mp hx) with h | h
  · rw [h, map_zero]
  · exact h.le

theorem computedTrace_unit : (computedIdentification α p).trace (rankUnit (computedRankSystem α p)) = 1 := by
  change AFTraceKernel.traceQ ((computedIdentification α p).equiv
    (rankUnit (computedRankSystem α p))) = 1
  rw [(computedIdentification α p).unit_eq, AFTraceKernel.traceQ_unit]

/-- Named cyclic trace on the actual computed AF completion. -/
def computedAFTrace : ComputedAF α p →L[ℂ] ℂ :=
  (isometricSequence (computedChain α p)).normalizedCompletedTrace
    (computedIdentification α p).trace (stagePoint (computedChain α p))
    (analytic_rank_law (computedChain α p))
    (computedTrace_positive α p) (computedTrace_unit α p)

/-- The actual compatible finite matrix presentation supplied by the computed stages. -/
def computedAFPresentation :
    MatrixChainRealization (computedRankSystem α p)
      (isometricSequence (computedChain α p)).completedStageChain
      (computedIdentification α p).trace (computedAFTrace α p).toLinearMap :=
  (isometricSequence (computedChain α p)).normalizedMatrixPresentation
    (computedIdentification α p).trace (stagePoint (computedChain α p))
    (analytic_rank_law (computedChain α p))
    (computedTrace_positive α p) (computedTrace_unit α p)

end
end AFScheduledMatrix

#print axioms AFScheduledMatrix.toSchedulerLimit_positive
#print axioms AFScheduledMatrix.computedIdentification
#print axioms AFScheduledMatrix.computedAFPresentation
