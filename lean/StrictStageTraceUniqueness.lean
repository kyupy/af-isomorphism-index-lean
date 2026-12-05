import ScheduledAFCompletion

/-! Any tracial state on an ambient matrix-chain presentation determines a
positive normalized real state on the canonical ranked quotient. Strict
trace order forces that state, hence all actual stage traces and their
continuous ambient extensions, to coincide. No K₀-continuity import. -/

open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace AFAlgebraicLimit.StrictStageTrace

noncomputable section

open AFPrimeObstruction.FiniteStageExtraction AFPrimeObstruction.ScaledRankBatch
open AFContinuousGame AFContinuousGame.CanonicalRankGame AFBratteli
open AFFiniteConjugacy (matrixUnit)
open AFFiniteMove AFTraceKernel

variable {A : Type} [CStarAlgebra A]
  {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {R : RankSystem I} {CA : TracialStageChain A}
  {t : RankLimit R →+ ℚ} {τ : A →L[ℂ] ℂ}
  (L : MatrixChainRealization R CA t τ.toLinearMap)
  (σ : A →L[ℂ] ℂ)

abbrev rankOne (n : ℕ) (k : I n) : Stage (R.dim n) :=
  matrixUnit k (L.point n k) (L.point n k)

/-- The real weight assigned by the candidate state to an actual rank-one projection. -/
def weight (n : ℕ) (k : I n) : ℝ := (σ (L.leg n (rankOne L n k))).re

omit [∀ n, Fintype (I n)] in
theorem rankOne_nonneg (positive : ∀ x, 0 ≤ σ (star x * x)) (n : ℕ) (k : I n) :
    0 ≤ σ (L.leg n (rankOne L n k)) := by
  have hp : IsStarProjection (rankOne L n k) :=
    AFFiniteConjugacy.matrixUnit_diagonal_projection (N := fun l => Fin (R.dim n l)) k (L.point n k)
  have he := positive (L.leg n (rankOne L n k))
  rwa [← map_star, ← map_mul, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at he

/-- The real additive functional on a finite integer rank stage. -/
def stageState (n : ℕ) : Rank I n →+ ℝ where
  toFun v := ∑ k, (v k : ℝ) * weight L σ n k
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem stageState_single (n : ℕ) (k : I n) :
    stageState L σ n (Pi.single k 1) = weight L σ n k := by
  change (∑ l, (Pi.single (M := fun _ : I n => ℤ) k 1 l : ℝ) * weight L σ n l) = _
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

/-- Cyclicity expresses the actual value on a stage element from its
block traces. This specialization is for a specified integer rank vector. -/
theorem stageState_matches_trace (cyclic : AFTracialStage.Cyclic σ.toLinearMap)
    (n : ℕ) (x : Stage (R.dim n)) (v : Rank I n) (hv : ∀ k, (x k).trace = (v k : ℂ)) :
    (σ (L.leg n x)).re = stageState L σ n v := by
  have ht := AFTracialStage.cyclic_stage_apply (N := fun k => Fin (R.dim n k))
    (σ.toLinearMap.comp (L.leg n).toAlgHom.toLinearMap)
    (AFTracialStage.cyclic_comp σ.toLinearMap cyclic (L.leg n).toAlgHom)
    (L.point n) x
  change σ (L.leg n x) = ∑ k, (x k).trace * σ (L.leg n (rankOne L n k)) at ht
  rw [ht]
  change Complex.reAddGroupHom (∑ k, (x k).trace * σ (L.leg n (rankOne L n k))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hv k]
  simp [Complex.mul_re, weight]

/-- The actual rank-transition law and old-anchor identity make the stage
functionals a compatible cocone. -/
theorem stageState_coherent (cyclic : AFTracialStage.Cyclic σ.toLinearMap)
    {i j : ℕ} (h : i ≤ j) (v : Rank I i) :
    stageState L σ j (R.move h v) = stageState L σ i v := by
  suffices he : (stageState L σ j).comp (R.move h) = stageState L σ i from
    DFunLike.congr_fun he v
  apply rank_hom_ext_columns
  intro k
  change stageState L σ j (R.move h (Pi.single k 1)) =
    stageState L σ i (Pi.single k 1)
  rw [L.rank_transition h k, stageState_single]
  have ht := stageState_matches_trace L σ cyclic j (L.transition h (rankOne L i k))
    (castRank (fun l => actualMult (L.transition h) (L.point i) l k))
    (fun l => by simpa only [rankOne, castRank, Int.cast_natCast]
      using matches_actualMult (L.transition h) (L.point i) k l)
  rw [← ht]
  exact congrArg (fun y : A => (σ y).re) (DFunLike.congr_fun (L.coherent h) (rankOne L i k))

/-- Descend the state to the canonical quotient without presupposing any
map on projections in an already constructed K₀. -/
def rankState (cyclic : AFTracialStage.Cyclic σ.toLinearMap) : RankLimit R →+ ℝ where
  toFun := DirectLimit.lift (fun _ _ h => R.move h) (fun n x => stageState L σ n x)
    (fun _ _ h x => (stageState_coherent L σ cyclic h x).symm)
  map_zero' := DirectLimit.lift_zero (stageState L σ) _
  map_add' := DirectLimit.lift_add (stageState L σ) _

@[simp] theorem rankState_leg (cyclic : AFTracialStage.Cyclic σ.toLinearMap)
    (n : ℕ) (x : Rank I n) :
    rankState L σ cyclic (rankLeg R n x) = stageState L σ n x := rfl

theorem rankState_positive (cyclic : AFTracialStage.Cyclic σ.toLinearMap)
    (positive : ∀ x, 0 ≤ σ (star x * x))
    {x : RankLimit R} (hx : LimitCone R x) : 0 ≤ rankState L σ cyclic x := by
  obtain ⟨i, v, hv⟩ := hx
  change rankLeg R i (castRank v) = x at hv
  rw [← hv, rankState_leg]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg
    (by change (0 : ℝ) ≤ ((v k : ℤ) : ℝ); positivity)
    ((Complex.nonneg_iff.mp (rankOne_nonneg L σ positive i k)).1))

theorem rankState_unit (cyclic : AFTracialStage.Cyclic σ.toLinearMap) (hunit : σ 1 = 1) :
    rankState L σ cyclic (rankUnit R) = 1 := by
  change stageState L σ 0 (castRank (R.dim 0)) = 1
  have h := stageState_matches_trace L σ cyclic 0 (1 : Stage (R.dim 0)) (castRank (R.dim 0))
    (fun k => by simp [Matrix.trace_one, castRank])
  simpa only [map_one, hunit, Complex.one_re] using h.symm

/-- An actual cyclic normalized positive functional on an ambient matrix
presentation of a strict ordered rank group is the prescribed trace. -/
theorem state_unique_of_quotient {H : Type} [AddCommGroup H]
    (E : QuotientIdentification R H) (L : MatrixChainRealization R CA E.trace τ.toLinearMap)
    (cyclic : AFTracialStage.Cyclic σ.toLinearMap)
    (positive : ∀ x, 0 ≤ σ (star x * x)) (hunit : σ 1 = 1) : σ = τ := by
  let q : AFTraceKernel.Group H →+ ℝ := (rankState L σ cyclic).comp E.equiv.symm.toAddMonoidHom
  have hq1 : q AFTraceKernel.unit = 1 := by
    have h := congrArg E.equiv.symm E.unit_eq
    change E.equiv.symm (E.equiv (rankUnit R)) = E.equiv.symm AFTraceKernel.unit at h
    rw [E.equiv.symm_apply_apply] at h
    change rankState L σ cyclic (E.equiv.symm AFTraceKernel.unit) = 1
    rw [← h, rankState_unit L σ cyclic hunit]
  have hqm {x y : AFTraceKernel.Group H} (hxy : Le x y) : q x ≤ q y := by
    have hpos : Pos (y-x) := by
      apply (cone _).mpr
      rcases hxy with h | h
      · rw [h, sub_self]; exact Or.inl rfl
      · right
        rw [map_sub]
        exact sub_pos.mpr h
    have hcone : LimitCone R (E.equiv.symm (y-x)) :=
      (E.cone_iff _).mpr (by rw [E.equiv.apply_symm_apply]; exact hpos)
    have hp := rankState_positive L σ cyclic positive hcone
    change 0 ≤ q (y-x) at hp
    rw [map_sub] at hp
    exact sub_nonneg.mp hp
  have hq := AFTraceKernel.state_unique q hq1 (fun ⦃x y⦄ h => hqm (x := x) (y := y) h)
  have hweights (n : ℕ) (k : I n) :
      σ (L.leg n (rankOne L n k)) = τ (L.leg n (rankOne L n k)) := by
    let x := rankLeg R n (Pi.single k 1)
    have h := DFunLike.congr_fun hq (E.equiv x)
    change rankState L σ cyclic (E.equiv.symm (E.equiv x)) = (E.trace x : ℝ) at h
    rw [E.equiv.symm_apply_apply] at h
    change rankState L σ cyclic (rankLeg R n (Pi.single k 1)) = _ at h
    rw [rankState_leg, stageState_single] at h
    have hτ := L.trace_leg n k
    change τ (L.leg n (rankOne L n k)) = (E.trace x : ℂ) at hτ
    rw [hτ]
    apply Complex.ext
    · simpa [weight] using h
    · have ha := (Complex.nonneg_iff.mp (rankOne_nonneg L σ positive n k)).2
      simpa using ha.symm
  have hlegs (n : ℕ) (x : Stage (R.dim n)) : σ (L.leg n x) = τ (L.leg n x) :=
    (AFTracialStage.ambient_trace_eq_iff (N := fun k => Fin (R.dim n k))
      (L.leg n).toAlgHom (L.leg n).toAlgHom σ.toLinearMap τ.toLinearMap cyclic L.cyclic
      (L.point n)).mpr (hweights n) x
  apply ContinuousLinearMap.ext
  intro x
  let F : Set A := {y | σ y = τ y}
  have hclosed : IsClosed F := isClosed_eq σ.continuous τ.continuous
  have hsub : (⋃ i, (CA.obj i : Set A)) ⊆ F := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    have hi' : y ∈ (L.leg i).range := L.onto i ▸ hi
    obtain ⟨z, rfl⟩ := hi'
    exact hlegs i z
  have he : x ∈ closure (⋃ i, (CA.obj i : Set A)) := by
    rw [CA.dense.closure_eq]
    trivial
  exact closure_minimal hsub hclosed he

end
end AFAlgebraicLimit.StrictStageTrace

#print axioms AFAlgebraicLimit.StrictStageTrace.rankState_positive
#print axioms AFAlgebraicLimit.StrictStageTrace.state_unique_of_quotient
