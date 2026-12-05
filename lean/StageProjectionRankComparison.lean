import StageMVNReflection
import CanonicalRankCharts
import FiniteRankMetric

/-! Faithful comparison of stage projection ranks in the canonical rank quotient. -/
namespace AFPrimeObstruction.StageMVN

open scoped BigOperators ComplexOrder
open FiniteStageExtraction AFBratteli AFFiniteMove AFContinuousGame AFContinuousGame.CanonicalRankGame
open AFPrimeObstruction.FiniteRankLift (CStage cstarStageEquiv)
open AFFiniteConjugacy (trace_projection_eq_rank equal_rank_projection_anchor)
noncomputable section
set_option maxHeartbeats 800000

variable {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
variable {A : Type} [CStarAlgebra A]
variable {R : RankSystem I} {C : TracialStageChain A}
variable {t : RankLimit R →+ ℚ} {τ : A →ₗ[ℂ] ℂ}
variable (L : MatrixChainRealization R C t τ)

def normedStages : DenseStages A (fun n => CStage (R.dim n)) where
  leg i := (L.leg i).comp (cstarStageEquiv (R.dim i)).symm.toStarAlgHom
  injective i := (L.injective i).comp (cstarStageEquiv (R.dim i)).symm.injective
  transition := fun {i j} h =>
    (cstarStageEquiv (R.dim j)).toStarAlgHom.comp
      ((L.transition h).comp (cstarStageEquiv (R.dim i)).symm.toStarAlgHom)
  coherent := by
    intro i j h
    apply StarAlgHom.ext
    intro x
    change L.leg j ((cstarStageEquiv (R.dim j)).symm (cstarStageEquiv (R.dim j)
      (L.transition h ((cstarStageEquiv (R.dim i)).symm x)))) = L.leg i ((cstarStageEquiv (R.dim i)).symm x)
    rw [StarAlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (L.coherent h) _
  dense := by
    apply C.dense.mono
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [← L.onto i] at hi
    obtain ⟨y, rfl⟩ := hi
    exact Set.mem_iUnion.mpr ⟨i, cstarStageEquiv (R.dim i) y, by
      change L.leg i ((cstarStageEquiv (R.dim i)).symm (cstarStageEquiv (R.dim i) y)) = _
      rw [StarAlgEquiv.symm_apply_apply]
      rfl⟩

private def stageEval {K : Type} [DecidableEq K] {d : K → ℕ} (k : K) :
    Stage d →⋆ₐ[ℂ] Matrix (Fin (d k)) (Fin (d k)) ℂ :=
  { Pi.evalAlgHom ℂ (fun a => Matrix (Fin (d a)) (Fin (d a)) ℂ) k with map_star' := fun _ => rfl }

def projectionRanks {i : ℕ} (p : Stage (R.dim i)) : Rank I i :=
  fun a => (p a).rank

omit [∀ n, Fintype (I n)] in
private theorem projectionRanks_trace {i : ℕ} {p : Stage (R.dim i)} (hp : IsStarProjection p) (a : I i) :
    (p a).trace = (projectionRanks p a : ℂ) := by
  have ht := trace_projection_eq_rank (hp.map (stageEval a))
  change (p a).trace = ((p a).rank : ℂ) at ht
  simpa only [projectionRanks, Int.cast_natCast] using ht

/-- The supplied connecting matrix computes the ranks of every projection,
not just the chosen rank-one matrix units. -/
theorem move_projectionRanks {i j : ℕ} (h : i ≤ j) {p : Stage (R.dim i)} (hp : IsStarProjection p) :
    R.move h (projectionRanks p) = projectionRanks (L.transition h p) := by
  funext b
  have he := trace_of_matchesMultiplicity (L.transition h) (L.point i) (actualMult (L.transition h) (L.point i))
    (matches_actualMult (L.transition h) (L.point i)) p b
  simp only [projectionRanks_trace hp, projectionRanks_trace (hp.map (L.transition h))] at he
  apply (Int.cast_injective (α := ℂ))
  rw [L.move_columns h]
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_id,
    castRank, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  simpa only [mul_comm] using he.symm

omit [∀ n, Fintype (I n)] in
private theorem projectionRanks_eq_of_witness {i : ℕ} {p q z : Stage (R.dim i)}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (vp : star z*z = p) (vq : z*star z = q) :
    projectionRanks p = projectionRanks q := by
  funext a
  apply (Int.cast_injective (α := ℂ))
  rw [← projectionRanks_trace hp, ← projectionRanks_trace hq, ← vp, ← vq]
  exact Matrix.trace_mul_comm _ _

omit [∀ n, Fintype (I n)] in
private theorem witness_of_projectionRanks_eq {i : ℕ} {p q : Stage (R.dim i)}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : projectionRanks p = projectionRanks q) :
    ∃ z : Stage (R.dim i), star z*z = p ∧ z*star z = q := by
  have he (k : I i) : ∃ z, star z*z = p k ∧ z*star z = q k := by
    have hr : (p k).rank = (q k).rank := by
      have e := congrFun h k
      change ((p k).rank : ℤ) = ((q k).rank : ℤ) at e
      exact_mod_cast e
    obtain ⟨z, hp', hq', _, _⟩ := equal_rank_projection_anchor
      (hp.map (stageEval k)) (hq.map (stageEval k)) hr
    exact ⟨z, hp', hq'⟩
  choose z hz using he
  exact ⟨z, funext (fun k => (hz k).1), funext (fun k => (hz k).2)⟩

/-- Two projections given in possibly different matrix stages have equal
canonical rank classes precisely when they are ambient Murray–von Neumann
equivalent. The same theorem applies to any specified amplified presentation. -/
theorem rank_class_eq_iff_ambient_mvn {i j : ℕ}
    {p : Stage (R.dim i)} {q : Stage (R.dim j)} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    rankLeg R i (projectionRanks p) = rankLeg R j (projectionRanks q) ↔
      ∃ v : A, star v*v = L.leg i p ∧ v*star v = L.leg j q := by
  constructor
  · intro h
    obtain ⟨n, hi, hj, hn⟩ := (rankLeg_eq_iff_eventual_between R _ _).mp h
    rw [move_projectionRanks L hi hp, move_projectionRanks L hj hq] at hn
    obtain ⟨z, hz₁, hz₂⟩ := witness_of_projectionRanks_eq
      (hp.map (L.transition hi)) (hq.map (L.transition hj)) hn
    refine ⟨L.leg n z, ?_, ?_⟩
    · rw [← map_star, ← map_mul, hz₁]
      exact DFunLike.congr_fun (L.coherent hi) p
    · rw [← map_star, ← map_mul, hz₂]
      exact DFunLike.congr_fun (L.coherent hj) q
  · rintro ⟨v, hv₁, hv₂⟩
    have vp : star v*v = (normedStages L).leg i (cstarStageEquiv _ p) := by
      simpa [normedStages, StarAlgHom.comp_apply] using hv₁
    have vq : v*star v = (normedStages L).leg j (cstarStageEquiv _ q) := by
      simpa [normedStages, StarAlgHom.comp_apply] using hv₂
    obtain ⟨n, _, hi, hj, z, hz₁, hz₂⟩ := (normedStages L).reflect_mvn
      (cstarStageEquiv _ p) (cstarStageEquiv _ q) (hp.map (cstarStageEquiv _))
      (hq.map (cstarStageEquiv _)) v vp vq 0
    let y := (cstarStageEquiv (R.dim n)).symm z
    have yi : star y*y = L.transition hi p := by
      dsimp only [y]
      rw [← map_star, ← map_mul, hz₁]
      change (cstarStageEquiv (R.dim n)).symm (cstarStageEquiv (R.dim n)
        (L.transition hi ((cstarStageEquiv (R.dim i)).symm (cstarStageEquiv (R.dim i) p)))) = _
      rw [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
    have yj : y*star y = L.transition hj q := by
      dsimp only [y]
      rw [← map_star, ← map_mul, hz₂]
      change (cstarStageEquiv (R.dim n)).symm (cstarStageEquiv (R.dim n)
        (L.transition hj ((cstarStageEquiv (R.dim j)).symm (cstarStageEquiv (R.dim j) q)))) = _
      rw [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
    apply (rankLeg_eq_iff_eventual_between R _ _).mpr
    refine ⟨n, hi, hj, ?_⟩
    rw [move_projectionRanks L hi hp, move_projectionRanks L hj hq]
    exact projectionRanks_eq_of_witness (hp.map (L.transition hi)) (hq.map (L.transition hj)) yi yj

end
end AFPrimeObstruction.StageMVN

#print axioms AFPrimeObstruction.StageMVN.move_projectionRanks
#print axioms AFPrimeObstruction.StageMVN.rank_class_eq_iff_ambient_mvn
