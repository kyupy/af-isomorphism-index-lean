import AmplifiedStageRanks
import StableRankCone
import ProjectionPerturbation
import ProjectionSpectralCut

/-! Actual fixed-size and stabilized comparison for projections in matrix stages. -/
namespace AFPrimeObstruction.AmplifiedStageRanks
open scoped BigOperators ComplexOrder
open Matrix AFBratteli AFFiniteMove
open AFAlgebraicLimit.Amplification
open AFPrimeObstruction.FiniteRankLift (CStage cstarStageEquiv)
open AFPrimeObstruction.StageMVN
open FiniteStageExtraction AFContinuousGame AFContinuousGame.CanonicalRankGame
open AFFiniteConjugacy (trace_projection_eq_rank equal_rank_projection_anchor)
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

section AmplifiedDensity

variable {A : Type} [CStarAlgebra A] {S : ℕ → Type} [∀ i, CStarAlgebra (S i)]
variable (D : DenseStages A S)
local instance stageOrder (n : ℕ) : PartialOrder (S n) := CStarAlgebra.spectralOrder _
local instance stageOrdered (n : ℕ) : StarOrderedRing (S n) := CStarAlgebra.spectralOrderedRing _
local instance ambientOrder : PartialOrder A := CStarAlgebra.spectralOrder _
local instance ambientOrdered : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _

/-- Norm-dense entrywise amplifications of actual nested C*-algebra charts. -/
def amplifyDense (m : ℕ) : DenseStages (FinMatrix A m) (fun i => FinMatrix (S i) m) where
  leg i := matrixMap (Fin m) (D.leg i)
  injective i := matrixMap_injective (Fin m) (D.injective i)
  transition h := matrixMap (Fin m) (D.transition h)
  coherent := by
    intro i j h
    apply StarAlgHom.ext
    intro x
    ext a b
    exact DFunLike.congr_fun (D.coherent h) (x a b)
  dense := by
    classical
    let U := ⋃ i, Set.range (D.leg i)
    let V : Set (Fin m → Fin m → A) := Set.pi Set.univ (fun _ : Fin m => Set.pi Set.univ (fun _ : Fin m => U))
    have hV : Dense V := dense_pi _ (fun _ _ => dense_pi _ (fun _ _ => D.dense))
    have hVc : Dense (CStarMatrix.ofMatrix '' V : Set (FinMatrix A m)) :=
      (CStarMatrix.ofMatrix (m := Fin m) (n := Fin m) (A := A)).surjective.denseRange.dense_image
        (by rw [CStarMatrix.ofMatrix_eq_ofMatrixL]; exact CStarMatrix.ofMatrixL.continuous) hV
    apply hVc.mono
    rintro _ ⟨x, hx, rfl⟩
    have hx' (a b : Fin m) : ∃ i, ∃ y, D.leg i y = x a b :=
      Set.mem_iUnion.mp (hx a (Set.mem_univ a) b (Set.mem_univ b))
    choose i y hy using hx'
    let j : ℕ := Finset.univ.sup (fun t : Fin m × Fin m => i t.1 t.2)
    have hj (a b : Fin m) : i a b ≤ j := Finset.le_sup (f := fun t : Fin m × Fin m => i t.1 t.2)
      (Finset.mem_univ (a,b))
    let z : FinMatrix (S j) m := CStarMatrix.ofMatrix (fun a b => D.transition (hj a b) (y a b))
    refine Set.mem_iUnion.mpr ⟨j, z, ?_⟩
    ext a b
    exact (DFunLike.congr_fun (D.coherent (hj a b)) (y a b)).trans (hy a b)
end AmplifiedDensity

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {A : Type} [CStarAlgebra A]
variable {R : RankSystem I} {C : TracialStageChain A}
variable {t : RankLimit R →+ ℚ} {τ : A →ₗ[ℂ] ℂ}
variable (L : MatrixChainRealization R C t τ)
local instance ambientOrder2 : PartialOrder A := CStarAlgebra.spectralOrder _
local instance ambientOrdered2 : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _

def fixedTower (m : ℕ) : DenseStages (FinMatrix A m) (fun i => FinMatrix (CStage (R.dim i)) m) :=
  amplifyDense (normedStages L) m

def fixedRanks {m i : ℕ} (p : FinMatrix (CStage (R.dim i)) m) : Rank I i :=
  fun k => (flatten m (R.dim i) p k).rank

private def ev {K : Type} [DecidableEq K] {d : K → ℕ} (k : K) :
    Stage d →⋆ₐ[ℂ] Matrix (Fin (d k)) (Fin (d k)) ℂ :=
  { Pi.evalAlgHom ℂ (fun a => Matrix (Fin (d a)) (Fin (d a)) ℂ) k with map_star' := fun _ => rfl }

omit [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] in
private theorem fixedRanks_trace {m i : ℕ} {p : FinMatrix (CStage (R.dim i)) m}
    (hp : IsStarProjection p) (k : I i) :
    (flatten m (R.dim i) p k).trace = (fixedRanks (R := R) p k : ℂ) := by
  classical
  have he := trace_projection_eq_rank ((hp.map (flatten m (R.dim i))).map (ev k))
  change (flatten m (R.dim i) p k).trace = ((flatten m (R.dim i) p k).rank : ℂ) at he
  simpa only [fixedRanks, Int.cast_natCast] using he

theorem fixedRanks_move {m i j : ℕ} (h : i ≤ j) {p : FinMatrix (CStage (R.dim i)) m}
    (hp : IsStarProjection p) :
    R.move h (fixedRanks (R := R) p) = fixedRanks (R := R) ((fixedTower L m).transition h p) := by
  funext b
  let F := actualMult (L.transition h) (L.point i)
  have he := amplified_trace m (L.transition h) (L.point i) F
    (matches_actualMult (L.transition h) (L.point i)) (flatten m (R.dim i) p) b
  have h₀ : (fixedTower L m).transition h p =
      matrixMap (Fin m) (normedMap (L.transition h)) p := rfl
  change (flatten m (R.dim j)
    (matrixMap (Fin m) (normedMap (L.transition h)) ((flatten m (R.dim i)).symm (flatten m (R.dim i) p))) b).trace =
    ∑ a, (F b a : ℂ) * (flatten m (R.dim i) p a).trace at he
  rw [StarAlgEquiv.symm_apply_apply, ← h₀] at he
  simp only [fixedRanks_trace hp, fixedRanks_trace (hp.map ((fixedTower L m).transition h))] at he
  apply (Int.cast_injective (α := ℂ))
  rw [L.move_columns h]
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_id,
    castRank, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  simpa only [mul_comm, F] using he.symm

omit [∀ n, DecidableEq (I n)] in
theorem fixedRanks_blockAdd {m n i : ℕ} {p : FinMatrix (CStage (R.dim i)) m}
    {q : FinMatrix (CStage (R.dim i)) n} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    fixedRanks (R := R) (blockAdd p q) = fixedRanks (R := R) p + fixedRanks (R := R) q := by
  funext k
  apply (Int.cast_injective (α := ℂ))
  simp only [Pi.add_apply, Int.cast_add, ← fixedRanks_trace hp, ← fixedRanks_trace hq,
    ← fixedRanks_trace (projection_blockAdd hp hq)]
  exact flatten_trace_blockAdd _ _ _ _

omit [∀ n, DecidableEq (I n)] in
theorem fixedRanks_padTo {m n i : ℕ} (h : m ≤ n) {p : FinMatrix (CStage (R.dim i)) m}
    (hp : IsStarProjection p) : fixedRanks (R := R) (padTo h p) = fixedRanks (R := R) p := by
  funext k
  apply (Int.cast_injective (α := ℂ))
  rw [← fixedRanks_trace (projection_padTo h hp), ← fixedRanks_trace hp]
  exact flatten_trace_padTo h _ _ _

omit [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] in
/-- Comparing projections at any fixed size over one finite product of
matrices needs exactly agreement of the individual flattened block ranks. -/
theorem fixedRanks_eq_iff_local_mvn {m i : ℕ} {p q : FinMatrix (CStage (R.dim i)) m}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    fixedRanks (R := R) p = fixedRanks (R := R) q ↔
      ∃ y : FinMatrix (CStage (R.dim i)) m, star y*y = p ∧ y*star y = q := by
  classical
  let F := flatten m (R.dim i)
  constructor
  · intro h
    have he (k : I i) : ∃ y, star y*y = F p k ∧ y*star y = F q k := by
      have hn := congrFun h k
      change ((F p k).rank : ℤ) = ((F q k).rank : ℤ) at hn
      have hr : (F p k).rank = (F q k).rank := by exact_mod_cast hn
      obtain ⟨y, hy₁, hy₂, _, _⟩ := equal_rank_projection_anchor
        ((hp.map F).map (ev k)) ((hq.map F).map (ev k)) hr
      exact ⟨y, hy₁, hy₂⟩
    choose y hy using he
    refine ⟨F.symm y, F.injective ?_, F.injective ?_⟩
    · change F (star (F.symm y) * F.symm y) = F p
      rw [map_mul F, map_star F, StarAlgEquiv.apply_symm_apply]
      exact funext (fun k => (hy k).1)
    · change F (F.symm y * star (F.symm y)) = F q
      rw [map_mul F, map_star F, StarAlgEquiv.apply_symm_apply]
      exact funext (fun k => (hy k).2)
  · rintro ⟨y, hy₁, hy₂⟩
    funext k
    apply (Int.cast_injective (α := ℂ))
    rw [← fixedRanks_trace hp, ← fixedRanks_trace hq, ← hy₁, ← hy₂]
    change (F (star y*y) k).trace = (F (y*star y) k).trace
    simp only [map_mul, map_star, Pi.mul_apply, Pi.star_apply]
    exact Matrix.trace_mul_comm _ _

/-- An actual fixed matrix amplification over a supplied dense matrix tower
retains exactly the original quotient rank classes. This formulation does
not assume a separate amplified rank theory or a K₀ functor. -/
theorem fixed_class_eq_iff_ambient_mvn {m i j : ℕ}
    {p : FinMatrix (CStage (R.dim i)) m} {q : FinMatrix (CStage (R.dim j)) m}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    rankLeg R i (fixedRanks (R := R) p) = rankLeg R j (fixedRanks (R := R) q) ↔
      ∃ y : FinMatrix A m, star y*y = (fixedTower L m).leg i p ∧ y*star y = (fixedTower L m).leg j q := by
  let D := fixedTower L m
  constructor
  · intro h
    obtain ⟨n, hi, hj, hn⟩ := (rankLeg_eq_iff_eventual_between R _ _).mp h
    rw [fixedRanks_move L hi hp, fixedRanks_move L hj hq] at hn
    obtain ⟨y, hy₁, hy₂⟩ := (fixedRanks_eq_iff_local_mvn (R := R)
      (hp.map (D.transition hi)) (hq.map (D.transition hj))).mp hn
    refine ⟨D.leg n y, ?_, ?_⟩
    · rw [← map_star, ← map_mul, hy₁]
      exact DFunLike.congr_fun (D.coherent hi) p
    · rw [← map_star, ← map_mul, hy₂]
      exact DFunLike.congr_fun (D.coherent hj) q
  · rintro ⟨y, hy₁, hy₂⟩
    obtain ⟨n, _, hi, hj, z, hz₁, hz₂⟩ := D.reflect_mvn p q hp hq y hy₁ hy₂ 0
    apply (rankLeg_eq_iff_eventual_between R _ _).mpr
    refine ⟨n, hi, hj, ?_⟩
    rw [fixedRanks_move L hi hp, fixedRanks_move L hj hq]
    exact (fixedRanks_eq_iff_local_mvn (hp.map (D.transition hi)) (hq.map (D.transition hj))).mpr
      ⟨z, hz₁, hz₂⟩

end
end AFPrimeObstruction.AmplifiedStageRanks

#print axioms AFPrimeObstruction.AmplifiedStageRanks.amplifyDense
#print axioms AFPrimeObstruction.AmplifiedStageRanks.fixedRanks_move
#print axioms AFPrimeObstruction.AmplifiedStageRanks.fixedRanks_blockAdd
#print axioms AFPrimeObstruction.AmplifiedStageRanks.fixedRanks_padTo

#print axioms AFPrimeObstruction.AmplifiedStageRanks.fixed_class_eq_iff_ambient_mvn
