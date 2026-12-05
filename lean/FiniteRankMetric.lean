import FiniteRankLift
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Operator-norm and faithful-trace consequences of the finite rank lift.
The C*-norm is the standard operator norm on each block and supremum norm
on its finite product, not a norm defined from the chosen trace. -/
namespace AFPrimeObstruction
namespace FiniteRankLift

open scoped BigOperators Matrix ComplexOrder
open AFTraceKernel

abbrev CStage {ι : Type*} (d : ι → ℕ) := (i : ι) → CStarMatrix (Fin (d i)) (Fin (d i)) ℂ

/-- Put the finite matrix product in the type carrying its operator norm. -/
def cstarStageEquiv {ι : Type*} (d : ι → ℕ) : Stage d ≃⋆ₐ[ℂ] CStage d where
  toFun x i := CStarMatrix.ofMatrixStarAlgEquiv (x i)
  invFun x i := CStarMatrix.ofMatrixStarAlgEquiv.symm (x i)
  left_inv x := funext (fun i => CStarMatrix.ofMatrixStarAlgEquiv.symm_apply_apply (x i))
  right_inv x := funext (fun i => CStarMatrix.ofMatrixStarAlgEquiv.apply_symm_apply (x i))
  map_mul' x y := funext (fun i => map_mul CStarMatrix.ofMatrixStarAlgEquiv (x i) (y i))
  map_add' x y := funext (fun i => map_add CStarMatrix.ofMatrixStarAlgEquiv (x i) (y i))
  map_smul' r x := funext (fun i => map_smul CStarMatrix.ofMatrixStarAlgEquiv r (x i))
  map_star' x := funext (fun i => map_star CStarMatrix.ofMatrixStarAlgEquiv (x i))

def cstarWeightedTrace {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : ι → ℚ) (x : CStage d) : ℂ :=
  weightedTrace w ((cstarStageEquiv d).symm x)

theorem weightedTrace_one {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : ι → ℚ) :
    weightedTrace w (1 : Stage d) = ((∑ i, w i * (d i : ℚ) : ℚ) : ℂ) := by
  simp only [weightedTrace, Pi.one_apply, Matrix.trace_one, Fintype.card_fin]
  exact_mod_cast (show (∑ i, w i * (d i : ℚ)) = _ from rfl)

theorem cstarWeightedTrace_one {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : ι → ℚ) :
    cstarWeightedTrace w (1 : CStage d) = ((∑ i, w i * (d i : ℚ) : ℚ) : ℂ) := by
  rw [cstarWeightedTrace, map_one, weightedTrace_one]

private theorem blockStarSquare_real {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (star x * x).trace.re ∧ (star x * x).trace.im = 0 := by
  exact (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self x).trace_nonneg)

theorem weightedTrace_sq_re {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : ι → ℚ) (x : Stage d) :
    (weightedTrace w (star x * x)).re =
      ∑ i, (w i : ℝ) * (star (x i) * x i).trace.re := by
  change Complex.reAddGroupHom (∑ i, (w i : ℂ) * (star (x i) * x i).trace) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re]

theorem weightedTrace_sq_im {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : ι → ℚ) (x : Stage d) :
    (weightedTrace w (star x * x)).im = 0 := by
  change Complex.imAddGroupHom (∑ i, (w i : ℂ) * (star (x i) * x i).trace) = _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [Complex.mul_im, (blockStarSquare_real (x i)).2]

theorem weightedTrace_sq_nonneg {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : ι → ℚ)
    (hw : ∀ i, 0 ≤ w i) (x : Stage d) :
    0 ≤ weightedTrace w (star x * x) := by
  rw [Complex.nonneg_iff, weightedTrace_sq_re, weightedTrace_sq_im]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg ?_ (blockStarSquare_real (x i)).1), rfl⟩
  exact_mod_cast hw i

theorem weightedTrace_sq_zero_iff {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : ι → ℚ)
    (hw : ∀ i, 0 < w i) (x : Stage d) :
    weightedTrace w (star x * x) = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have he := congrArg Complex.re hx
    rw [weightedTrace_sq_re, Complex.zero_re] at he
    have hpos (i : ι) : (0 : ℝ) < w i := by exact_mod_cast hw i
    have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hpos i).le (blockStarSquare_real (x i)).1)).mp he
    funext i
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    apply Complex.ext
    · exact (mul_eq_zero.mp (hn i (Finset.mem_univ i))).resolve_left (hpos i).ne'
    · exact (blockStarSquare_real (x i)).2
  · rintro rfl
    simp [weightedTrace]

/-- The tracial distance is the square root of the trace of (x-y)*(x-y),
with the first factor involuted. This is separate from the operator metric. -/
noncomputable def tracialDistance {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (w : ι → ℚ) (x y : CStage d) : ℝ :=
  Real.sqrt ((cstarWeightedTrace w (star (x-y) * (x-y))).re)

variable {I J H : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [AddCommGroup H]
variable (d : I → ℕ) (e : J → ℕ)

omit [Fintype I] [DecidableEq I] in
theorem targetTrace_normalized {a : I → AFTraceKernel.Group H} {u : AFTraceKernel.Group H}
    (S : SimultaneousRanks a u e) (hu : traceQ u = 1) :
    cstarWeightedTrace (rankWeights S.rank) (1 : CStage e) = 1 := by
  have h := rank_trace_formula S.rank (fun j => (e j : ℤ))
  rw [S.scale, hu] at h
  simp only [Int.cast_natCast] at h
  rw [cstarWeightedTrace_one, ← h]
  norm_num

/-- The simultaneous rank lift is a C*-norm isometry on finite matrix
products, while also preserving the exact complex trace and the tracial
distance. The operator metric is the underlying product C*-algebra metric. -/
theorem lift_profile_cstar {a : I → AFTraceKernel.Group H} {u : AFTraceKernel.Group H}
    (S : SimultaneousRanks a u e) (r : I → ℚ)
    (ha : ∀ i, Pos (a i) ∧ a i ≠ 0 ∧ traceQ (a i) = r i) (hs : (∑ i, d i • a i) = u) :
    ∃ F : CStage d →⋆ₐ[ℂ] CStage e, Isometry F ∧
      (∀ x, cstarWeightedTrace (rankWeights S.rank) (F x) = cstarWeightedTrace r x) ∧
      ∀ x y, tracialDistance (rankWeights S.rank) (F x) (F y) = tracialDistance r x y := by
  obtain ⟨f, hf, ht⟩ := lift_profile d e S r ha hs
  let F := (cstarStageEquiv e).toStarAlgHom.comp
    (f.comp (cstarStageEquiv d).symm.toStarAlgHom)
  have hF : Function.Injective F :=
    (cstarStageEquiv e).injective.comp (hf.comp (cstarStageEquiv d).symm.injective)
  have htr (x : CStage d) : cstarWeightedTrace (rankWeights S.rank) (F x) = cstarWeightedTrace r x := by
    change weightedTrace _ ((cstarStageEquiv e).symm ((cstarStageEquiv e)
      (f ((cstarStageEquiv d).symm x)))) = _
    rw [StarAlgEquiv.symm_apply_apply]
    exact ht _
  refine ⟨F, NonUnitalStarAlgHom.isometry F hF, htr, fun x y => ?_⟩
  unfold tracialDistance
  rw [← map_sub, ← map_star, ← map_mul, htr]

end FiniteRankLift
end AFPrimeObstruction

#print axioms AFPrimeObstruction.FiniteRankLift.weightedTrace_sq_re
#print axioms AFPrimeObstruction.FiniteRankLift.weightedTrace_sq_im
#print axioms AFPrimeObstruction.FiniteRankLift.weightedTrace_sq_nonneg
#print axioms AFPrimeObstruction.FiniteRankLift.weightedTrace_sq_zero_iff
#print axioms AFPrimeObstruction.FiniteRankLift.lift_profile_cstar
#print axioms AFPrimeObstruction.FiniteRankLift.targetTrace_normalized
