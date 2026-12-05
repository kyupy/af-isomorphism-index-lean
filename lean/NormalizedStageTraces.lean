import CompletedMatrixStages

/-! Positive normalized rank weights give contractive finite-stage traces
for the true operator norm, hence canonical completed chart data. -/

open scoped BigOperators Matrix.Norms.L2Operator

namespace AFAlgebraicLimit.WeightedStages

open Matrix

/-- Matrix coefficients are bounded by the operator norm. -/
theorem matrix_entry_norm_le {K : Type*} [Fintype K] [DecidableEq K]
    (a : Matrix K K ℂ) (i j : K) : ‖a i j‖ ≤ ‖a‖ := by
  let e : EuclideanSpace ℂ K := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  let T := Matrix.toEuclideanCLM (n := K) (𝕜 := ℂ) a
  have he : ‖e‖ = 1 := by
    change ‖PiLp.single (β := fun _ : K => ℂ) 2 j (1 : ℂ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  calc
    ‖a i j‖ = ‖(T e) i‖ := by
      change ‖a i j‖ = ‖WithLp.ofLp (Matrix.toEuclideanCLM (n := K) (𝕜 := ℂ) a e) i‖
      rw [Matrix.ofLp_toEuclideanCLM]
      change ‖a i j‖ = ‖(a *ᵥ Pi.single j (1 : ℂ)) i‖
      rw [Matrix.mulVec_single_one]
      rfl
    _ ≤ ‖T e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm _
    _ = ‖a‖ := by rw [he, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

/-- The unnormalized block trace is bounded by dimension times operator
norm. The case of a zero-dimensional block is included. -/
theorem matrix_trace_norm_le {K : Type*} [Fintype K] [DecidableEq K]
    (a : Matrix K K ℂ) : ‖a.trace‖ ≤ (Fintype.card K : ℝ) * ‖a‖ := by
  classical
  calc
    ‖a.trace‖ ≤ ∑ i, ‖a i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : K, ‖a‖ := Finset.sum_le_sum fun i _ => matrix_entry_norm_le a i i
    _ = (Fintype.card K : ℝ) * ‖a‖ := by simp

/-- Nonnegative rank-one weights with dimension-weighted sum one yield a
contractive finite-stage trace in the product C*-norm. -/
theorem weightedTraceLin_norm_le_one {I : Type*} [Fintype I] {d : I → ℕ}
    (w : I → ℚ) (hpos : ∀ i, 0 ≤ w i) (hunit : (∑ i, w i * (d i : ℚ)) = 1)
    (x : AFBratteli.Stage d) :
    ‖weightedTraceLin (fun i => (w i : ℂ)) x‖ ≤ ‖x‖ := by
  classical
  have hunit' : (∑ i, (w i : ℝ) * (d i : ℝ)) = 1 := by exact_mod_cast hunit
  rw [weightedTraceLin_apply]
  calc
    ‖∑ i, (w i : ℂ) * (x i).trace‖ ≤ ∑ i, ‖(w i : ℂ) * (x i).trace‖ := norm_sum_le _ _
    _ ≤ ∑ i, ((w i : ℝ) * (d i : ℝ)) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hp : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hpos i
      rw [norm_mul, Complex.norm_ratCast, abs_of_nonneg hp, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      calc
        ‖(x i).trace‖ ≤ (Fintype.card (Fin (d i)) : ℝ) * ‖x i‖ := matrix_trace_norm_le _
        _ ≤ (d i : ℝ) * ‖x‖ := by
          rw [Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (Nat.cast_nonneg _)
    _ = ‖x‖ := by rw [← Finset.sum_mul, hunit', one_mul]

end AFAlgebraicLimit.WeightedStages

namespace AFAlgebraicLimit.IsometricSequence

noncomputable section
open AFPrimeObstruction.FiniteStageExtraction AFContinuousGame
open AFContinuousGame.CanonicalRankGame AFAlgebraicLimit.WeightedStages
open AFBratteli

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {R : RankSystem I} (t : RankLimit R →+ ℚ)

omit [∀ i, Fintype (I i)] in
/-- A positive canonical group trace has nonnegative stage weights. -/
theorem quotientWeights_nonneg (positive : ∀ x, LimitCone R x → 0 ≤ t x)
    (n : ℕ) (j : I n) : 0 ≤ quotientWeights R t n j := by
  apply positive
  refine ⟨n, (Pi.single j 1 : Dim I n), ?_⟩
  change rankLeg R n (castRank (Pi.single j 1 : Dim I n)) = rankLeg R n (Pi.single j 1)
  apply congrArg (rankLeg R n)
  funext k
  by_cases hk : k = j <;> simp [castRank, hk]

/-- Unit preservation is exactly the dimension-weighted normalization
at every stage. -/
theorem quotientWeights_scaled (unit : t (rankUnit R) = 1) (n : ℕ) :
    (∑ j, quotientWeights R t n j * (R.dim n j : ℚ)) = 1 := by
  have h := quotient_weight_formula R t n (castRank (R.dim n))
  rw [rankLeg_dim, unit] at h
  simpa only [castRank, Int.cast_natCast] using h.symm

/-- The canonical positive unital group trace supplies the uniform
operator-norm bound automatically. -/
theorem matrixTraceFamily_contractive (positive : ∀ x, LimitCone R x → 0 ≤ t x)
    (unit : t (rankUnit R) = 1) (n : ℕ) (x : Stage (R.dim n)) :
    ‖matrixTraceFamily t n x‖ ≤ ‖x‖ :=
  weightedTraceLin_norm_le_one _ (quotientWeights_nonneg t positive n)
    (quotientWeights_scaled t unit n) x

variable (D : IsometricSequence (fun n => Stage (R.dim n)))
  (p : ∀ n j, Fin (R.dim n j))
  (rankLaw : ∀ {i j} (h : i ≤ j) k,
    R.move h (Pi.single k 1) =
      castRank (fun l => actualMult (D.map h) (p i) l k))

/-- Canonical completed complex trace with no independent bound input. -/
def normalizedCompletedTrace (positive : ∀ x, LimitCone R x → 0 ≤ t x)
    (unit : t (rankUnit R) = 1) : D.Completed →L[ℂ] ℂ :=
  D.completedMatrixTrace t p rankLaw 1
    (fun n x => by rw [one_mul]; exact matrixTraceFamily_contractive t positive unit n x)

/-- Build the actual completed matrix chart from a concrete coherent
matrix sequence, its canonical rank law, and a positive unital group
trace. No independently supplied trace-norm bound or ambient algebra. -/
def normalizedMatrixPresentation (positive : ∀ x, LimitCone R x → 0 ≤ t x)
    (unit : t (rankUnit R) = 1) :
    MatrixChainRealization R D.completedStageChain t
      (D.normalizedCompletedTrace t p rankLaw positive unit).toLinearMap :=
  D.completedMatrixPresentation t p rankLaw 1
    (fun n x => by rw [one_mul]; exact matrixTraceFamily_contractive t positive unit n x)

end
end AFAlgebraicLimit.IsometricSequence

#print axioms AFAlgebraicLimit.WeightedStages.matrix_entry_norm_le
#print axioms AFAlgebraicLimit.WeightedStages.weightedTraceLin_norm_le_one
#print axioms AFAlgebraicLimit.IsometricSequence.matrixTraceFamily_contractive
#print axioms AFAlgebraicLimit.IsometricSequence.normalizedMatrixPresentation
