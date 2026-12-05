import TracialSequentialUnion
import Mathlib.Analysis.Normed.Module.Completion

/-! Complete the canonical normed union as an actual unital C*-algebra.
This constructs an ambient algebra from a supplied isometric sequence. -/

namespace AFAlgebraicLimit.IsometricSequence

open UniformSpace

noncomputable section
universe u
variable {S : ℕ → Type u} [∀ n, CStarAlgebra (S n)] (D : IsometricSequence S)

/-- The completion for the quotient norm metric. -/
abbrev Completed := Completion D.Union

instance : Star D.Completed := ⟨Completion.map (star : D.Union → D.Union)⟩

@[simp] theorem completion_star_coe (x : D.Union) :
    star (x : D.Completed) = ((star x : D.Union) : D.Completed) :=
  Completion.map_coe (star_isometry : Isometry (star : D.Union → D.Union)).uniformContinuous x

instance : ContinuousStar D.Completed where
  continuous_star := Completion.continuous_map

instance : StarRing D.Completed where
  star_involutive x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_star.comp continuous_star) continuous_id
    | ih x => simp
  star_mul x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y => simp only [← Completion.coe_mul, completion_star_coe, star_mul]
  star_add x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y => simp only [← Completion.coe_add, completion_star_coe, star_add]

instance : StarModule ℂ D.Completed where
  star_smul c x := by
    induction x using Completion.induction_on with
    | hp =>
      have hc : Continuous (fun y : D.Completed => c • y) := continuous_const_smul c
      have hs : Continuous (fun y : D.Completed => star c • y) := continuous_const_smul (star c)
      exact isClosed_eq (continuous_star.comp hc) (hs.comp continuous_star)
    | ih x => simp only [← Completion.coe_smul, completion_star_coe, star_smul]

instance : NormedAlgebra ℂ D.Completed where
  toAlgebra := inferInstanceAs (Algebra ℂ (Completion D.Union))
  norm_smul_le c x := norm_smul_le c x

instance : CStarRing D.Completed where
  norm_mul_self_le x := by
    induction x using Completion.induction_on with
    | hp => apply isClosed_le <;> fun_prop
    | ih x =>
      simp only [completion_star_coe, ← Completion.coe_mul, Completion.norm_coe]
      exact CStarRing.norm_mul_self_le x

/-- The actual complete unital complex C*-algebra of the sequence. -/
instance instCompletedCStarAlgebra : CStarAlgebra D.Completed where
/-- The normed union embeds as a dense unital star subalgebra of its
canonical norm completion. -/
def intoCompletion : D.Union →⋆ₐ[ℂ] D.Completed where
  __ := Completion.coeRingHom
  commutes' _ := rfl
  map_star' x := (D.completion_star_coe x).symm

theorem intoCompletion_isometry : Isometry D.intoCompletion := Completion.coe_isometry

theorem intoCompletion_dense : DenseRange D.intoCompletion := Completion.denseRange_coe

/-- The genuine ambient stage leg after completion. -/
def completedLeg (i : ℕ) : S i →⋆ₐ[ℂ] D.Completed :=
  D.intoCompletion.comp (D.leg i)

theorem completedLeg_isometry (i : ℕ) : Isometry (D.completedLeg i) :=
  D.intoCompletion_isometry.comp (D.leg_isometry i)

@[simp] theorem completedLeg_coherent {i j : ℕ} (h : i ≤ j) (x : S i) :
    D.completedLeg j (D.map h x) = D.completedLeg i x := by
  change D.intoCompletion (D.leg j (D.map h x)) = D.intoCompletion (D.leg i x)
  rw [D.leg_coherent]

/-- The union of the finite stage images is norm dense in the ambient completion. -/
theorem completedLegs_dense : Dense (⋃ i, Set.range (D.completedLeg i)) := by
  have h : (⋃ i, Set.range (D.completedLeg i)) = Set.range D.intoCompletion := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, x, h⟩ := Set.mem_iUnion.mp hz
      exact ⟨D.leg i x, h⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨i, y, rfl⟩ := D.leg_covered x
      exact Set.mem_iUnion.mpr ⟨i, y, rfl⟩
  rw [h]
  exact D.intoCompletion_dense

/-- The compatible bounded trace on stages extends to the actual ambient
completion and has the required value on every stage element. -/
def completedTrace (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x)
    (M : ℝ) (bound : ∀ i x, ‖τ i x‖ ≤ M * ‖x‖) : D.Completed →L[ℂ] ℂ :=
  (D.continuousDescend τ agree M bound).fromCompletion

@[simp] theorem completedTrace_leg (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x)
    (M : ℝ) (bound : ∀ i x, ‖τ i x‖ ≤ M * ‖x‖) (i : ℕ) (x : S i) :
    D.completedTrace τ agree M bound (D.completedLeg i x) = τ i x := by
  change (D.continuousDescend τ agree M bound).fromCompletion (D.leg i x : D.Completed) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe, D.continuousDescend_leg]

theorem completedTrace_cyclic (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x)
    (M : ℝ) (bound : ∀ i x, ‖τ i x‖ ≤ M * ‖x‖)
    (cyclic : ∀ i, AFTracialStage.Cyclic (τ i)) :
    AFTracialStage.Cyclic (D.completedTrace τ agree M bound).toLinearMap := by
  intro x y
  let T := D.continuousDescend τ agree M bound
  change T.fromCompletion (x*y) = T.fromCompletion (y*x)
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    simp only [← Completion.coe_mul, ContinuousLinearMap.fromCompletion_apply_coe]
    exact D.linearDescend_cyclic τ agree cyclic x y

end
end AFAlgebraicLimit.IsometricSequence

#print axioms AFAlgebraicLimit.IsometricSequence.instCompletedCStarAlgebra
#print axioms AFAlgebraicLimit.IsometricSequence.intoCompletion_isometry
#print axioms AFAlgebraicLimit.IsometricSequence.completedLeg_isometry
#print axioms AFAlgebraicLimit.IsometricSequence.completedLegs_dense
#print axioms AFAlgebraicLimit.IsometricSequence.completedTrace_leg
#print axioms AFAlgebraicLimit.IsometricSequence.completedTrace_cyclic
