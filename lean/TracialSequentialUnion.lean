import NormedSequentialUnion
import RankTraceTransport
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.Basic

/-! Compatible (possibly weighted) traces descend to the canonical normed
union. Uniform control of their norms gives a continuous linear trace. -/

open scoped BigOperators Matrix.Norms.L2Operator

namespace AFAlgebraicLimit.IsometricSequence

noncomputable section

universe u
variable {S : ℕ → Type u} [∀ n, CStarAlgebra (S n)] (D : IsometricSequence S)

/-- Descend a compatible family of complex linear forms to the union. -/
def linearDescend (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x) : D.Union →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ ℕ S D.arrows τ (fun _ _ h x => agree h x)

@[simp] theorem linearDescend_leg (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x) (i : ℕ) (x : S i) :
    D.linearDescend τ agree (D.leg i x) = τ i x := rfl

/-- The descended form is the only one with the specified restrictions. -/
theorem linearDescend_unique (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x)
    (σ : D.Union →ₗ[ℂ] ℂ) (hσ : ∀ i x, σ (D.leg i x) = τ i x) :
    σ = D.linearDescend τ agree := by
  apply LinearMap.ext
  intro x
  obtain ⟨i, z, rfl⟩ := D.leg_covered x
  rw [hσ, D.linearDescend_leg]

/-- Cyclicity survives descent without needing approximation or
continuity: compare the two elements in a common stage. -/
theorem linearDescend_cyclic (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x)
    (cyclic : ∀ i, AFTracialStage.Cyclic (τ i)) : AFTracialStage.Cyclic (D.linearDescend τ agree) := by
  intro x y
  obtain ⟨i, a, b, rfl, rfl⟩ := D.pair_covered x y
  rw [← map_mul, ← map_mul, D.linearDescend_leg, D.linearDescend_leg]
  exact cyclic i a b

/-- A common operator norm bound passes to the continuous descended form
without an extra compatibility assumption on the stages' topologies. -/
def continuousDescend (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x)
    (M : ℝ) (bound : ∀ i x, ‖τ i x‖ ≤ M * ‖x‖) : D.Union →L[ℂ] ℂ :=
  (D.linearDescend τ agree).mkContinuous M (by
    intro x
    obtain ⟨i, z, rfl⟩ := D.leg_covered x
    rw [D.linearDescend_leg, D.norm_leg]
    exact bound i z)

@[simp] theorem continuousDescend_leg (τ : ∀ i, S i →ₗ[ℂ] ℂ)
    (agree : ∀ {i j} (h : i ≤ j) (x : S i), τ j (D.map h x) = τ i x)
    (M : ℝ) (bound : ∀ i x, ‖τ i x‖ ≤ M * ‖x‖) (i : ℕ) (x : S i) :
    D.continuousDescend τ agree M bound (D.leg i x) = τ i x := rfl

end
end AFAlgebraicLimit.IsometricSequence

namespace AFAlgebraicLimit.WeightedStages

noncomputable section
open AFBratteli AFFiniteMove
open AFFiniteConjugacy (matrixUnit)

variable {I : Type*} [Fintype I] [DecidableEq I] {d : I → ℕ}

/-- The genuine complex linear trace with the stated rank-one weights. -/
def weightedTraceLin (w : I → ℂ) : Stage d →ₗ[ℂ] ℂ :=
  ∑ i, w i • (Matrix.traceLinearMap (Fin (d i)) ℂ ℂ).comp (LinearMap.proj i)

omit [DecidableEq I] in
theorem weightedTraceLin_apply (w : I → ℂ) (x : Stage d) :
    weightedTraceLin w x = ∑ i, w i * (x i).trace := by
  simp [weightedTraceLin, LinearMap.sum_apply]

omit [DecidableEq I] in
theorem weightedTraceLin_cyclic (w : I → ℂ) :
    AFTracialStage.Cyclic (weightedTraceLin (d := d) w) := by
  intro x y
  simp only [weightedTraceLin_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl (fun _ _ => congrArg _ (Matrix.trace_mul_comm _ _))

theorem weightedTraceLin_rankOne (w : I → ℂ) (i : I) (p : Fin (d i)) :
    weightedTraceLin w (matrixUnit (N := fun j => Fin (d j)) i p p) = w i := by
  rw [weightedTraceLin_apply, Finset.sum_eq_single i]
  · simp [matrixUnit, Matrix.trace_single_eq_same]
  · intro j _ hj
    simp [matrixUnit, hj]
  · simp

variable {J : Type*} [Fintype J] [DecidableEq J] {e : J → ℕ}

/-- A rank-weight identity checks compatibility on actual arbitrary
finite-dimensional star maps of the stated multiplicity. -/
theorem weightedTraceLin_coherent
    (f : Stage d →⋆ₐ[ℂ] Stage e) (p : ∀ k, Fin (d k)) (q : ∀ l, Fin (e l))
    (m : Matrix J I ℕ) (hf : MatchesMultiplicity f p m)
    (v : I → ℂ) (w : J → ℂ)
    (weights : ∀ k, v k = ∑ l, (m l k : ℂ) * w l) :
    ∀ x, weightedTraceLin w (f x) = weightedTraceLin v x := by
  intro x
  apply Eq.symm
  apply (preserves_trace_iff_mult_weights f p q m hf
    (weightedTraceLin v) (weightedTraceLin w)
    (weightedTraceLin_cyclic v) (weightedTraceLin_cyclic w)).2 _ x
  intro k
  simp only [weightedTraceLin_rankOne, weights k]

end
end AFAlgebraicLimit.WeightedStages

#print axioms AFAlgebraicLimit.IsometricSequence.linearDescend_cyclic
#print axioms AFAlgebraicLimit.IsometricSequence.continuousDescend_leg
#print axioms AFAlgebraicLimit.WeightedStages.weightedTraceLin_coherent
