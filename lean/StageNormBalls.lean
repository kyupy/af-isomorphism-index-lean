import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Approximation inside closed norm-ball sorts

A dense family closed under real scaling approximates a point in a named
closed norm ball with a point of the family in the same ball.
-/

namespace AFContinuousGame

universe u v

/-- Radial rescaling keeps a dense approximation in the named norm ball. -/
theorem exists_normBall_approx_of_dense_smul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hD : Dense S) (hsmul : ∀ (c : ℝ) (z : E), z ∈ S → c • z ∈ S)
    {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : ‖x‖ ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ S, ‖z‖ ≤ r ∧ dist z x < ε := by
  obtain ⟨d, hd, hdS⟩ := Metric.dense_iff.mp hD x (ε / 2) (half_pos hε)
  have hdx : dist d x < ε / 2 := hd
  by_cases hball : ‖d‖ ≤ r
  · exact ⟨d, hdS, hball, hdx.trans (half_lt_self hε)⟩
  · have hn : r < ‖d‖ := lt_of_not_ge hball
    have hpos : 0 < ‖d‖ := hr.trans_lt hn
    let z : E := (r / ‖d‖) • d
    have hzS : z ∈ S := hsmul _ _ hdS
    have hcancel : r / ‖d‖ * ‖d‖ = r := div_mul_cancel₀ _ hpos.ne'
    have hnorm : ‖z‖ = r := by
      rw [show z = (r / ‖d‖) • d from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr hpos.le), hcancel]
    have hscale : r / ‖d‖ ≤ 1 := (div_le_one hpos).2 hn.le
    have hdiff : z - d = (r / ‖d‖ - 1) • d := by
      simp [z, sub_smul]
    have hzd : dist z d = ‖d‖ - r := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hscale)]
      calc
        -(r / ‖d‖ - 1) * ‖d‖ = ‖d‖ - (r / ‖d‖) * ‖d‖ := by ring
        _ = ‖d‖ - r := by rw [hcancel]
    have hbound : ‖d‖ - r ≤ dist d x := by
      calc
        ‖d‖ - r ≤ ‖d‖ - ‖x‖ := sub_le_sub_left hx _
        _ ≤ dist d x := by rw [dist_eq_norm]; exact norm_sub_norm_le d x
    refine ⟨z, hzS, hnorm.le, ?_⟩
    calc
      dist z x ≤ dist z d + dist d x := dist_triangle _ _ _
      _ ≤ dist d x + dist d x := add_le_add (hzd.symm ▸ hbound) le_rfl
      _ < ε := by linarith

/-- Norm-ball approximations can be chosen inside a particular member of a
dense union of linear stages. No completeness or unitality is needed here. -/
theorem exists_stage_normBall_approx {E : Type u} {ι : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Set E) (hD : Dense (⋃ i, S i))
    (hsmul : ∀ (i : ι) (c : ℝ) (z : E), z ∈ S i → c • z ∈ S i)
    {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : ‖x‖ ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∃ z ∈ S i, ‖z‖ ≤ r ∧ dist z x < ε := by
  have hm (c : ℝ) (z : E) (h : z ∈ ⋃ i, S i) : c • z ∈ ⋃ i, S i := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i, hsmul i c z hi⟩
  obtain ⟨z, hz, hn, ha⟩ := exists_normBall_approx_of_dense_smul _ hD hm hr hx hε
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  exact ⟨i, z, hi, hn, ha⟩

end AFContinuousGame

#print axioms AFContinuousGame.exists_normBall_approx_of_dense_smul
#print axioms AFContinuousGame.exists_stage_normBall_approx
