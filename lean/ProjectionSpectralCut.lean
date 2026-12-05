import CompletedSequentialUnion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! A quantitative spectral cut and finite-stage approximation of projections. -/

namespace AFAlgebraicLimit.ProjectionApproximation

noncomputable section

def ramp (t : ℝ) : ℝ := min 1 (max 0 (2 * t - 1/2))

theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

lemma ramp_of_left {t : ℝ} (ht : t ≤ 1/4) : ramp t = 0 := by
  rw [ramp, max_eq_left (by linarith), min_eq_right (by norm_num)]

lemma ramp_of_right {t : ℝ} (ht : 3/4 ≤ t) : ramp t = 1 := by
  apply min_eq_left
  exact le_trans (by linarith) (le_max_right _ _)

lemma outside_gap {t : ℝ} (ht : |t*t-t| < 3/16) : t ≤ 1/4 ∨ 3/4 ≤ t := by
  by_contra! h
  have h₁ := (abs_lt.mp ht).1
  nlinarith [mul_nonneg (show 0 ≤ t-1/4 by linarith) (show 0 ≤ 3/4-t by linarith)]

lemma ramp_error {t : ℝ} (ht : t ≤ 1/4 ∨ 3/4 ≤ t) :
    |ramp t - t| ≤ 2*|t*t-t| := by
  rw [show t*t-t = t*(t-1) by ring, abs_mul]
  rcases ht with h | h
  · rw [ramp_of_left h, zero_sub, abs_neg]
    have hh : 1 ≤ 2 * |t - 1| := by
      have := neg_le_abs (t-1)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg t)]
  · rw [ramp_of_right h, show 1-t = -(t-1) by ring, abs_neg]
    have hh : 1 ≤ 2 * |t| := by
      have := le_abs_self t
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hh (abs_nonneg (t-1))]

variable {A : Type*} [CStarAlgebra A]

lemma spectral_defect_le (a : A) (ha : IsSelfAdjoint a)
    {t : ℝ} (ht : t ∈ spectrum ℝ a) : |t*t-t| ≤ ‖a*a-a‖ := by
  have hc : Continuous (fun t : ℝ => t*t-t) := by fun_prop
  have he : cfc (fun t : ℝ => t*t-t) a = a*a-a := by
    change cfc (fun t : ℝ => (id t)*(id t) - id t) a = _
    rw [cfc_sub (fun t : ℝ => (id t)*(id t)) id a, cfc_mul id id a, cfc_id ℝ a]
  simpa only [Real.norm_eq_abs, he] using norm_apply_le_norm_cfc _ a ht hc.continuousOn ha

lemma spectral_cut (a : A) (ha : IsSelfAdjoint a) (hd : ‖a*a-a‖ < 3/16) :
    IsStarProjection (cfc ramp a) ∧ ‖cfc ramp a - a‖ ≤ 2*‖a*a-a‖ := by
  have gap (t : ℝ) (ht : t ∈ spectrum ℝ a) : t ≤ 1/4 ∨ 3/4 ≤ t :=
    outside_gap ((spectral_defect_le a ha ht).trans_lt hd)
  constructor
  · rw [isStarProjection_iff]
    refine ⟨?_, cfc_predicate ramp a⟩
    change cfc ramp a * cfc ramp a = cfc ramp a
    rw [← cfc_mul ramp ramp a continuous_ramp.continuousOn continuous_ramp.continuousOn]
    apply cfc_congr
    intro t ht
    rcases gap t ht with h | h
    · simp [ramp_of_left h]
    · simp [ramp_of_right h]
  · have he := cfc_sub ramp id a continuous_ramp.continuousOn continuous_id.continuousOn
    rw [cfc_id ℝ a ha] at he
    rw [← he]
    apply norm_cfc_le (mul_nonneg (by norm_num) (norm_nonneg (a*a-a)))
    intro t ht
    rw [Real.norm_eq_abs]
    exact (ramp_error (gap t ht)).trans (mul_le_mul_of_nonneg_left (spectral_defect_le a ha ht) (by norm_num))

lemma defect_near_projection {a p : A} (hp : IsStarProjection p) (hd : ‖a-p‖ ≤ 1) :
    ‖a*a-a‖ ≤ 4*‖a-p‖ := by
  have hp₁ : ‖p‖ ≤ 1 := hp.norm_le p
  have ha₂ : ‖a‖ ≤ 2 := by
    have := norm_sub_norm_le a p
    linarith
  rw [show a*a-a = (a*(a-p)+(a-p)*p)-(a-p) by
    calc
      a*a-a = (a*a-p*p)-(a-p) := by rw [hp.isIdempotentElem.eq]; abel
      _ = _ := by noncomm_ring]
  calc
    _ ≤ ‖a*(a-p)+(a-p)*p‖ + ‖a-p‖ := norm_sub_le _ _
    _ ≤ ‖a*(a-p)‖ + ‖(a-p)*p‖ + ‖a-p‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a‖*‖a-p‖ + ‖a-p‖*‖p‖ + ‖a-p‖ := by
      gcongr <;> apply norm_mul_le
    _ ≤ 4*‖a-p‖ := by
      nlinarith [mul_le_mul_of_nonneg_right ha₂ (norm_nonneg (a-p)),
        mul_le_mul_of_nonneg_left hp₁ (norm_nonneg (a-p))]

def symmetrize (x : A) : A := (1/2 : ℂ) • (x + star x)

lemma isSelfAdjoint_symmetrize (x : A) : IsSelfAdjoint (symmetrize x) :=
  IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) (IsSelfAdjoint.add_star_self x)

lemma symmetrize_map {B : Type*} [CStarAlgebra B] (f : B →⋆ₐ[ℂ] A) (x : B) :
    f (symmetrize x) = symmetrize (f x) := by
  simp [symmetrize, map_star f]

lemma symmetrize_dist {x p : A} (hp : IsSelfAdjoint p) :
    ‖symmetrize x - p‖ ≤ ‖x-p‖ := by
  have hp' : (1/2 : ℂ) • (p+p) = p := by
    rw [smul_add, ← add_smul, show (1/2 : ℂ) + 1/2 = 1 by ring, one_smul]
  have he : symmetrize x - p = (1/2 : ℂ) • ((x-p) + star (x-p)) := by
    calc
      symmetrize x - p = symmetrize x - (1/2 : ℂ) • (p+p) :=
        congrArg (fun z => symmetrize x - z) hp'.symm
      _ = _ := by
        rw [symmetrize, ← smul_sub, star_sub, hp.star_eq]
        congr 1
        abel
  rw [he, norm_smul, norm_div, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h := norm_add_le (x-p) (star (x-p))
  rw [norm_star] at h
  linarith

/-- A projection in a completion with dense stage ranges is approximated in norm to
arbitrary precision by the image of an actual projection in a single one of its stages. -/
theorem projection_approx_of_dense_ranges {ι : Type*} {B : ι → Type*}
    [∀ i, CStarAlgebra (B i)] (leg : ∀ i, B i →⋆ₐ[ℂ] A) (iso : ∀ i, Isometry (leg i))
    (dense : Dense (⋃ i, Set.range (leg i))) {p : A} (hp : IsStarProjection p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∃ q : B i, IsStarProjection q ∧ ‖leg i q - p‖ < ε := by
  let δ := min (ε / 10) (1/64)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨x, hxball, hxstage⟩ := Metric.dense_iff.mp dense p δ hδ
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hxstage
  let b := symmetrize y
  let a := leg i b
  have hnear : ‖a-p‖ < δ := by
    change ‖leg i (symmetrize y) - p‖ < δ
    rw [symmetrize_map]
    exact (symmetrize_dist hp.isSelfAdjoint).trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hxball)
  have hdA : ‖a*a-a‖ ≤ 4*‖a-p‖ :=
    defect_near_projection hp (hnear.le.trans ((min_le_right _ _).trans (by norm_num)))
  have hnorm (v : B i) : ‖leg i v‖ = ‖v‖ := (iso i).norm_map_of_map_zero (map_zero _) v
  have he : ‖b*b-b‖ = ‖a*a-a‖ := by
    rw [← hnorm (b*b-b), map_sub, map_mul]
  have hsmall : ‖b*b-b‖ < 3/16 := by
    rw [he]
    have hδ' : δ ≤ 1/64 := min_le_right _ _
    linarith
  obtain ⟨hq, hclose⟩ := spectral_cut b (isSelfAdjoint_symmetrize y) hsmall
  let q := cfc ramp b
  refine ⟨i, q, hq, ?_⟩
  have hclose' : ‖leg i q - a‖ ≤ 2*‖a*a-a‖ := by
    rw [show leg i q - a = leg i (q-b) from (map_sub _ _ _).symm, hnorm, ← he]
    exact hclose
  have htri : ‖leg i q - p‖ ≤ ‖leg i q - a‖ + ‖a - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hδ' : δ ≤ ε / 10 := min_le_left _ _
  linarith

/-- Spectral cuts in a genuine C*-completion of the normed sequential union. -/
theorem completed_projection_approx {S : ℕ → Type*} [∀ i, CStarAlgebra (S i)]
    (D : IsometricSequence S) {p : D.Completed} (hp : IsStarProjection p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∃ q : S i, IsStarProjection q ∧ ‖D.completedLeg i q - p‖ < ε :=
  projection_approx_of_dense_ranges _ D.completedLeg_isometry D.completedLegs_dense hp hε

end
end AFAlgebraicLimit.ProjectionApproximation

#print axioms AFAlgebraicLimit.ProjectionApproximation.spectral_cut

#print axioms AFAlgebraicLimit.ProjectionApproximation.completed_projection_approx
