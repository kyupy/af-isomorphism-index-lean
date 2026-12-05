import ProjectionSpectralCut
import AmbientSimplicityCriterion
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.RingTheory.SimpleRing.Basic

/-! Nonzero finite spectral corners and algebraic ideal intersection for AF unions. -/
namespace AFAlgebraicLimit.IdealIntersection

open scoped Matrix.Norms.L2Operator
noncomputable section

variable {B : Type*} [CStarAlgebra B]

/-- If a selfadjoint has finite spectrum, an extremal spectral value has a nonzero
spectral projection in that very algebra. -/
theorem exists_extremal_corner (b : B) (hb : IsSelfAdjoint b) (hn : 0 < ‖b‖)
    (hf : (spectrum ℝ b).Finite) :
    ∃ (r : ℝ) (q : B), ‖r‖ = ‖b‖ ∧ IsStarProjection q ∧ q ≠ 0 ∧
      q*b*q = r • q := by
  classical
  let : Nontrivial B := ⟨⟨b, 0, by simpa only [norm_pos_iff] using hn⟩⟩
  let : Finite (spectrum ℝ b) := hf.to_subtype
  obtain ⟨r, hr, hrn⟩ :=
    (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) b hb).1
  let f : C(spectrum ℝ b, ℝ) := ⟨fun x => if x.val = r then 1 else 0, continuous_of_discreteTopology⟩
  let H := cfcHom (R := ℝ) hb
  let q := H f
  have he (x : spectrum ℝ b) : f x = if x.val = r then 1 else 0 := rfl
  refine ⟨r,q,hrn,?_,?_,?_⟩
  · rw [isStarProjection_iff]
    exact ⟨by
      change H f * H f = H f
      rw [← map_mul]
      congr 1
      ext x
      change f x * f x = f x
      rw [he]
      split <;> simp, cfcHom_predicate hb f⟩
  · intro h
    change H f = 0 at h
    have hz : f = 0 := cfcHom_injective hb (h.trans (map_zero H).symm)
    have hv := congrArg (fun z : C(spectrum ℝ b, ℝ) => z ⟨r,hr⟩) hz
    simp [he] at hv
  · let idOn := (ContinuousMap.id ℝ).restrict (spectrum ℝ b)
    have hId : H idOn = b := cfcHom_id hb
    change H f * b * H f = r • H f
    calc
      H f * b * H f = H f * H idOn * H f :=
        congrArg (fun z => H f * z * H f) hId.symm
      _ = r • H f := by
        rw [← map_mul, ← map_mul, ← map_smul]
        congr 1
        ext x
        change f x * x.val * f x = r * f x
        by_cases hx : x.val = r <;> simp [he, hx]

theorem matrixProduct_finite_spectrum {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}
    (b : AFBratteli.Stage d) : (spectrum ℝ b).Finite := by
  rw [Pi.spectrum_eq]
  exact Set.finite_iUnion (fun j => Matrix.finite_real_spectrum (A := b j))

variable {A : Type} [CStarAlgebra A]

/-- Any nonzero algebraic two-sided ideal of a unital C*-algebra with dense isometric
finite-spectrum stages contains an actual nonzero stage projection.
The proof inverts a small corner perturbation and does not require closure of the ideal. -/
theorem exists_projection_in_ideal {S : ℕ → Type} [∀ i, CStarAlgebra (S i)]
    (leg : ∀ i, S i →⋆ₐ[ℂ] A) (iso : ∀ i, Isometry (leg i))
    (dense : Dense (⋃ i, Set.range (leg i))) (finiteSpec : ∀ i b, (spectrum ℝ (b : S i)).Finite)
    (I : TwoSidedIdeal A) {x : A} (hx : x ∈ I) (hn : x ≠ 0) :
    ∃ i, ∃ q : S i, IsStarProjection q ∧ q ≠ 0 ∧ leg i q ∈ I := by
  let a := star x * x
  have haI : a ∈ I := I.mul_mem_left _ _ hx
  have ha : IsSelfAdjoint a := IsSelfAdjoint.star_mul_self x
  have han : 0 < ‖a‖ := by
    change 0 < ‖star x*x‖
    rw [CStarRing.norm_star_mul_self]
    exact mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hn)
  obtain ⟨y, hyball, hystage⟩ := Metric.dense_iff.mp dense a (‖a‖/4) (by linarith)
  obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.mp hystage
  let b := ProjectionApproximation.symmetrize z
  let B₀ := leg i b
  have hd : ‖B₀-a‖ < ‖a‖/4 := by
    change ‖leg i (ProjectionApproximation.symmetrize z) - a‖ < _
    rw [ProjectionApproximation.symmetrize_map]
    exact (ProjectionApproximation.symmetrize_dist ha).trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hyball)
  have hnorm : ‖B₀‖ = ‖b‖ := (iso i).norm_map_of_map_zero (map_zero _) b
  have hbn : ‖a‖/4 < ‖b‖ := by
    have h := norm_le_insert B₀ a
    linarith
  obtain ⟨r,q,hr,hq,hqn,hrq⟩ := exists_extremal_corner b
    (ProjectionApproximation.isSelfAdjoint_symmetrize z) (by linarith) (finiteSpec i b)
  let c : ℂ := r
  have hcn : 0 < ‖c‖ := by
    change 0 < ‖(r : ℂ)‖
    rw [Complex.norm_real, hr]
    linarith
  have hcn' : c ≠ 0 := norm_pos_iff.mp hcn
  let Q := leg i q
  have hQ : IsStarProjection Q := hq.map (leg i)
  have hQB : Q*B₀*Q = c • Q := by
    change leg i q * leg i b * leg i q = c • leg i q
    rw [← map_mul, ← map_mul, hrq]
    exact map_smulₛₗ (φ := RingHom.id ℂ) (leg i).toLinearMap c q
  have hQa : Q*a*Q ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ haI)
  let w := c⁻¹ • (Q*a*Q) + (1-Q)
  have hw : 1-w = c⁻¹ • (Q*(B₀-a)*Q) := by
    rw [mul_sub, sub_mul, smul_sub, hQB, smul_smul, inv_mul_cancel₀ hcn', one_smul]
    dsimp only [w]
    abel
  have hQn : ‖Q‖ ≤ 1 := hQ.norm_le Q
  have hQerr : ‖Q*(B₀-a)*Q‖ ≤ ‖B₀-a‖ := calc
    _ ≤ ‖Q*(B₀-a)‖*‖Q‖ := norm_mul_le _ _
    _ ≤ (‖Q‖*‖B₀-a‖)*‖Q‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1*‖B₀-a‖)*1 := by gcongr
    _ = _ := by simp
  have hwn : ‖1-w‖ < 1 := by
    rw [hw, norm_smul, norm_inv, inv_mul_lt_one₀ hcn]
    apply hQerr.trans_lt
    change ‖B₀-a‖ < ‖(r : ℂ)‖
    rw [Complex.norm_real, hr]
    exact hd.trans hbn
  have hu : IsUnit w := by simpa using isUnit_one_sub_of_norm_lt_one hwn
  have hQ2 : Q*Q = Q := hQ.isIdempotentElem.eq
  have hwQ : w*Q = c⁻¹ • (Q*a*Q) := by
    dsimp only [w]
    rw [add_mul, smul_mul_assoc, mul_assoc (Q*a) Q Q, hQ2, sub_mul, one_mul, hQ2, sub_self, add_zero]
  have hwQI : w*Q ∈ I := by
    rw [hwQ, Algebra.smul_def]
    exact I.mul_mem_left _ _ hQa
  obtain ⟨u, hu⟩ := hu
  have h := I.mul_mem_left (↑u⁻¹) (w*Q) hwQI
  rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h
  exact ⟨i, q, hq, hqn, h⟩

end
end AFAlgebraicLimit.IdealIntersection

#print axioms AFAlgebraicLimit.IdealIntersection.exists_extremal_corner
#print axioms AFAlgebraicLimit.IdealIntersection.exists_projection_in_ideal
