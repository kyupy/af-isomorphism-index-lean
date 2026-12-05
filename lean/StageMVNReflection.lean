import ProjectionPerturbation
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Exact recovery of Murray–von Neumann witnesses in a later stage. -/
namespace AFPrimeObstruction.StageMVN
open scoped NNReal CStarAlgebra
noncomputable section

variable {A : Type*} [CStarAlgebra A]

private theorem normalize_ordered [PartialOrder A] [StarOrderedRing A]
    {p q x : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (xp : x * p = x) (qx : q * x = x)
    (h₁ : ‖p - star x * x‖ < 1) (h₂ : ‖q - x * star x‖ < 1) :
    ∃ y : A, star y * y = p ∧ y * star y = q := by
  let c := star x * x + (1-p)
  let d := x * star x + (1-q)
  have cn : 0 ≤ c := add_nonneg (star_mul_self_nonneg _) hp.one_sub.nonneg
  have cu : IsUnit c := by
    convert isUnit_one_sub_of_norm_lt_one h₁ using 1
    dsimp only [c]
    noncomm_ring
  have du : IsUnit d := by
    convert isUnit_one_sub_of_norm_lt_one h₂ using 1
    dsimp only [d]
    noncomm_ring
  have px : p * star x = star x := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star xp
  have xq : star x * q = star x := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star qx
  have cp : c * p = star x * x := by
    dsimp only [c]
    rw [add_mul, mul_assoc, xp, hp.one_sub_mul_self, add_zero]
  have pc : p * c = star x * x := by
    dsimp only [c]
    rw [mul_add, ← mul_assoc, px, hp.mul_one_sub_self, add_zero]
  let b := c ^ (-1/2 : ℝ)
  have bs : star b = b := (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg).star_eq
  have bc : Commute b c := by
    dsimp only [b]
    rw [CFC.rpow_def]
    exact (Commute.refl c).cfc_nnreal _
  have bp : Commute b p := by
    dsimp only [b]
    rw [CFC.rpow_def]
    exact (show Commute c p from cp.trans pc.symm).cfc_nnreal _
  have bb : (b*b)*c = 1 := by
    change (c ^ (-1/2 : ℝ) * c ^ (-1/2 : ℝ))*c = _
    calc
      (c ^ (-1/2 : ℝ) * c ^ (-1/2 : ℝ))*c =
          (c ^ (-1/2 : ℝ) * c ^ (-1/2 : ℝ)) * c ^ (1 : ℝ) := by rw [CFC.rpow_one c cn]
      _ = c ^ ((-1/2 : ℝ) + (-1/2) + 1) := by rw [CFC.rpow_add cu, CFC.rpow_add cu]
      _ = 1 := by rw [show (-1/2 : ℝ) + (-1/2) + 1 = 0 by norm_num, CFC.rpow_zero c cn]
  let y := x*b
  have sy : star y * y = p := by
    change star (x*b) * (x*b) = p
    rw [star_mul, bs, ← mul_assoc, mul_assoc b (star x), ← pc]
    calc
      (b * (p*c))*b = (p*b)*(c*b) := by
        rw [← mul_assoc b p c, bp.eq, mul_assoc]
      _ = (p*b)*(b*c) := by rw [← bc.eq]
      _ = p*((b*b)*c) := by noncomm_ring
      _ = p := by rw [bb, mul_one]
  have yx : y*star y*x = x := by
    change (x*b)*star (x*b)*x = x
    rw [star_mul, bs]
    calc
      (x*b)*(b*star x)*x = (x*(b*b))*(star x*x) := by noncomm_ring
      _ = (x*(b*b))*(c*p) := by rw [cp]
      _ = x*((b*b)*c)*p := by noncomm_ring
      _ = x := by rw [bb, mul_one, xp]
  have yq : star y * q = star y := by rw [show star y = b * star x by simp [y, star_mul, bs], mul_assoc, xq]
  have yyq : (y*star y) * q = y*star y := by rw [mul_assoc, yq]
  have yd : (y*star y) * d = x*star x := by
    dsimp only [d]
    rw [mul_add, ← mul_assoc (y*star y) x, yx, mul_sub, mul_one, yyq, sub_self, add_zero]
  have qd : q * d = x*star x := by
    dsimp only [d]
    rw [mul_add, ← mul_assoc q x, qx, hq.mul_one_sub_self, add_zero]
  exact ⟨y, sy, du.mul_right_cancel (yd.trans qd.symm)⟩

/-- A compressed approximate partial isometry with both norm defects below
one can be replaced by an exact one in the very same unital C*-algebra. -/
theorem normalize_compressed {p q x : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (xp : x * p = x) (qx : q * x = x)
    (h₁ : ‖p - star x * x‖ < 1) (h₂ : ‖q - x * star x‖ < 1) :
    ∃ y : A, star y * y = p ∧ y * star y = q := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact normalize_ordered hp hq xp qx h₁ h₂

private theorem witness_supports {p q v : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (vp : star v * v = p) (vq : v * star v = q) : v*p = v ∧ q*v = v := by
  have h₁ : v*(1-p) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq]
    calc
      ((1-p)*star v)*(v*(1-p)) = ((1-p)*(star v*v))*(1-p) := by noncomm_ring
      _ = 0 := by rw [vp, hp.one_sub_mul_self, zero_mul]
  have h₂ : (1-q)*v = 0 := by
    apply mul_star_self_eq_zero.mp
    rw [star_mul, hq.one_sub.isSelfAdjoint.star_eq]
    calc
      ((1-q)*v)*(star v*(1-q)) = ((1-q)*(v*star v))*(1-q) := by noncomm_ring
      _ = 0 := by rw [vq, hq.one_sub_mul_self, zero_mul]
  rw [mul_sub, mul_one, sub_eq_zero] at h₁
  rw [sub_mul, one_mul, sub_eq_zero] at h₂
  exact ⟨h₁.symm, h₂.symm⟩

private theorem norm_difference_of_star_squares (x v : A) :
    ‖star x*x - star v*v‖ ≤ (‖x‖ + ‖v‖)*‖x-v‖ := by
  rw [show star x*x - star v*v = star x*(x-v) + (star x-star v)*v by noncomm_ring]
  calc
    ‖star x*(x-v) + (star x-star v)*v‖ ≤ ‖star x*(x-v)‖ + ‖(star x-star v)*v‖ := norm_add_le _ _
    _ ≤ ‖star x‖ * ‖x-v‖ + ‖star x-star v‖ * ‖v‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by rw [← star_sub, norm_star, norm_star]; ring

private theorem norm_defect_lt_one {x v : A} (hv : ‖v‖ ≤ 1) (h : ‖x-v‖ < 1/4) :
    ‖star v*v - star x*x‖ < 1 := by
  have hx : ‖x‖ ≤ ‖x-v‖ + ‖v‖ := by simpa only [add_comm] using norm_le_insert' x v
  have hn : ‖x‖ + ‖v‖ ≤ 9/4 := by linarith
  rw [norm_sub_rev]
  apply (norm_difference_of_star_squares x v).trans_lt
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_lt (by nlinarith)

theorem compressed_defects_of_near_witness {p q v w : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (vp : star v * v = p) (vq : v * star v = q) (h : ‖w-v‖ < 1/4) :
    ‖p - star (q*w*p) * (q*w*p)‖ < 1 ∧ ‖q - (q*w*p) * star (q*w*p)‖ < 1 := by
  obtain ⟨hv₁, hv₂⟩ := witness_supports hp hq vp vq
  have hv : ‖v‖ ≤ 1 := by
    have he : ‖v‖ * ‖v‖ = ‖p‖ := by rw [← CStarRing.norm_star_mul_self, vp]
    nlinarith [hp.norm_le, norm_nonneg v]
  have hd : ‖q*w*p-v‖ < 1/4 := by
    rw [show q*w*p-v = (q*(w-v))*p by
      rw [mul_sub, sub_mul, hv₂, hv₁]]
    calc
      ‖(q*(w-v))*p‖ ≤ ‖q*(w-v)‖*‖p‖ := norm_mul_le _ _
      _ ≤ ‖q*(w-v)‖ := mul_le_of_le_one_right (norm_nonneg _) hp.norm_le
      _ ≤ ‖q‖*‖w-v‖ := norm_mul_le _ _
      _ ≤ ‖w-v‖ := mul_le_of_le_one_left (norm_nonneg _) hq.norm_le
      _ < 1/4 := h
  refine ⟨by simpa only [vp] using norm_defect_lt_one hv hd, ?_⟩
  have hvs : ‖star v‖ ≤ 1 := by rwa [norm_star]
  have hds : ‖star (q*w*p)-star v‖ < 1/4 := by rwa [← star_sub, norm_star]
  simpa only [star_star, vq] using norm_defect_lt_one hvs hds

/-- Actual dense nested charts by unital C*-algebras. We need no finite
dimensionality to reflect a Murray–von Neumann witness; take matrix stages
as a special case. -/
structure DenseStages (A : Type*) [CStarAlgebra A] (S : ℕ → Type*) [∀ n, CStarAlgebra (S n)] where
  leg : ∀ n, S n →⋆ₐ[ℂ] A
  injective : ∀ n, Function.Injective (leg n)
  transition : ∀ {i j}, i ≤ j → S i →⋆ₐ[ℂ] S j
  coherent : ∀ {i j} (h : i ≤ j), (leg j).comp (transition h) = leg i
  dense : Dense (⋃ n, Set.range (leg n))

/-- The equivalence of two actual stage projections can already be
witnessed in one common finite stage beyond any prescribed floor.
Importantly, the witness itself is only required in the ambient algebra
as input; the conclusion contains exact equalities in the later stage. -/
theorem DenseStages.reflect_mvn {S : ℕ → Type*} [∀ n, CStarAlgebra (S n)]
    (D : DenseStages A S) {i j : ℕ} (p : S i) (q : S j)
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (v : A) (vp : star v*v = D.leg i p) (vq : v*star v = D.leg j q) (floor : ℕ) :
    ∃ n, floor ≤ n ∧ ∃ hi : i ≤ n, ∃ hj : j ≤ n, ∃ z : S n,
      star z*z = D.transition hi p ∧ z*star z = D.transition hj q := by
  obtain ⟨w, hw, hv⟩ := Metric.mem_closure_iff.mp (D.dense v) (1/4) (by norm_num)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
  obtain ⟨y, rfl⟩ := hk
  let n := max (max i j) (max floor k)
  have hi : i ≤ n := (le_max_left i j).trans (le_max_left _ _)
  have hj : j ≤ n := (le_max_right i j).trans (le_max_left _ _)
  have hk : k ≤ n := (le_max_right floor k).trans (le_max_right _ _)
  have hf : floor ≤ n := (le_max_left floor k).trans (le_max_right _ _)
  let pn := D.transition hi p
  let qn := D.transition hj q
  let yn := D.transition hk y
  let x := qn * yn * pn
  have hpn : IsStarProjection pn := hp.map (D.transition hi)
  have hqn : IsStarProjection qn := hq.map (D.transition hj)
  have P : D.leg n pn = D.leg i p := DFunLike.congr_fun (D.coherent hi) p
  have Q : D.leg n qn = D.leg j q := DFunLike.congr_fun (D.coherent hj) q
  have Y : D.leg n yn = D.leg k y := DFunLike.congr_fun (D.coherent hk) y
  have hv' : ‖D.leg n yn-v‖ < 1/4 := by
    rw [Y]
    simpa only [dist_eq_norm, norm_sub_rev] using hv
  obtain ⟨h₁, h₂⟩ := compressed_defects_of_near_witness (hpn.map (D.leg n))
    (hqn.map (D.leg n)) (vp.trans P.symm) (vq.trans Q.symm) hv'
  have iso : Isometry (D.leg n) := NonUnitalStarAlgHom.isometry _ (D.injective n)
  have norm_leg (a : S n) : ‖D.leg n a‖ = ‖a‖ := by
    simpa only [map_zero, dist_zero_right] using iso.dist_eq a 0
  have h₁' : ‖pn-star x*x‖ < 1 := by
    rw [← norm_leg]
    simpa only [x, map_sub, map_mul, map_star] using h₁
  have h₂' : ‖qn-x*star x‖ < 1 := by
    rw [← norm_leg]
    simpa only [x, map_sub, map_mul, map_star] using h₂
  have xp : x*pn = x := by
    dsimp only [x]
    rw [mul_assoc (qn*yn), hpn.isIdempotentElem.eq]
  have qx : qn*x = x := by
    dsimp only [x]
    rw [← mul_assoc qn, ← mul_assoc qn, hqn.isIdempotentElem.eq]
  obtain ⟨z, z₁, z₂⟩ := normalize_compressed hpn hqn xp qx h₁' h₂'
  exact ⟨n, hf, hi, hj, z, z₁, z₂⟩

end
end AFPrimeObstruction.StageMVN

#print axioms AFPrimeObstruction.StageMVN.normalize_compressed

#print axioms AFPrimeObstruction.StageMVN.compressed_defects_of_near_witness

#print axioms AFPrimeObstruction.StageMVN.DenseStages.reflect_mvn
