import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic.NoncommRing

/-! Nearby projections are unitarily conjugate by normalizing the canonical
overlap element. This is a local analytic tool for AF rank-continuity. -/
namespace AFPrimeObstruction.ProjectionPerturbation
open scoped NNReal CStarAlgebra
noncomputable section

variable {A : Type*} [CStarAlgebra A]

private def overlap (p q : A) : A := q * p + (1 - q) * (1 - p)

private theorem overlap_star {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star (overlap p q) = overlap q p := by
  simp only [overlap, star_add, star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq]

private theorem overlap_intertwines {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    overlap p q * p = q * overlap p q := by
  have h₁ : overlap p q * p = q * p := by
    rw [overlap, add_mul, mul_assoc q p p, hp.isIdempotentElem.eq,
      mul_assoc (1-q), hp.one_sub_mul_self, mul_zero, add_zero]
  have h₂ : q * overlap p q = q * p := by
    rw [overlap, mul_add, ← mul_assoc q q, hq.isIdempotentElem.eq,
      ← mul_assoc q (1-q), hq.mul_one_sub_self, zero_mul, add_zero]
  exact h₁.trans h₂.symm

private theorem overlap_norm_square {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star (overlap p q) * overlap p q = 1 - (p - q) * (p - q) := by
  rw [overlap_star hp hq]
  have h₁ : p * q * (q * p) = p * q * p := by
    rw [mul_assoc p q, ← mul_assoc q q, hq.isIdempotentElem.eq, ← mul_assoc]
  have h₂ : p * q * ((1-q) * (1-p)) = 0 := by
    rw [mul_assoc p q, ← mul_assoc q (1-q), hq.mul_one_sub_self, zero_mul, mul_zero]
  have h₃ : (1-p) * (1-q) * (q * p) = 0 := by
    rw [mul_assoc (1-p) (1-q), ← mul_assoc (1-q) q, hq.one_sub_mul_self, zero_mul, mul_zero]
  have h₄ : (1-p) * (1-q) * ((1-q) * (1-p)) = (1-p) * (1-q) * (1-p) := by
    rw [mul_assoc (1-p) (1-q), ← mul_assoc (1-q) (1-q), hq.one_sub.isIdempotentElem.eq,
      ← mul_assoc]
  simp only [overlap, add_mul, mul_add, h₁, h₂, h₃, h₄, add_zero, zero_add]
  rw [show (1-p) * (1-q) * (1-p) = (1-p) * (1-p) - (1-p) * q * (1-p) by noncomm_ring,
    hp.one_sub.isIdempotentElem.eq]
  rw [show (p-q)*(p-q) = p*p - p*q - q*p + q*q by noncomm_ring,
    hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  noncomm_ring

private theorem unitary_intertwines_ordered [PartialOrder A] [StarOrderedRing A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p-q‖ < 1) :
    ∃ u : unitary A, (u : A) * p = q * (u : A) := by
  let w := overlap p q
  let c := 1 - (p-q)*(p-q)
  have cw : star w * w = c := overlap_norm_square hp hq
  have wc : w * star w = c := by
    change overlap p q * star (overlap p q) = _
    rw [overlap_star hp hq, ← overlap_star hq hp, overlap_norm_square hq hp]
    dsimp only [c]
    noncomm_ring
  have wi : w * p = q * w := overlap_intertwines hp hq
  have wi' : p * star w = star w * q := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star wi
  have cp : Commute c p := by
    rw [commute_iff_eq, ← cw, mul_assoc, wi, ← mul_assoc, ← wi', mul_assoc]
  have cc : Commute c w := by
    rw [commute_iff_eq]
    calc
      c * w = (w * star w) * w := by rw [wc]
      _ = w * (star w * w) := mul_assoc _ _ _
      _ = w * c := by rw [cw]
  have cn : 0 ≤ c := cw ▸ star_mul_self_nonneg w
  have cunit : IsUnit c :=
    isUnit_one_sub_of_norm_lt_one ((norm_mul_le _ _).trans_lt (by
      have hh := norm_nonneg (p-q)
      nlinarith [sq_nonneg (1-‖p-q‖), mul_pos (sub_pos.mpr h) (by linarith : 0 < 1+‖p-q‖)]))
  let b : A := c ^ (-1/2 : ℝ)
  have bstar : star b = b := (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg).star_eq
  have bp : Commute b p := by
    dsimp only [b]
    rw [CFC.rpow_def]
    exact cp.cfc_nnreal _
  have bw : Commute b w := by
    dsimp only [b]
    rw [CFC.rpow_def]
    exact cc.cfc_nnreal _
  have bcomm : Commute b c := by
    dsimp only [b]
    rw [CFC.rpow_def]
    exact (Commute.refl c).cfc_nnreal _
  have bb : b*b*c = 1 := by
    change (c ^ (-1/2 : ℝ) * c ^ (-1/2 : ℝ)) * c = _
    calc
      (c ^ (-1/2 : ℝ) * c ^ (-1/2 : ℝ)) * c =
          (c ^ (-1/2 : ℝ) * c ^ (-1/2 : ℝ)) * c ^ (1 : ℝ) := by rw [CFC.rpow_one c cn]
      _ = c ^ ((-1/2 : ℝ) + (-1/2) + 1) := by rw [CFC.rpow_add cunit, CFC.rpow_add cunit]
      _ = 1 := by rw [show (-1/2 : ℝ) + (-1/2) + 1 = 0 by norm_num, CFC.rpow_zero c cn]
  let u := w*b
  have u₁ : star u * u = 1 := by
    dsimp only [u]
    rw [star_mul, bstar, ← mul_assoc, mul_assoc b (star w), cw,
      mul_assoc b c b, ← bcomm.eq, ← mul_assoc, bb]
  have u₂ : u * star u = 1 := by
    dsimp only [u]
    rw [star_mul, bstar, ← bw.eq, mul_assoc b w, ← mul_assoc w b, ← bw.eq]
    calc
      b * (b * w * star w) = (b*b)*(w*star w) := by noncomm_ring
      _ = 1 := by rw [wc, bb]
  refine ⟨⟨u, Unitary.mem_iff.mpr ⟨u₁,u₂⟩⟩, ?_⟩
  change (w*b)*p = q*(w*b)
  rw [mul_assoc, bp.eq, ← mul_assoc, wi, mul_assoc]

/-- If the norm distance is less than one, the same unitary intertwines
the two projections exactly. No order structure is required of the caller. -/
theorem unitary_intertwines_of_norm_sub_lt_one {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p-q‖ < 1) :
    ∃ u : unitary A, (u : A) * p = q * (u : A) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact unitary_intertwines_ordered hp hq h

/-- The corresponding Murray–von Neumann witness is the restriction of
the unitary to the first projection. -/
theorem murray_von_neumann_of_norm_sub_lt_one {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ‖p-q‖ < 1) :
    ∃ v : A, star v * v = p ∧ v * star v = q := by
  obtain ⟨u, hu⟩ := unitary_intertwines_of_norm_sub_lt_one hp hq h
  let v := (u : A) * p
  refine ⟨v, ?_, ?_⟩
  · dsimp only [v]
    rw [star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc p _ (u : A),
      Unitary.coe_star_mul_self, mul_one, hp.isIdempotentElem.eq]
  · dsimp only [v]
    rw [star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (u : A) p p,
      hp.isIdempotentElem.eq, hu, mul_assoc]
    change q * ((u : A) * ((star u : unitary A) : A)) = q
    rw [Unitary.coe_mul_star_self, mul_one]

end
end AFPrimeObstruction.ProjectionPerturbation
#print axioms AFPrimeObstruction.ProjectionPerturbation.unitary_intertwines_of_norm_sub_lt_one
#print axioms AFPrimeObstruction.ProjectionPerturbation.murray_von_neumann_of_norm_sub_lt_one
