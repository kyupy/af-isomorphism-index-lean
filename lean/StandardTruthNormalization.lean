import StandardTracialSyntax
import Mathlib.Order.CompleteLatticeIntervals

/-! Lossless change of truth ranges for real-valued bounded formulas. -/
namespace AFContinuousGame.StandardTracial
noncomputable section

/-- Symmetric truth intervals may always be chosen nondegenerate. -/
def Radius := {R : ℝ // 0 < R}
abbrev Interval (R : Radius) := Set.Icc (-R.val) R.val

instance intervalInhabited (R : Radius) : Fact (-R.val ≤ R.val) :=
  ⟨(neg_nonpos.mpr R.property.le).trans R.property.le⟩

def intervalDecode (R : Radius) (x : Truth) : Interval R :=
  ⟨2*R.val*x.val-R.val, by
    constructor
    · have h := mul_nonneg (show 0 ≤ 2*R.val by linarith [R.property]) x.property.1
      linarith
    · have h := mul_le_mul_of_nonneg_left x.property.2 (show 0 ≤ 2*R.val by linarith [R.property])
      linarith⟩

/-- The affine encoding is an order isomorphism, so both quantifiers are
preserved exactly, including alternations chosen independently at each node. -/
def intervalIso (R : Radius) : Interval R ≃o Truth where
  toFun x := signedNormalize R.val x.val
  invFun := intervalDecode R
  left_inv x := Subtype.ext (signedNormalize_recover R.property x.property)
  right_inv y := by
    have h := signedNormalize_recover R.property (intervalDecode R y).property
    apply Subtype.ext
    change (signedNormalize R.val (intervalDecode R y).val).val = y.val
    change 2*R.val*(signedNormalize R.val (intervalDecode R y).val).val-R.val =
      2*R.val*y.val-R.val at h
    have hR : 0 < 2*R.val := by linarith [R.property]
    nlinarith
  map_rel_iff' := by
    intro x y
    change (signedNormalize R.val x.val).val ≤ (signedNormalize R.val y.val).val ↔ x.val ≤ y.val
    have hx := signedNormalize_recover R.property x.property
    have hy := signedNormalize_recover R.property y.property
    have hR : 0 < 2*R.val := by linarith [R.property]
    constructor
    · intro h
      linarith [mul_le_mul_of_nonneg_left h hR.le]
    · intro h
      exact le_of_mul_le_mul_left (by linarith) hR

theorem continuous_intervalIso (R : Radius) : Continuous (intervalIso R) :=
  (uniformContinuous_signedNormalize R.val).continuous.comp continuous_subtype_val

theorem continuous_intervalIso_symm (R : Radius) : Continuous (intervalIso R).symm := by
  change Continuous (intervalDecode R)
  unfold intervalDecode
  fun_prop

/-- A real formula's nonempty bounded infimum agrees with its interval-valued
infimum after forgetting the bound. -/
theorem normalize_iInf {ι : Type*} [Nonempty ι] (R : Radius) (f : ι → Interval R) :
    signedNormalize R.val (⨅ i, (f i).val) = ⨅ i, signedNormalize R.val (f i).val := by
  rw [← Set.Icc.coe_iInf (S := f) (Fact.out (p := -R.val ≤ R.val))]
  exact (intervalIso R).map_iInf f

theorem normalize_iSup {ι : Type*} [Nonempty ι] (R : Radius) (f : ι → Interval R) :
    signedNormalize R.val (⨆ i, (f i).val) = ⨆ i, signedNormalize R.val (f i).val := by
  rw [← Set.Icc.coe_iSup (S := f) (Fact.out (p := -R.val ≤ R.val))]
  exact (intervalIso R).map_iSup f

/-- Conjugate a standard continuous real connective restricted to declared
compact input ranges and a common compact output range. -/
def encodeConnective {m : ℕ} (R : Fin m → Radius) (S : Radius)
    (f : (∀ i, Interval (R i)) → Interval S) (x : Fin m → Truth) : Truth :=
  intervalIso S (f fun i => (intervalIso (R i)).symm (x i))

theorem continuous_encodeConnective {m : ℕ} (R : Fin m → Radius) (S : Radius)
    (f : (∀ i, Interval (R i)) → Interval S) (hf : Continuous f) :
    Continuous (encodeConnective R S f) :=
  (continuous_intervalIso S).comp (hf.comp <| continuous_pi fun i =>
    (continuous_intervalIso_symm (R i)).comp (continuous_apply i))

theorem encodeConnective_eval {m : ℕ} (R : Fin m → Radius) (S : Radius)
    (f : (∀ i, Interval (R i)) → Interval S) (x : ∀ i, Interval (R i)) :
    encodeConnective R S f (fun i => intervalIso (R i) (x i)) = intervalIso S (f x) := by
  simp [encodeConnective]

end
end AFContinuousGame.StandardTracial

#print axioms AFContinuousGame.StandardTracial.normalize_iInf
#print axioms AFContinuousGame.StandardTracial.normalize_iSup
#print axioms AFContinuousGame.StandardTracial.continuous_encodeConnective
