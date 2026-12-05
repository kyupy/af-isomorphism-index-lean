import StandardTruthNormalization
import Mathlib.Analysis.Normed.Operator.Basic

/-! Translation of real-valued finite continuous first-order formulas. Bounds
are chosen from syntax, ball radii and the common trace bound, independently
of the individual model. -/
namespace AFContinuousGame.StandardTracial
noncomputable section
open scoped NNReal

/-- Any continuous finite real connective is bounded on a product of the
already chosen subformula ranges, including the case of zero inputs. -/
theorem exists_connective_range {m : ℕ} (R : Fin m → Radius)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) :
    ∃ S : Radius, ∀ a : ∀ i, Interval (R i), f (fun i => (a i).val) ∈ Interval S := by
  have hc (i : Fin m) : CompactSpace (Interval (R i)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let (i : Fin m) : CompactSpace (Interval (R i)) := hc i
  have hcont : Continuous (fun a : ∀ i, Interval (R i) => f (fun i => (a i).val)) :=
    hf.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  obtain ⟨b, hb⟩ := (isCompact_univ.image hcont.abs).bddAbove
  refine ⟨⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩, fun a => ?_⟩
  exact abs_le.mp ((hb ⟨a, Set.mem_univ _, rfl⟩).trans (le_max_left _ _))

/-- A model-independent absolute value bound, for traces of uniformly bounded norm. -/
def Atom.radius {n : ℕ} {ctx : Fin n → ℝ≥0} (T : ℝ≥0) (x : Atom ctx) : Radius :=
  match x with
  | .norm (r := r) _ => ⟨r+1, by positivity⟩
  | .metric (r := r) (s := s) _ _ => ⟨r+s+1, by positivity⟩
  | .traceReal (r := r) _ => ⟨(T : ℝ)*r+1, by positivity⟩
  | .traceImag (r := r) _ => ⟨(T : ℝ)*r+1, by positivity⟩

variable {A : Type} [CStarAlgebra A] [Nontrivial A]

theorem Atom.value_mem_interval {T : ℝ≥0} (τ : A →L[ℂ] ℂ) (hτ : ‖τ‖ ≤ (T : ℝ))
    {n : ℕ} {ctx : Fin n → ℝ≥0} (x : Atom ctx) (a : BallEnv A ctx) :
    x.value τ.toLinearMap a ∈ Interval (x.radius T) := by
  have hτ' {r : ℝ≥0} (z : Term ctx r) : ‖τ (z.value a)‖ ≤ (T : ℝ)*r :=
    (τ.le_opNorm (z.value a)).trans
      (mul_le_mul hτ (z.value_mem a) (norm_nonneg _) (NNReal.coe_nonneg _))
  apply abs_le.mp
  cases x with
  | norm x =>
    simp only [Atom.value, Atom.radius, abs_norm]
    linarith [x.value_mem a]
  | metric x y =>
    rw [Atom.value, abs_of_nonneg dist_nonneg, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      simp only [Atom.radius]
      linarith [x.value_mem a, y.value_mem a])
  | traceReal x =>
    exact (Complex.abs_re_le_norm _).trans ((hτ' x).trans (by simp [Atom.radius]))
  | traceImag x =>
    exact (Complex.abs_im_le_norm _).trans ((hτ' x).trans (by simp [Atom.radius]))

/-- Real-valued, finite continuous first-order syntax in the norm-ball
language. The connective is arbitrary continuous and need not be globally
bounded or globally uniformly continuous. -/
inductive RealExpression : {n : ℕ} → (Fin n → ℝ≥0) → Type where
  | atom {n ctx} (x : Atom (n := n) ctx) : RealExpression ctx
  | connect {n} {ctx : Fin n → ℝ≥0} (m : ℕ) (c : (Fin m → ℝ) → ℝ)
      (hc : Continuous c) (args : Fin m → RealExpression ctx) : RealExpression ctx
  | inf {n} {ctx : Fin n → ℝ≥0} (r : ℝ≥0) (x : RealExpression (Fin.cons r ctx)) : RealExpression ctx
  | sup {n} {ctx : Fin n → ℝ≥0} (r : ℝ≥0) (x : RealExpression (Fin.cons r ctx)) : RealExpression ctx

omit [Nontrivial A] in
def RealExpression.value {n : ℕ} {ctx : Fin n → ℝ≥0} (x : RealExpression ctx)
    (τ : A →ₗ[ℂ] ℂ) (a : BallEnv A ctx) : ℝ :=
  match x with
  | .atom z => z.value τ a
  | .connect _ c _ args => c (fun i => (args i).value τ a)
  | .inf r body => ⨅ z : {b : A // ‖b‖ ≤ (r : ℝ)}, body.value τ (Fin.cons z a)
  | .sup r body => ⨆ z : {b : A // ‖b‖ ≤ (r : ℝ)}, body.value τ (Fin.cons z a)

/-- Every real formula has one common compact range and a single normalized
translation valid in all nonzero C*-algebras with the given trace-norm bound. -/
theorem RealExpression.exists_normalized {n : ℕ} {ctx : Fin n → ℝ≥0}
    (x : RealExpression ctx) (T : ℝ≥0) :
    ∃ (R : Radius) (e : Expression ctx),
      ∀ (A : Type) [CStarAlgebra A] [Nontrivial A] (τ : A →L[ℂ] ℂ),
        ‖τ‖ ≤ (T : ℝ) → ∀ a : BallEnv A ctx,
        x.value τ.toLinearMap a ∈ Interval R ∧
          e.value τ.toLinearMap a = signedNormalize R.val (x.value τ.toLinearMap a) := by
  classical
  induction x with
  | atom z =>
    exact ⟨z.radius T, .atom z (signedNormalize (z.radius T).val) (uniformContinuous_signedNormalize _),
      fun A _ _ τ hτ a => ⟨z.value_mem_interval τ hτ a, rfl⟩⟩
  | connect m c hc args ih =>
    choose R e he using ih
    obtain ⟨S, hS⟩ := exists_connective_range R c hc
    let f : (∀ i, Interval (R i)) → Interval S :=
      fun u => ⟨c (fun i => (u i).val), hS u⟩
    have hf : Continuous f := by
      unfold f
      exact (hc.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
    refine ⟨S, .connect m (encodeConnective R S f) (continuous_encodeConnective R S f hf) e,
      fun A _ _ τ hτ a => ?_⟩
    let u : ∀ i, Interval (R i) := fun i => ⟨(args i).value τ.toLinearMap a, (he i A τ hτ a).1⟩
    refine ⟨hS u, ?_⟩
    change encodeConnective R S f (fun i => (e i).value τ.toLinearMap a) = _
    have hu : (fun i => (e i).value τ.toLinearMap a) = fun i => intervalIso (R i) (u i) :=
      funext fun i => (he i A τ hτ a).2
    rw [hu, encodeConnective_eval]
    rfl
  | inf r body ih =>
    obtain ⟨R, e, he⟩ := ih
    refine ⟨R, .inf r e, fun A _ _ τ hτ a => ?_⟩
    let D := {b : A // ‖b‖ ≤ (r : ℝ)}
    let : Nonempty D := ⟨⟨0, by simp⟩⟩
    let f : D → Interval R := fun z =>
      ⟨body.value τ.toLinearMap (Fin.cons z a), (he A τ hτ (Fin.cons z a)).1⟩
    have hh := (⨅ z, f z).property
    rw [Set.Icc.coe_iInf (S := f) (Fact.out (p := -R.val ≤ R.val))] at hh
    refine ⟨hh, ?_⟩
    change (⨅ z : D, e.value τ.toLinearMap (Fin.cons z a)) = signedNormalize R.val (⨅ z : D, (f z).val)
    simp_rw [(he A τ hτ _).2]
    exact (normalize_iInf R f).symm
  | sup r body ih =>
    obtain ⟨R, e, he⟩ := ih
    refine ⟨R, .sup r e, fun A _ _ τ hτ a => ?_⟩
    let D := {b : A // ‖b‖ ≤ (r : ℝ)}
    let : Nonempty D := ⟨⟨0, by simp⟩⟩
    let f : D → Interval R := fun z =>
      ⟨body.value τ.toLinearMap (Fin.cons z a), (he A τ hτ (Fin.cons z a)).1⟩
    have hh := (⨆ z, f z).property
    rw [Set.Icc.coe_iSup (S := f) (Fact.out (p := -R.val ≤ R.val))] at hh
    refine ⟨hh, ?_⟩
    change (⨆ z : D, e.value τ.toLinearMap (Fin.cons z a)) = signedNormalize R.val (⨆ z : D, (f z).val)
    simp_rw [(he A τ hτ _).2]
    exact (normalize_iSup R f).symm

end
end AFContinuousGame.StandardTracial

#print axioms AFContinuousGame.StandardTracial.RealExpression.exists_normalized
