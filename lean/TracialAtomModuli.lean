import TracialStageAdapter
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Moduli for concrete tracial C*-algebra predicates

Uniform continuity of multiplication is needed only on bounded input
tuples. The proof tracks a norm bound together with uniform continuity
for each term.
-/

namespace AFContinuousGame

section BoundedMultiplication

variable {X A : Type} [PseudoMetricSpace X] [NormedRing A]

/-- The product of two uniformly continuous bounded functions is uniformly continuous. -/
theorem uniform_mul_of_bounded (f g : X → A) (uf : UniformContinuous f)
    (ug : UniformContinuous g) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (bF : ∀ x, ‖f x‖ ≤ R) (bG : ∀ x, ‖g x‖ ≤ S) :
    UniformContinuous (fun x => f x * g x) := by
  apply Metric.uniformContinuous_iff.2
  intro ε hε
  have hRp : 0 < R + 1 := by linarith
  have hSp : 0 < S + 1 := by linarith
  have hFR : 0 < ε / (2 * (S + 1)) := div_pos hε (mul_pos two_pos hSp)
  have hGR : 0 < ε / (2 * (R + 1)) := div_pos hε (mul_pos two_pos hRp)
  obtain ⟨δF, δFp, hF⟩ := Metric.uniformContinuous_iff.1 uf _ hFR
  obtain ⟨δG, δGp, hG⟩ := Metric.uniformContinuous_iff.1 ug _ hGR
  refine ⟨min δF δG, lt_min δFp δGp, fun x y hxy => ?_⟩
  have hf : ‖f x - f y‖ < ε / (2 * (S + 1)) :=
    by simpa only [dist_eq_norm] using hF (hxy.trans_le (min_le_left δF δG))
  have hg : ‖g x - g y‖ < ε / (2 * (R + 1)) :=
    by simpa only [dist_eq_norm] using hG (hxy.trans_le (min_le_right δF δG))
  have ka : ‖f x‖ * ‖g x - g y‖ < ε / 2 := by
    calc
      _ ≤ (R + 1) * ‖g x - g y‖ :=
        mul_le_mul_of_nonneg_right ((bF x).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
      _ < (R + 1) * (ε / (2 * (R + 1))) := mul_lt_mul_of_pos_left hg hRp
      _ = ε / 2 := by field_simp
  have kb : ‖f x - f y‖ * ‖g y‖ < ε / 2 := by
    calc
      _ ≤ ‖f x - f y‖ * (S + 1) :=
        mul_le_mul_of_nonneg_left ((bG y).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
      _ < (ε / (2 * (S + 1))) * (S + 1) := mul_lt_mul_of_pos_right hf hSp
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm]
  have hsplit : f x * g x - f y * g y =
      f x * (g x - g y) + (f x - f y) * g y := by noncomm_ring
  rw [hsplit]
  have hsum := add_lt_add ka kb
  rw [add_halves] at hsum
  exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_lt hsum

end BoundedMultiplication

section AtomModuli

variable {A : Type} [NormedRing A] [StarRing A] [NormedStarGroup A] [NormedAlgebra ℂ A]

omit [NormedAlgebra ℂ A] in
private theorem uc_star : UniformContinuous (fun x : A => star x) := by
  apply Metric.uniformContinuous_iff.2
  intro ε hε
  refine ⟨ε, hε, fun x y hxy => ?_⟩
  simpa only [dist_eq_norm, ← star_sub, norm_star] using hxy

/-- A star term has a uniform norm bound and is uniformly continuous on its typed environment. -/
theorem CTerm.bound_uniform {n : ℕ} (ctx : Fin n → NNReal) (t : CTerm n) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ a : BallEnv A ctx, ‖t.eval (fun i => (a i).val)‖ ≤ R) ∧
      UniformContinuous (fun a : BallEnv A ctx => t.eval (fun i => (a i).val)) := by
  induction t with
  | var i =>
    refine ⟨(ctx i : ℝ), (ctx i).property, fun a => (a i).property, ?_⟩
    apply Metric.uniformContinuous_iff.2
    intro ε hε
    exact ⟨ε, hε, fun a b hab => (dist_le_pi_dist a b i).trans_lt hab⟩
  | zero => exact ⟨‖(0 : A)‖, norm_nonneg _, fun _ => le_rfl, uniformContinuous_const⟩
  | one => exact ⟨‖(1 : A)‖, norm_nonneg _, fun _ => le_rfl, uniformContinuous_const⟩
  | neg x ih =>
    obtain ⟨R, hR, hb, hu⟩ := ih
    exact ⟨R, hR, fun a => by simpa only [CTerm.eval, norm_neg] using hb a, hu.neg⟩
  | add x y ihx ihy =>
    obtain ⟨R, hR, hx, ux⟩ := ihx
    obtain ⟨S, hS, hy, uy⟩ := ihy
    exact ⟨R + S, add_nonneg hR hS, fun a => (norm_add_le _ _).trans (add_le_add (hx a) (hy a)),
      ux.add uy⟩
  | mul x y ihx ihy =>
    obtain ⟨R, hR, hx, ux⟩ := ihx
    obtain ⟨S, hS, hy, uy⟩ := ihy
    refine ⟨R * S, mul_nonneg hR hS, ?_, uniform_mul_of_bounded _ _ ux uy hR hS hx hy⟩
    intro a
    exact (norm_mul_le _ _).trans (mul_le_mul (hx a) (hy a) (norm_nonneg _) hR)
  | scalar c x ih =>
    obtain ⟨R, hR, hb, hu⟩ := ih
    refine ⟨‖c‖ * R, mul_nonneg (norm_nonneg _) hR, ?_, hu.const_smul c⟩
    intro a
    change ‖c • x.eval (fun i => (a i).val)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb a) (norm_nonneg _)
  | adj x ih =>
    obtain ⟨R, hR, hb, hu⟩ := ih
    exact ⟨R, hR, fun a => by simpa only [CTerm.eval, norm_star] using hb a, uc_star.comp hu⟩

/-- Continuous linear traces and the norm supply all the atom moduli for
the concrete bounded tracial language. Every normalization is common and
uniformly continuous by the atom signature. -/
theorem concrete_atom_moduli (τ : A →L[ℂ] ℂ) : AtomModuli A τ.toLinearMap := by
  intro n ctx f
  apply f.uniformNormalize.comp
  cases f.raw with
  | norm x =>
    obtain ⟨_, _, _, hu⟩ := CTerm.bound_uniform (A := A) ctx x
    exact uniformContinuous_norm.comp hu
  | distance x y =>
    obtain ⟨_, _, _, hx⟩ := CTerm.bound_uniform (A := A) ctx x
    obtain ⟨_, _, _, hy⟩ := CTerm.bound_uniform (A := A) ctx y
    exact uniformContinuous_norm.comp (hx.sub hy)
  | traceReal x =>
    obtain ⟨_, _, _, hu⟩ := CTerm.bound_uniform (A := A) ctx x
    exact Complex.uniformContinuous_re.comp (τ.uniformContinuous.comp hu)
  | traceImag x =>
    obtain ⟨_, _, _, hu⟩ := CTerm.bound_uniform (A := A) ctx x
    exact Complex.uniformContinuous_im.comp (τ.uniformContinuous.comp hu)

end AtomModuli

/-- Every continuous finite connective on the truth cube fits the grammar. -/
noncomputable def Formula.connectContinuous {L : Signature} {n k m : ℕ} {ctx : Fin n → L.Sorts}
    (c : (Fin m → Truth) → Truth) (hc : Continuous c)
    (children : Fin m → Formula L n ctx k) : Formula L n ctx k := by
  letI : CompactSpace Truth := isCompact_iff_compactSpace.mp isCompact_Icc
  exact .connect m c (CompactSpace.uniformContinuous_of_continuous hc) children

/-- The entirely concrete tracial-language conclusion. The only remaining
hypothesis concerns the availability of the actual stage moves. -/
theorem TracialStageResponses.concrete_sentence_values_eq
    {A B : Type} [NormedRing A] [NormedRing B] [StarRing A] [StarRing B]
    [NormedStarGroup A] [NormedStarGroup B] [NormedAlgebra ℂ A] [NormedAlgebra ℂ B]
    {τA : A →L[ℂ] ℂ} {τB : B →L[ℂ] ℂ}
    (P : TracialStageResponses τA.toLinearMap τB.toLinearMap)
    (h : ∀ k, P.Rel Fin.elim0 k (fun i => i.elim0) (fun i => i.elim0))
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv :=
  P.sentence_values_eq (concrete_atom_moduli τA) (concrete_atom_moduli τB) h φ

end AFContinuousGame

#print axioms AFContinuousGame.uniform_mul_of_bounded
#print axioms AFContinuousGame.CTerm.bound_uniform
#print axioms AFContinuousGame.concrete_atom_moduli
#print axioms AFContinuousGame.TracialStageResponses.concrete_sentence_values_eq
