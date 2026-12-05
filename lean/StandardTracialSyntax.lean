import TracialAtomModuli
import Mathlib.Analysis.CStarAlgebra.Classes

/-! A type- and semantics-preserving elaboration of the ordinary finitary
[0,1]-valued norm-ball language for unital C*-algebras with named trace.
Terms with explicit output sorts are erased to star terms. Formula inputs
have no quantifier rank annotation; the compiler computes it. -/

namespace AFContinuousGame.StandardTracial

open scoped NNReal

noncomputable section

/-- Standard typed operations of the unital complex star-algebra language.
Widening represents the usual inclusions between the named norm balls. -/
inductive Term {n : ℕ} (ctx : Fin n → ℝ≥0) : ℝ≥0 → Type where
  | var (i : Fin n) : Term ctx (ctx i)
  | zero : Term ctx 0
  | one : Term ctx 1
  | negate {r : ℝ≥0} (x : Term ctx r) : Term ctx r
  | add {r s : ℝ≥0} (x : Term ctx r) (y : Term ctx s) : Term ctx (r+s)
  | mul {r s : ℝ≥0} (x : Term ctx r) (y : Term ctx s) : Term ctx (r*s)
  | scalar {r : ℝ≥0} (c : ℂ) (x : Term ctx r) : Term ctx (‖c‖₊*r)
  | adjoint {r : ℝ≥0} (x : Term ctx r) : Term ctx r
  | widen {r s : ℝ≥0} (h : r ≤ s) (x : Term ctx r) : Term ctx s

def Term.erase {n : ℕ} {ctx : Fin n → ℝ≥0} {r : ℝ≥0} : Term ctx r → CTerm n
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .negate x => .neg x.erase
  | .add x y => .add x.erase y.erase
  | .mul x y => .mul x.erase y.erase
  | .scalar c x => .scalar c x.erase
  | .adjoint x => .adj x.erase
  | .widen _ x => x.erase

variable {A : Type} [CStarAlgebra A]

/-- Independent term evaluator: inclusions do not change the algebra element. -/
def Term.value {n : ℕ} {ctx : Fin n → ℝ≥0} {r : ℝ≥0} (x : Term ctx r) (a : BallEnv A ctx) : A :=
  match x with
  | .var i => a i
  | .zero => 0
  | .one => 1
  | .negate x => -x.value a
  | .add x y => x.value a + y.value a
  | .mul x y => x.value a * y.value a
  | .scalar c x => c • x.value a
  | .adjoint x => star (x.value a)
  | .widen _ x => x.value a

theorem Term.erase_value {n : ℕ} {ctx : Fin n → ℝ≥0} {r : ℝ≥0}
    (x : Term ctx r) (a : BallEnv A ctx) :
    x.erase.eval (fun i => (a i).val) = x.value a := by
  induction x <;> simp_all [Term.erase, Term.value, CTerm.eval]

theorem Term.value_mem [Nontrivial A] {n : ℕ} {ctx : Fin n → ℝ≥0} {r : ℝ≥0}
    (x : Term ctx r) (a : BallEnv A ctx) : ‖x.value a‖ ≤ (r : ℝ) := by
  induction x with
  | var i => exact (a i).property
  | zero => simp [Term.value]
  | one => simp [Term.value]
  | negate x ih => simpa only [Term.value, norm_neg] using ih
  | add x y hx hy =>
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  | mul x y hx hy =>
    exact (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) (NNReal.coe_nonneg _))
  | scalar c x ih =>
    simpa only [Term.value, NNReal.coe_mul, coe_nnNorm, norm_smul] using
      mul_le_mul_of_nonneg_left ih (norm_nonneg c)
  | adjoint x ih => simpa only [Term.value, norm_star] using ih
  | widen h x ih => exact ih.trans (by exact_mod_cast h)

/-- Ordinary atomic observables with function terms, before range rescaling. -/
inductive Atom {n : ℕ} (ctx : Fin n → ℝ≥0) where
  | norm {r : ℝ≥0} (x : Term ctx r)
  | metric {r s : ℝ≥0} (x : Term ctx r) (y : Term ctx s)
  | traceReal {r : ℝ≥0} (x : Term ctx r)
  | traceImag {r : ℝ≥0} (x : Term ctx r)

def Atom.erase {n : ℕ} {ctx : Fin n → ℝ≥0} : Atom ctx → CAtom n
  | .norm x => .norm x.erase
  | .metric x y => .distance x.erase y.erase
  | .traceReal x => .traceReal x.erase
  | .traceImag x => .traceImag x.erase

def Atom.value (τ : A →ₗ[ℂ] ℂ) {n : ℕ} {ctx : Fin n → ℝ≥0} (x : Atom ctx)
    (a : BallEnv A ctx) : ℝ :=
  match x with
  | .norm x => ‖x.value a‖
  | .metric x y => dist (x.value a) (y.value a)
  | .traceReal x => (τ (x.value a)).re
  | .traceImag x => (τ (x.value a)).im

theorem Atom.erase_value (τ : A →ₗ[ℂ] ℂ) {n : ℕ} {ctx : Fin n → ℝ≥0} (x : Atom ctx)
    (a : BallEnv A ctx) : x.erase.rawEval τ (fun i => (a i).val) = x.value τ a := by
  cases x <;> simp [Atom.erase, Atom.value, CAtom.rawEval, Term.erase_value, dist_eq_norm]

/-- Standard bounded expression trees: no indexing by quantifier rank. -/
inductive Expression : {n : ℕ} → (Fin n → ℝ≥0) → Type where
  | atom {n ctx} (x : Atom (n := n) ctx) (c : ℝ → Truth) (hc : UniformContinuous c) : Expression ctx
  | connect {n} {ctx : Fin n → ℝ≥0} (m : ℕ) (c : (Fin m → Truth) → Truth) (hc : Continuous c)
      (args : Fin m → Expression ctx) : Expression ctx
  | inf {n} {ctx : Fin n → ℝ≥0} (r : ℝ≥0) (x : Expression (Fin.cons r ctx)) : Expression ctx
  | sup {n} {ctx : Fin n → ℝ≥0} (r : ℝ≥0) (x : Expression (Fin.cons r ctx)) : Expression ctx

def Expression.rank {n : ℕ} {ctx : Fin n → ℝ≥0} : Expression ctx → ℕ
  | .atom _ _ _ => 0
  | .connect _ _ _ args => Finset.univ.sup fun i => (args i).rank
  | .inf _ x => x.rank + 1
  | .sup _ x => x.rank + 1

/-- The use of weakening here only aligns children's finite quantifier ranks. -/
def Expression.compile {n : ℕ} {ctx : Fin n → ℝ≥0} (x : Expression ctx) :
    Formula TracialLanguage n ctx x.rank :=
  match x with
  | .atom a c hc => .atom ⟨a.erase, c, hc⟩
  | .connect _ c hc args => Formula.connectContinuous c hc fun i =>
      .weaken (args i).compile (Finset.le_sup (f := fun j => (args j).rank) (Finset.mem_univ i))
  | .inf r x => .inf r x.compile
  | .sup r x => .sup r x.compile

/-- Usual continuous first-order semantics on all named closed norm balls,
independent of the normalized stage-game grammar. -/
def Expression.value {n : ℕ} {ctx : Fin n → ℝ≥0} (x : Expression ctx) (τ : A →ₗ[ℂ] ℂ)
    (a : BallEnv A ctx) : Truth :=
  match x with
  | .atom t c _ => c (t.value τ a)
  | .connect _ c _ args => c (fun i => (args i).value τ a)
  | .inf r body => ⨅ z : {b : A // ‖b‖ ≤ (r : ℝ)}, body.value τ (Fin.cons z a)
  | .sup r body => ⨆ z : {b : A // ‖b‖ ≤ (r : ℝ)}, body.value τ (Fin.cons z a)

theorem Expression.compile_eval {n : ℕ} {ctx : Fin n → ℝ≥0} (x : Expression ctx)
    (τ : A →L[ℂ] ℂ) (a : BallEnv A ctx) :
    x.compile.eval (tracialModel A τ.toLinearMap (concrete_atom_moduli τ)) a =
      x.value τ.toLinearMap a := by
  induction x with
  | atom t c hc =>
    change c (t.erase.rawEval τ.toLinearMap (fun i => (a i).val)) = c (t.value τ.toLinearMap a)
    rw [t.erase_value]
  | connect m c hc args ih =>
    change c (fun i => (args i).compile.eval (tracialModel A τ.toLinearMap (concrete_atom_moduli τ)) a) =
      c (fun i => (args i).value τ.toLinearMap a)
    exact congrArg c (funext (fun i => ih i a))
  | inf r body ih =>
    change (⨅ z : {b : A // ‖b‖ ≤ (r : ℝ)}, body.compile.eval
      (tracialModel A τ.toLinearMap (concrete_atom_moduli τ)) (Fin.cons z a)) = _
    simp only [Expression.value, ih]
  | sup r body ih =>
    change (⨆ z : {b : A // ‖b‖ ≤ (r : ℝ)}, body.compile.eval
      (tracialModel A τ.toLinearMap (concrete_atom_moduli τ)) (Fin.cons z a)) = _
    simp only [Expression.value, ih]

/-- Conventional bounded signed normalization on [-R,R]. Outside this finite
interval the clipping only supplies a globally uniform extension. -/
def signedNormalize (R : ℝ) (x : ℝ) : Truth :=
  Set.projIcc 0 1 zero_le_one ((x + R) / (2*R))

theorem uniformContinuous_signedNormalize (R : ℝ) : UniformContinuous (signedNormalize R) := by
  have hsum : UniformContinuous (fun x : ℝ => x+R) := uniformContinuous_id.add uniformContinuous_const
  have h : UniformContinuous (fun x : ℝ => (x+R)/(2*R)) := by
    have hsm := hsum.const_smul (2*R)⁻¹
    change UniformContinuous (fun x : ℝ => (2*R)⁻¹*(x+R)) at hsm
    simpa only [div_eq_mul_inv, mul_comm] using hsm
  exact (LipschitzWith.projIcc (a := 0) (b := 1) zero_le_one).uniformContinuous.comp h

theorem signedNormalize_recover {R x : ℝ} (hR : 0 < R) (hx : x ∈ Set.Icc (-R) R) :
    2*R*(signedNormalize R x : ℝ)-R = x := by
  have h2 : 0 < 2*R := by positivity
  have hi : (x+R)/(2*R) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hx.1]) h2.le, (div_le_iff₀ h2).2 (by linarith [hx.2])⟩
  rw [signedNormalize, Set.projIcc_of_mem _ hi]
  change 2*R*((x+R)/(2*R))-R = x
  field_simp
  ring

end
end AFContinuousGame.StandardTracial

#print axioms AFContinuousGame.StandardTracial.Expression.compile_eval
#print axioms AFContinuousGame.StandardTracial.signedNormalize_recover
