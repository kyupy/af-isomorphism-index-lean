import MetricQuantifiers
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Basic

/-!
# Concrete norm and trace predicates for stage matching

Unital star-algebra homomorphisms commute with evaluation of star-algebra
terms. Norm preservation and trace preservation then give exact agreement
of norm/distance and of each real trace predicate on played tuples.
-/

namespace AFContinuousGame

universe u v

/-- Finite complex unital star-algebra terms. -/
inductive CTerm (n : ℕ) where
  | var (i : Fin n)
  | zero
  | one
  | neg (x : CTerm n)
  | add (x y : CTerm n)
  | mul (x y : CTerm n)
  | scalar (t : ℂ) (x : CTerm n)
  | adj (x : CTerm n)

namespace CTerm

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Evaluate a term in the indicated unital star-algebra. -/
def eval {n : ℕ} (t : CTerm n) (a : Fin n → A) : A :=
  match t with
  | .var i => a i
  | .zero => 0
  | .one => 1
  | .neg x => -x.eval a
  | .add x y => x.eval a + y.eval a
  | .mul x y => x.eval a * y.eval a
  | .scalar c x => c • x.eval a
  | .adj x => star (x.eval a)

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]

/-- All operations in the term language commute with a unital star-algebra map. -/
theorem map_eval {n : ℕ} (t : CTerm n) (e : A →⋆ₐ[ℂ] B) (a : Fin n → A) :
    e (t.eval a) = t.eval (fun i => e (a i)) := by
  induction t with
  | var i => rfl
  | zero => exact map_zero e
  | one => exact map_one e
  | neg x ih => simpa only [eval, map_neg] using congrArg Neg.neg ih
  | add x y hx hy => simp only [eval, map_add, hx, hy]
  | mul x y hx hy => simp only [eval, map_mul, hx, hy]
  | scalar c x ih => simp only [eval, map_smul, ih]
  | adj x ih => simp only [eval, map_star, ih]

end CTerm

/-- Real-valued atomic predicates before normalization. -/
inductive CAtom (n : ℕ) where
  | norm (x : CTerm n)
  | distance (x y : CTerm n)
  | traceReal (x : CTerm n)
  | traceImag (x : CTerm n)

namespace CAtom

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [Norm A]

def rawEval {n : ℕ} (φ : CAtom n) (τ : A →ₗ[ℂ] ℂ) (a : Fin n → A) : ℝ :=
  match φ with
  | .norm x => ‖x.eval a‖
  | .distance x y => ‖x.eval a - y.eval a‖
  | .traceReal x => (τ (x.eval a)).re
  | .traceImag x => (τ (x.eval a)).im

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [Norm B]

/-- An exactly trace- and norm-preserving stage map matches all concrete atoms. -/
theorem rawEval_map_eq {n : ℕ} (φ : CAtom n) (e : A →⋆ₐ[ℂ] B)
    (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) (a : Fin n → A)
    (hnorm : ∀ x, ‖e x‖ = ‖x‖) (htrace : ∀ x, τB (e x) = τA x) :
    φ.rawEval τA a = φ.rawEval τB (fun i => e (a i)) := by
  cases φ with
  | norm x =>
    change ‖x.eval a‖ = ‖x.eval (fun i => e (a i))‖
    rw [← x.map_eval e a, hnorm]
  | distance x y =>
    change ‖x.eval a - y.eval a‖ =
      ‖x.eval (fun i => e (a i)) - y.eval (fun i => e (a i))‖
    rw [← x.map_eval e a, ← y.map_eval e a, ← map_sub, hnorm]
  | traceReal x =>
    change (τA (x.eval a)).re = (τB (x.eval (fun i => e (a i)))).re
    rw [← x.map_eval e a, htrace]
  | traceImag x =>
    change (τA (x.eval a)).im = (τB (x.eval (fun i => e (a i)))).im
    rw [← x.map_eval e a, htrace]

/-- Any common normalization of the atoms transports their equality to [0,1]. -/
theorem normalized_map_eq {n : ℕ} (φ : CAtom n) (normalize : ℝ → Truth)
    (e : A →⋆ₐ[ℂ] B) (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) (a : Fin n → A)
    (hnorm : ∀ x, ‖e x‖ = ‖x‖) (htrace : ∀ x, τB (e x) = τA x) :
    normalize (φ.rawEval τA a) = normalize (φ.rawEval τB (fun i => e (a i))) :=
  congrArg normalize (φ.rawEval_map_eq e τA τB a hnorm htrace)

end CAtom

end AFContinuousGame

#print axioms AFContinuousGame.CTerm.map_eval
#print axioms AFContinuousGame.CAtom.rawEval_map_eq
#print axioms AFContinuousGame.CAtom.normalized_map_eq
