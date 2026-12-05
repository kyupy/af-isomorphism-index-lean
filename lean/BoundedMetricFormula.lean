import MetricQuantifiers
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.Pi

/-!
# A bounded many-sorted metric formula language

Atoms are interpreted as uniformly continuous predicates on the typed
environment. The model can use individual norm balls as its sorts.
-/

namespace AFContinuousGame

universe u

/-- Atomic symbols are allowed to depend on the entire tuple of variable sorts. -/
structure Signature where
  Sorts : Type u
  Atom : (n : ℕ) → (Fin n → Sorts) → Type u

/-- The finite metric formula grammar. The natural index bounds query rank;
weakening lets connective arguments have different ranks. -/
inductive Formula (L : Signature.{u}) : (n : ℕ) → (Fin n → L.Sorts) → ℕ → Type u where
  | atom {n ctx k} (a : L.Atom n ctx) : Formula L n ctx k
  | connect {n ctx k} (m : ℕ) (c : (Fin m → Truth) → Truth)
      (hc : UniformContinuous c) (children : Fin m → Formula L n ctx k) : Formula L n ctx k
  | inf {n ctx k} (s : L.Sorts) (φ : Formula L (n + 1) (Fin.cons s ctx) k) :
      Formula L n ctx (k + 1)
  | sup {n ctx k} (s : L.Sorts) (φ : Formula L (n + 1) (Fin.cons s ctx) k) :
      Formula L n ctx (k + 1)
  | weaken {n ctx l k} (φ : Formula L n ctx l) (h : l ≤ k) : Formula L n ctx k

/-- A metric carrier with nonempty named sorts and uniformly continuous atoms. -/
structure Model (L : Signature.{u}) where
  Carrier : Type u
  [metric : PseudoMetricSpace Carrier]
  domain : L.Sorts → Set Carrier
  domNonempty : ∀ s, (domain s).Nonempty
  atomEval : ∀ n (ctx : Fin n → L.Sorts), L.Atom n ctx → (∀ i, domain (ctx i)) → Truth
  atomUniform : ∀ n (ctx : Fin n → L.Sorts) (a : L.Atom n ctx),
    UniformContinuous (atomEval n ctx a)

attribute [instance] Model.metric

variable {L : Signature.{u}}

abbrev Model.Dom (M : Model L) (s : L.Sorts) := ↥(M.domain s)

instance (M : Model L) (s : L.Sorts) : Nonempty (M.Dom s) := (M.domNonempty s).to_subtype

abbrev Model.Env (M : Model L) {n : ℕ} (ctx : Fin n → L.Sorts) :=
  ∀ i, M.Dom (ctx i)

/-- Put a typed value in the first variable, preserving the remaining coordinates. -/
def Model.cons (M : Model L) {n : ℕ} {ctx : Fin n → L.Sorts} {s : L.Sorts}
    (z : M.Dom s) (a : M.Env ctx) : M.Env (Fin.cons s ctx) :=
  Fin.cons z a

theorem Model.cons_dist_env (M : Model L) {n : ℕ} {ctx : Fin n → L.Sorts} {s : L.Sorts}
    (z : M.Dom s) (a b : M.Env ctx) : dist (M.cons z a) (M.cons z b) ≤ dist a b := by
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change dist z z ≤ dist a b
    rw [dist_self]
    exact dist_nonneg
  · exact dist_le_pi_dist a b j

theorem Model.cons_dist_var (M : Model L) {n : ℕ} {ctx : Fin n → L.Sorts} {s : L.Sorts}
    (z w : M.Dom s) (a : M.Env ctx) : dist (M.cons z a) (M.cons w a) ≤ dist z w := by
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_rfl
  · change dist (a j) (a j) ≤ dist z w
    rw [dist_self]
    exact dist_nonneg

/-- Evaluation uses the full named quantifier sort, not just played points. -/
noncomputable def Formula.eval (M : Model L) {n : ℕ} {ctx : Fin n → L.Sorts} {k : ℕ}
    (φ : Formula L n ctx k) : M.Env ctx → Truth :=
  match φ with
  | .atom a => M.atomEval _ _ a
  | .connect _ c _ children => fun env => c (fun i => (children i).eval M env)
  | .inf s φ => fun env => ⨅ x : M.Dom s, φ.eval M (M.cons x env)
  | .sup s φ => fun env => ⨆ x : M.Dom s, φ.eval M (M.cons x env)
  | .weaken φ _ => φ.eval M

/-- Uniform continuity of every formula, including quantified subformulas. -/
theorem Formula.uniformEval (M : Model L) {n : ℕ} {ctx : Fin n → L.Sorts} {k : ℕ}
    (φ : Formula L n ctx k) : UniformContinuous (φ.eval M) := by
  induction φ with
  | atom a => exact M.atomUniform _ _ a
  | connect _ c hc children ih => exact hc.comp (uniformContinuous_pi.2 ih)
  | weaken φ _ ih => exact ih
  | inf s φ ih =>
    apply Metric.uniformContinuous_iff.2
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 ih (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun a b hab => ?_⟩
    apply lt_of_le_of_lt (dist_iInf_le_of_pointwise _ _ (ε := ε / 2) ?_) (half_lt_self hε)
    intro x
    exact (hclose ((M.cons_dist_env x a b).trans_lt hab)).le
  | sup s φ ih =>
    apply Metric.uniformContinuous_iff.2
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 ih (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun a b hab => ?_⟩
    apply lt_of_le_of_lt (dist_iSup_le_of_pointwise _ _ (ε := ε / 2) ?_) (half_lt_self hε)
    intro x
    exact (hclose ((M.cons_dist_env x a b).trans_lt hab)).le

end AFContinuousGame

#print axioms AFContinuousGame.Model.cons_dist_env
#print axioms AFContinuousGame.Model.cons_dist_var
#print axioms AFContinuousGame.Formula.uniformEval
