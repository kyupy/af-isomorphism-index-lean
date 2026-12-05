import BoundedMetricFormula

/-!
# Approximate two-sided response implies equality of finite sentence values

This is the formula-evaluation part of the metric partial-isomorphism
argument. Algebraic stage construction must supply the response system.
-/

namespace AFContinuousGame

universe u

variable {L : Signature.{u}}

/-- A move stays in its named sort. The played side may be perturbed by any
positive tolerance; the response pair is exactly matched at the next rank. -/
structure ResponseSystem (M N : Model L) where
  Rel : {n : ℕ} → (ctx : Fin n → L.Sorts) → ℕ → M.Env ctx → N.Env ctx → Prop
  atoms : ∀ {n} {ctx : Fin n → L.Sorts} {k} {a : M.Env ctx} {b : N.Env ctx},
    Rel ctx k a b → ∀ f : L.Atom n ctx, M.atomEval n ctx f a = N.atomEval n ctx f b
  lower : ∀ {n} {ctx : Fin n → L.Sorts} {k l} {a : M.Env ctx} {b : N.Env ctx},
    l ≤ k → Rel ctx k a b → Rel ctx l a b
  left : ∀ {n} {ctx : Fin n → L.Sorts} {k} {a : M.Env ctx} {b : N.Env ctx},
    Rel ctx (k + 1) a b → ∀ (s : L.Sorts) (x : M.Dom s) (δ : ℝ), 0 < δ →
      ∃ (x' : M.Dom s) (y : N.Dom s),
        dist x x' < δ ∧ Rel (Fin.cons s ctx) k (M.cons x' a) (N.cons y b)
  right : ∀ {n} {ctx : Fin n → L.Sorts} {k} {a : M.Env ctx} {b : N.Env ctx},
    Rel ctx (k + 1) a b → ∀ (s : L.Sorts) (y : N.Dom s) (δ : ℝ), 0 < δ →
      ∃ (x : M.Dom s) (y' : N.Dom s),
        dist y y' < δ ∧ Rel (Fin.cons s ctx) k (M.cons x a) (N.cons y' b)

variable {M N : Model L}

/-- Matched subformula values yield two-sided approximation of the full
quantifier ranges, not merely the values on responses. -/
theorem ResponseSystem.quantifiedValuesApprox (P : ResponseSystem M N)
    {n k : ℕ} {ctx : Fin n → L.Sorts} {a : M.Env ctx} {b : N.Env ctx}
    (p : P.Rel ctx (k + 1) a b) (s : L.Sorts)
    (U : M.Env (Fin.cons s ctx) → Truth) (V : N.Env (Fin.cons s ctx) → Truth)
    (hU : UniformContinuous U) (hV : UniformContinuous V)
    (hEq : ∀ a' b', P.Rel (Fin.cons s ctx) k a' b' → U a' = V b') :
    (∀ x : M.Dom s, ∀ ε > 0, ∃ y : N.Dom s,
      dist (U (M.cons x a)) (V (N.cons y b)) < ε) ∧
    (∀ y : N.Dom s, ∀ ε > 0, ∃ x : M.Dom s,
      dist (U (M.cons x a)) (V (N.cons y b)) < ε) := by
  constructor
  · intro x ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 hU ε hε
    obtain ⟨x', y, hx, q⟩ := P.left p s x δ hδ
    refine ⟨y, ?_⟩
    rw [← hEq _ _ q]
    exact hclose ((M.cons_dist_var x x' a).trans_lt hx)
  · intro y ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 hV ε hε
    obtain ⟨x, y', hy, q⟩ := P.right p s y δ hδ
    refine ⟨x, ?_⟩
    rw [hEq _ _ q, dist_comm]
    exact hclose ((N.cons_dist_var y y' b).trans_lt hy)

/-- The finite formula evaluation induction for normalized continuous semantics. -/
theorem ResponseSystem.eval_eq (P : ResponseSystem M N)
    {n k : ℕ} {ctx : Fin n → L.Sorts} (φ : Formula L n ctx k) :
    ∀ {a : M.Env ctx} {b : N.Env ctx}, P.Rel ctx k a b → φ.eval M a = φ.eval N b := by
  induction φ with
  | atom f =>
    intro a b p
    exact P.atoms p f
  | connect m c hc children ih =>
    intro a b p
    change c (fun i => (children i).eval M a) = c (fun i => (children i).eval N b)
    apply congrArg c
    exact funext fun i => ih i p
  | weaken φ h ih =>
    intro a b p
    exact ih (P.lower h p)
  | inf s φ ih =>
    intro a b p
    have hr := P.quantifiedValuesApprox p s (φ.eval M) (φ.eval N)
      (φ.uniformEval M) (φ.uniformEval N) (fun _ _ q => ih q)
    exact iInf_eq_of_mutual_approx _ _ hr.1 hr.2
  | sup s φ ih =>
    intro a b p
    have hr := P.quantifiedValuesApprox p s (φ.eval M) (φ.eval N)
      (φ.uniformEval M) (φ.uniformEval N) (fun _ _ q => ih q)
    exact iSup_eq_of_mutual_approx _ _ hr.1 hr.2

abbrev Sentence (L : Signature.{u}) (k : ℕ) := Formula L 0 Fin.elim0 k

def Model.emptyEnv (M : Model L) : M.Env (Fin.elim0 : Fin 0 → L.Sorts) :=
  fun i => i.elim0

/-- Matching empty positions at every finite rank imply equality of all
sentence values in this many-sorted grammar. -/
theorem ResponseSystem.sentence_values_eq (P : ResponseSystem M N)
    (h : ∀ k, P.Rel Fin.elim0 k M.emptyEnv N.emptyEnv)
    {k : ℕ} (φ : Sentence L k) : φ.eval M M.emptyEnv = φ.eval N N.emptyEnv :=
  P.eval_eq φ (h k)

end AFContinuousGame

#print axioms AFContinuousGame.ResponseSystem.quantifiedValuesApprox
#print axioms AFContinuousGame.ResponseSystem.eval_eq
#print axioms AFContinuousGame.ResponseSystem.sentence_values_eq
