import MetricResponses
import TracialPredicates
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# A trace-preserving stage-game adapter

The models have closed norm-ball sorts and the concrete norm, distance,
and two scalar trace predicates of the complex unital star-algebra
language. Exactly matching diagrams through common stages provide
the atoms required by the metric formula-evaluation theorem.
-/

namespace AFContinuousGame

/-- An atom together with its chosen common normalization. -/
structure NormalizedAtom (n : ℕ) where
  raw : CAtom n
  normalize : ℝ → Truth
  uniformNormalize : UniformContinuous normalize

/-- Nonnegative radii name the ball sorts; atoms operate on tuples of star terms. -/
abbrev TracialLanguage : Signature where
  Sorts := NNReal
  Atom n _ := NormalizedAtom n

/-- An actual tuple whose entries lie in the prescribed closed norm balls. -/
abbrev BallEnv (A : Type) [Norm A] {n : ℕ} (ctx : Fin n → NNReal) :=
  ∀ i, {x : A // ‖x‖ ≤ (ctx i : ℝ)}

section Model

variable (A : Type) [NormedRing A] [StarRing A] [Algebra ℂ A]

/-- Uniform continuity of the selected concrete atoms on their bounded sorts. -/
def AtomModuli (τ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ n (ctx : Fin n → NNReal) (f : NormalizedAtom n),
    UniformContinuous (fun a : BallEnv A ctx => f.normalize (f.raw.rawEval τ (fun i => (a i).val)))

/-- The concrete tracial model of the bounded language. -/
abbrev tracialModel (τ : A →ₗ[ℂ] ℂ) (hUC : AtomModuli A τ) : Model TracialLanguage where
  Carrier := A
  domain r := {x | ‖x‖ ≤ (r : ℝ)}
  domNonempty r := ⟨0, by
    change ‖(0 : A)‖ ≤ (r : ℝ)
    rw [norm_zero]
    exact r.property⟩
  atomEval := fun _ _ f a => f.normalize (f.raw.rawEval τ (fun i => (a i).val))
  atomUniform := hUC

end Model

section Stage

variable {A B : Type} [NormedRing A] [NormedRing B] [StarRing A] [StarRing B]
  [Algebra ℂ A] [Algebra ℂ B]

/-- A played pair of tuples factors through the same unital star-algebra stage
with identical ambient norm and trace on elements of that stage. The stage
can in particular be a finite-dimensional subalgebra. -/
structure StageTupleMatch (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) {n : ℕ}
    {ctx : Fin n → NNReal} (a : BallEnv A ctx) (b : BallEnv B ctx) where
  Stage : Type
  [ring : Ring Stage]
  [starRing : StarRing Stage]
  [algebra : Algebra ℂ Stage]
  intoA : Stage →⋆ₐ[ℂ] A
  intoB : Stage →⋆ₐ[ℂ] B
  tuple : Fin n → Stage
  mapsA : ∀ i, intoA (tuple i) = (a i).val
  mapsB : ∀ i, intoB (tuple i) = (b i).val
  agreesNorm : ∀ z, ‖intoA z‖ = ‖intoB z‖
  agreesTrace : ∀ z, τA (intoA z) = τB (intoB z)

attribute [instance] StageTupleMatch.ring StageTupleMatch.starRing StageTupleMatch.algebra

/-- The exact stage comparison matches every normalized named atom. -/
theorem StageTupleMatch.atom_eq {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}
    {n : ℕ} {ctx : Fin n → NNReal} {a : BallEnv A ctx} {b : BallEnv B ctx}
    (p : StageTupleMatch τA τB a b) (f : NormalizedAtom n) :
    f.normalize (f.raw.rawEval τA fun i => (a i).val) =
      f.normalize (f.raw.rawEval τB fun i => (b i).val) := by
  apply congrArg f.normalize
  have evalA (t : CTerm n) : t.eval (fun i => (a i).val) = p.intoA (t.eval p.tuple) := by
    rw [← funext p.mapsA]
    exact (t.map_eval p.intoA p.tuple).symm
  have evalB (t : CTerm n) : t.eval (fun i => (b i).val) = p.intoB (t.eval p.tuple) := by
    rw [← funext p.mapsB]
    exact (t.map_eval p.intoB p.tuple).symm
  cases f.raw with
  | norm x =>
    simpa only [CAtom.rawEval, evalA, evalB] using p.agreesNorm (x.eval p.tuple)
  | distance x y =>
    simp only [CAtom.rawEval, evalA, evalB, ← map_sub]
    exact p.agreesNorm (x.eval p.tuple - y.eval p.tuple)
  | traceReal x =>
    simpa only [CAtom.rawEval, evalA, evalB] using congrArg Complex.re (p.agreesTrace (x.eval p.tuple))
  | traceImag x =>
    simpa only [CAtom.rawEval, evalA, evalB] using congrArg Complex.im (p.agreesTrace (x.eval p.tuple))

/-- Of the stage game, only stage witnesses, the rank change, and the ability
to answer each move within its named ball are used by the logical transfer. -/
structure TracialStageResponses (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) where
  Rel : {n : ℕ} → (ctx : Fin n → NNReal) → ℕ → BallEnv A ctx → BallEnv B ctx → Prop
  stage : ∀ {n} {ctx : Fin n → NNReal} {k} {a : BallEnv A ctx} {b : BallEnv B ctx},
    Rel ctx k a b → Nonempty (StageTupleMatch τA τB a b)
  lower : ∀ {n} {ctx : Fin n → NNReal} {k l} {a : BallEnv A ctx} {b : BallEnv B ctx},
    l ≤ k → Rel ctx k a b → Rel ctx l a b
  left : ∀ {n} {ctx : Fin n → NNReal} {k} {a : BallEnv A ctx} {b : BallEnv B ctx},
    Rel ctx (k + 1) a b → ∀ (s : NNReal) (x : {x : A // ‖x‖ ≤ (s : ℝ)}) (δ : ℝ), 0 < δ →
      ∃ (x' : {x : A // ‖x‖ ≤ (s : ℝ)}) (y : {y : B // ‖y‖ ≤ (s : ℝ)}),
        dist x x' < δ ∧ Rel (Fin.cons s ctx) k (Fin.cons x' a) (Fin.cons y b)
  right : ∀ {n} {ctx : Fin n → NNReal} {k} {a : BallEnv A ctx} {b : BallEnv B ctx},
    Rel ctx (k + 1) a b → ∀ (s : NNReal) (y : {y : B // ‖y‖ ≤ (s : ℝ)}) (δ : ℝ), 0 < δ →
      ∃ (x : {x : A // ‖x‖ ≤ (s : ℝ)}) (y' : {y : B // ‖y‖ ≤ (s : ℝ)}),
        dist y y' < δ ∧ Rel (Fin.cons s ctx) k (Fin.cons x a) (Fin.cons y' b)

/-- Convert a stage response system to the logical game. -/
def TracialStageResponses.toResponseSystem {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}
    (P : TracialStageResponses τA τB) (uA : AtomModuli A τA) (uB : AtomModuli B τB) :
    ResponseSystem (tracialModel A τA uA) (tracialModel B τB uB) where
  Rel := fun ctx k a b => P.Rel ctx k a b
  atoms p f := by
    obtain ⟨q⟩ := P.stage p
    exact q.atom_eq f
  lower := P.lower
  left := P.left
  right := P.right

/-- Sentence-value equality for concrete named traces given exact stage matches
and arbitrarily good two-sided replies in each closed norm-ball sort. -/
theorem TracialStageResponses.sentence_values_eq {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}
    (P : TracialStageResponses τA τB) (uA : AtomModuli A τA) (uB : AtomModuli B τB)
    (h : ∀ k, P.Rel Fin.elim0 k (fun i => i.elim0) (fun i => i.elim0))
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA uA) (tracialModel A τA uA).emptyEnv =
      φ.eval (tracialModel B τB uB) (tracialModel B τB uB).emptyEnv :=
  (P.toResponseSystem uA uB).sentence_values_eq h φ

end Stage

end AFContinuousGame

#print axioms AFContinuousGame.StageTupleMatch.atom_eq
#print axioms AFContinuousGame.TracialStageResponses.sentence_values_eq
