import TracialAtomModuli
import StageNormBalls

/-!
# Exact dense stage responses give the concrete metric game

The algebraic game supplies exact responses on the dense stage unions.
Radial rescaling lets an arbitrary played point be approximated in the
same closed ball before applying that exact response.
-/

namespace AFContinuousGame

variable {A B : Type} [NormedRing A] [NormedRing B] [StarRing A] [StarRing B]
  [NormedStarGroup A] [NormedStarGroup B] [NormedAlgebra ℂ A] [NormedAlgebra ℂ B]

private theorem val_cons {E : Type} [Norm E] {n : ℕ} {ctx : Fin n → NNReal} {s : NNReal}
    (z : {z : E // ‖z‖ ≤ (s : ℝ)}) (a : BallEnv E ctx) :
    (fun i => ((Fin.cons z a : BallEnv E (Fin.cons s ctx)) i).val) =
      Fin.cons z.val (fun i => (a i).val) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- An algebraic response system on the dense stage unions, with exact
norm-preserving responses. Atomic witnesses are common tracial stages. -/
structure ExactDenseStageResponses (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) where
  denseA : Set A
  denseB : Set B
  isDenseA : Dense denseA
  isDenseB : Dense denseB
  smulA : ∀ (c : ℝ) (z : A), z ∈ denseA → c • z ∈ denseA
  smulB : ∀ (c : ℝ) (z : B), z ∈ denseB → c • z ∈ denseB
  Rel : {n : ℕ} → ℕ → (Fin n → A) → (Fin n → B) → Prop
  stage : ∀ {n} {ctx : Fin n → NNReal} {k} {a : BallEnv A ctx} {b : BallEnv B ctx},
    Rel k (fun i => (a i).val) (fun i => (b i).val) → Nonempty (StageTupleMatch τA τB a b)
  lower : ∀ {n k l} {a : Fin n → A} {b : Fin n → B}, l ≤ k → Rel k a b → Rel l a b
  left : ∀ {n k} {a : Fin n → A} {b : Fin n → B},
    Rel (k + 1) a b → ∀ x ∈ denseA, ∃ y : B, ‖x‖ = ‖y‖ ∧ Rel k (Fin.cons x a) (Fin.cons y b)
  right : ∀ {n k} {a : Fin n → A} {b : Fin n → B},
    Rel (k + 1) a b → ∀ y ∈ denseB, ∃ x : A, ‖x‖ = ‖y‖ ∧ Rel k (Fin.cons x a) (Fin.cons y b)

/-- Exact answers on the dense stage unions supply all approximate ball-sort responses. -/
def ExactDenseStageResponses.toBallResponses {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}
    (R : ExactDenseStageResponses τA τB) : TracialStageResponses τA τB where
  Rel := fun _ k a b => R.Rel k (fun i => (a i).val) (fun i => (b i).val)
  stage p := R.stage p
  lower h p := R.lower h p
  left p s x δ hδ := by
    obtain ⟨x', hs, hn, hd⟩ := exists_normBall_approx_of_dense_smul R.denseA R.isDenseA R.smulA
      s.property x.property hδ
    obtain ⟨y, hnorm, q⟩ := R.left p x' hs
    have hy : ‖y‖ ≤ (s : ℝ) := hnorm.symm ▸ hn
    refine ⟨⟨x', hn⟩, ⟨y, hy⟩, ?_, ?_⟩
    · change dist x.val x' < δ
      simpa only [dist_comm] using hd
    · rw [val_cons, val_cons]
      exact q
  right p s y δ hδ := by
    obtain ⟨y', hs, hn, hd⟩ := exists_normBall_approx_of_dense_smul R.denseB R.isDenseB R.smulB
      s.property y.property hδ
    obtain ⟨x, hnorm, q⟩ := R.right p y' hs
    have hx : ‖x‖ ≤ (s : ℝ) := hnorm ▸ hn
    refine ⟨⟨x, hx⟩, ⟨y', hn⟩, ?_, ?_⟩
    · change dist y.val y' < δ
      simpa only [dist_comm] using hd
    · rw [val_cons, val_cons]
      exact q

/-- An exact dense stage game yields equal sentence values in the concrete
closed-ball language with the real and imaginary parts of the named traces. -/
theorem ExactDenseStageResponses.sentence_values_eq
    {τA : A →L[ℂ] ℂ} {τB : B →L[ℂ] ℂ}
    (R : ExactDenseStageResponses τA.toLinearMap τB.toLinearMap)
    (h : ∀ k, R.Rel k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv := by
  apply R.toBallResponses.concrete_sentence_values_eq _ φ
  intro j
  -- The underlying empty tuple is unique, irrespective of its dependent sort fields.
  have ea (a : Fin 0 → A) : a = Fin.elim0 := funext fun i => i.elim0
  have eb (b : Fin 0 → B) : b = Fin.elim0 := funext fun i => i.elim0
  change R.Rel j (fun i : Fin 0 => _) (fun i : Fin 0 => _)
  have hj (a : Fin 0 → A) (b : Fin 0 → B) : R.Rel j a b := by
    rw [ea a, eb b]
    exact h j
  exact hj _ _

end AFContinuousGame

#print axioms AFContinuousGame.ExactDenseStageResponses.toBallResponses
#print axioms AFContinuousGame.ExactDenseStageResponses.sentence_values_eq
