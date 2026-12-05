import DenseStageAdapter
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite stage extension witnesses give exact dense-stage responses

Positions are common finite-dimensional placements in two stage chains. A
one-step certificate answers an entire later stage on the played side and
preserves both maps from the old common stage. The relation on tuples and
the exact dense-stage game are constructed from these stage-level data.
-/

namespace AFContinuousGame

variable {A B : Type} [NormedRing A] [NormedRing B] [StarRing A] [StarRing B]
  [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] [StarModule ℂ A] [StarModule ℂ B]

/-- An increasing family of unital finite-dimensional star-subalgebras with
dense union. The dense points and real-scaling closure are not extra data. -/
structure TracialStageChain (A : Type) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A] where
  obj : ℕ → StarSubalgebra ℂ A
  mono : Monotone obj
  finite : ∀ i, FiniteDimensional ℂ (obj i)
  dense : Dense (⋃ i, (obj i : Set A))

/-- A common finite-dimensional stage with placements in both chains.
On each side the image lies in some chain member, but the two images need
not themselves simultaneously be chain members. -/
structure FiniteStagePlacement (CA : TracialStageChain A) (CB : TracialStageChain B)
    (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) where
  Stage : Type
  [ring : Ring Stage]
  [starRing : StarRing Stage]
  [algebra : Algebra ℂ Stage]
  [finite : FiniteDimensional ℂ Stage]
  intoA : Stage →⋆ₐ[ℂ] A
  intoB : Stage →⋆ₐ[ℂ] B
  indexA : ℕ
  indexB : ℕ
  insideA : ∀ z, intoA z ∈ CA.obj indexA
  insideB : ∀ z, intoB z ∈ CB.obj indexB
  agreesNorm : ∀ z, ‖intoA z‖ = ‖intoB z‖
  agreesTrace : ∀ z, τA (intoA z) = τB (intoB z)

attribute [instance] FiniteStagePlacement.ring FiniteStagePlacement.starRing
  FiniteStagePlacement.algebra FiniteStagePlacement.finite

variable {CA : TracialStageChain A} {CB : TracialStageChain B}
  {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}

namespace FiniteStagePlacement

/-- A commuting extension of the common source preserves all old anchors,
on both sides, independently of which chain makes the next move. -/
structure Extension (P Q : FiniteStagePlacement CA CB τA τB) where
  embed : P.Stage →⋆ₐ[ℂ] Q.Stage
  overA : ∀ z, Q.intoA (embed z) = P.intoA z
  overB : ∀ z, Q.intoB (embed z) = P.intoB z

/-- The tuple pair comes from one list of common-stage elements. -/
def Factors (P : FiniteStagePlacement CA CB τA τB) {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∃ t : Fin n → P.Stage, (∀ i, P.intoA (t i) = a i) ∧ (∀ i, P.intoB (t i) = b i)

/-- Extending a stage keeps previously played ambient points literally fixed. -/
theorem Extension.cons_factors {P Q : FiniteStagePlacement CA CB τA τB}
    (e : Extension P Q) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (p : P.Factors a b) (z : Q.Stage) :
    Q.Factors (Fin.cons (Q.intoA z) a) (Fin.cons (Q.intoB z) b) := by
  obtain ⟨t, ha, hb⟩ := p
  refine ⟨Fin.cons z (fun i => e.embed (t i)), ?_, ?_⟩
  · exact Fin.cases rfl fun i => (e.overA (t i)).trans (ha i)
  · exact Fin.cases rfl fun i => (e.overB (t i)).trans (hb i)

end FiniteStagePlacement

/-- Finite rank certificate. For an allowed position and a requested later
stage on either side, the move data supply a lower-rank common placement,
commuting on the old placement and covering the requested stage. In an AF
application it is this rank-sensitive *existence* data that the ordered
K₀ strategy and finite-dimensional implementation still have to supply. -/
structure FiniteStageResponseKernel (CA : TracialStageChain A) (CB : TracialStageChain B)
    (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) where
  allowed : ℕ → FiniteStagePlacement CA CB τA τB → Prop
  seed : ∀ k, ∃ P, allowed k P
  lower : ∀ {k l P}, l ≤ k → allowed k P → allowed l P
  left : ∀ {k P}, allowed (k + 1) P → ∀ i, P.indexA ≤ i →
    ∃ Q, allowed k Q ∧ Nonempty (P.Extension Q) ∧
      ∀ x ∈ CA.obj i, ∃ z, Q.intoA z = x
  right : ∀ {k P}, allowed (k + 1) P → ∀ j, P.indexB ≤ j →
    ∃ Q, allowed k Q ∧ Nonempty (P.Extension Q) ∧
      ∀ y ∈ CB.obj j, ∃ z, Q.intoB z = y

namespace FiniteStageResponseKernel

variable (K : FiniteStageResponseKernel CA CB τA τB)

/-- The rank-indexed relation has an exact finite stage witness. -/
def Related {n : ℕ} (k : ℕ) (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∃ P, K.allowed k P ∧ P.Factors a b

theorem related_left {n k : ℕ} {a : Fin n → A} {b : Fin n → B}
    (p : K.Related (k + 1) a b) {i : ℕ} {x : A} (hx : x ∈ CA.obj i) :
    ∃ y : B, ‖x‖ = ‖y‖ ∧ K.Related k (Fin.cons x a) (Fin.cons y b) := by
  obtain ⟨P, hp, htuple⟩ := p
  obtain ⟨Q, hq, ⟨e⟩, hcover⟩ := K.left hp (max P.indexA i) (le_max_left _ _)
  obtain ⟨z, hz⟩ := hcover x (CA.mono (le_max_right P.indexA i) hx)
  refine ⟨Q.intoB z, ?_, Q, hq, ?_⟩
  · rw [← hz]
    exact Q.agreesNorm z
  · rw [← hz]
    exact e.cons_factors htuple z

theorem related_right {n k : ℕ} {a : Fin n → A} {b : Fin n → B}
    (p : K.Related (k + 1) a b) {j : ℕ} {y : B} (hy : y ∈ CB.obj j) :
    ∃ x : A, ‖x‖ = ‖y‖ ∧ K.Related k (Fin.cons x a) (Fin.cons y b) := by
  obtain ⟨P, hp, htuple⟩ := p
  obtain ⟨Q, hq, ⟨e⟩, hcover⟩ := K.right hp (max P.indexB j) (le_max_left _ _)
  obtain ⟨z, hz⟩ := hcover y (CB.mono (le_max_right P.indexB j) hy)
  refine ⟨Q.intoA z, ?_, Q, hq, ?_⟩
  · rw [← hz]
    exact Q.agreesNorm z
  · rw [← hz]
    exact e.cons_factors htuple z

variable [NormedStarGroup A] [NormedStarGroup B]

/-- Construct exact dense responses from certificates answering whole finite
stages. No approximate metric replies or sentence equivalence are assumed. -/
def toExactDenseStageResponses : ExactDenseStageResponses τA τB where
  denseA := ⋃ i, (CA.obj i : Set A)
  denseB := ⋃ i, (CB.obj i : Set B)
  isDenseA := CA.dense
  isDenseB := CB.dense
  smulA c _ hx := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (CA.obj i).smul_mem hi (c : ℂ)
  smulB c _ hy := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    apply Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (CB.obj i).smul_mem hi (c : ℂ)
  Rel := fun k a b => K.Related k a b
  stage p := by
    obtain ⟨P, _, t, ha, hb⟩ := p
    exact ⟨{
      Stage := P.Stage
      intoA := P.intoA
      intoB := P.intoB
      tuple := t
      mapsA := ha
      mapsB := hb
      agreesNorm := P.agreesNorm
      agreesTrace := P.agreesTrace }⟩
  lower h p := by
    obtain ⟨P, hp, ht⟩ := p
    exact ⟨P, K.lower h hp, ht⟩
  left p _ hx := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact K.related_left p (i := i) hi
  right p _ hy := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact K.related_right p (j := j) hj

omit [NormedStarGroup A] [NormedStarGroup B] in
theorem empty_related (k : ℕ) :
    K.Related k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) := by
  obtain ⟨P, hP⟩ := K.seed k
  exact ⟨P, hP, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

end FiniteStageResponseKernel

variable [NormedStarGroup A] [NormedStarGroup B]

/-- Finite-stage extension certificates imply the tracial sentence-value
conclusion via the exact dense stage game. The K₀ construction of the
certificates is not part of this implication. -/
theorem FiniteStageResponseKernel.sentence_values_eq
    {τA : A →L[ℂ] ℂ} {τB : B →L[ℂ] ℂ}
    (K : FiniteStageResponseKernel CA CB τA.toLinearMap τB.toLinearMap)
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv :=
  K.toExactDenseStageResponses.sentence_values_eq K.empty_related φ

end AFContinuousGame

#print axioms AFContinuousGame.FiniteStagePlacement.Extension.cons_factors
#print axioms AFContinuousGame.FiniteStageResponseKernel.toExactDenseStageResponses
#print axioms AFContinuousGame.FiniteStageResponseKernel.sentence_values_eq
