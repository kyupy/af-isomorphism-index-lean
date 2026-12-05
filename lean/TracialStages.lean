import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection

/-!
# Rank-one trace weights determine the whole finite-dimensional restriction

For a product of full matrix algebras, a cyclic scalar-valued linear functional is the sum
of its weights on one diagonal matrix unit per block times the unnormalized matrix traces.
In particular, the pullbacks of two possibly different ambient traces along possibly
different unital algebra homomorphisms agree exactly when the rank-one weights agree.
-/

open scoped BigOperators

namespace AFTracialStage

variable {R : Type*} [CommSemiring R]

/-- The trace property for a linear functional. Normalization, positivity and continuity
are not needed for this finite-dimensional restriction calculation. -/
def Cyclic {A : Type*} [Semiring A] [Algebra R A] (τ : A →ₗ[R] R) : Prop :=
  ∀ a b, τ (a * b) = τ (b * a)

section OneBlock
variable {N : Type*} [Fintype N] [DecidableEq N]
local notation "M" => Matrix N N R

/-- Cyclicity forces off-diagonal values to vanish and all diagonal unit values to agree. -/
theorem cyclic_matrix_unit (τ : M →ₗ[R] R) (hτ : Cyclic τ) (p i j : N) :
    τ (Matrix.single i j 1) = if i = j then τ (Matrix.single p p 1) else 0 := by
  by_cases h : i = j
  · subst j
    simpa using hτ (Matrix.single i p 1) (Matrix.single p i 1)
  · simpa [h, Ne.symm h] using hτ (Matrix.single i i 1) (Matrix.single i j 1)

/-- A cyclic linear functional on a full matrix algebra is a scalar multiple of matrix trace. -/
theorem cyclic_matrix_apply (τ : M →ₗ[R] R) (hτ : Cyclic τ) (p : N) (x : M) :
    τ x = x.trace * τ (Matrix.single p p 1) := by
  calc
    τ x = ∑ i, ∑ j, τ (Matrix.single i j (x i j)) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single x]
      simp only [map_sum]
    _ = ∑ i, ∑ j, x i j * (if i = j then τ (Matrix.single p p 1) else 0) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have h : x i j • (Matrix.single i j 1 : M) = Matrix.single i j (x i j) := by simp
      rw [← h, map_smul, cyclic_matrix_unit τ hτ p i j, smul_eq_mul]
    _ = x.trace * τ (Matrix.single p p 1) := by
      simp [Matrix.trace, Finset.sum_mul, mul_ite]
end OneBlock

section Product
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N : I → Type*) [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]
/-- The finite direct sum, written as a dependent finite product of full matrix algebras. -/
abbrev Stage := (k : I) → Matrix (N k) (N k) R
/-- One standard rank-one diagonal matrix unit, supported only in block k. -/
def rankOne (k : I) (p : N k) : Stage (R := R) N :=
  Pi.single k (Matrix.single p p 1)

variable {N}
/-- Exact reconstruction using one fixed diagonal matrix unit in each block. Each
matrix trace on the right is unnormalized; the weights carry all normalization. -/
theorem cyclic_stage_apply (τ : Stage (R := R) N →ₗ[R] R) (hτ : Cyclic τ)
    (p : ∀ k, N k) (x : Stage (R := R) N) :
    τ x = ∑ k, (x k).trace * τ (rankOne (R := R) N k (p k)) := by
  calc
    τ x = ∑ k, τ (Pi.single k (x k)) := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
    _ = _ := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      let f := τ.comp (LinearMap.single R (fun l => Matrix (N l) (N l) R) k)
      have hf : Cyclic f := by
        intro a b
        change τ (Pi.single k (a * b)) = τ (Pi.single k (b * a))
        rw [Pi.single_mul, Pi.single_mul, hτ]
      exact cyclic_matrix_apply f hf (p k) (x k)

/-- A cyclic linear functional on a stage is determined by the weights of the chosen
diagonal unit, one per block. No equality of the functionals is assumed elsewhere. -/
theorem cyclic_stage_eq_iff (τ σ : Stage (R := R) N →ₗ[R] R) (hτ : Cyclic τ) (hσ : Cyclic σ)
    (p : ∀ k, N k) :
    τ = σ ↔ ∀ k, τ (rankOne (R := R) N k (p k)) = σ (rankOne (R := R) N k (p k)) := by
  constructor
  · rintro rfl k
    rfl
  · intro h
    apply LinearMap.ext
    intro x
    rw [cyclic_stage_apply τ hτ p x, cyclic_stage_apply σ hσ p x]
    simp only [h]

variable {A B : Type*} [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Cyclicity pulls back through unital algebra homomorphisms. -/
theorem cyclic_comp (τ : A →ₗ[R] R) (hτ : Cyclic τ) (φ : B →ₐ[R] A) :
    Cyclic (τ.comp φ.toLinearMap) := by
  intro x y
  simpa using hτ (φ x) (φ y)

/-- The trace-preservation criterion for two actual unital maps into arbitrary ambient
algebras. In particular the ambient algebras need not be finite dimensional. -/
theorem ambient_trace_eq_iff (φ : Stage (R := R) N →ₐ[R] A) (ψ : Stage (R := R) N →ₐ[R] B)
    (τ : A →ₗ[R] R) (σ : B →ₗ[R] R) (hτ : Cyclic τ) (hσ : Cyclic σ)
    (p : ∀ k, N k) :
    (∀ x, τ (φ x) = σ (ψ x)) ↔
      ∀ k, τ (φ (rankOne (R := R) N k (p k))) = σ (ψ (rankOne (R := R) N k (p k))) := by
  change (∀ x, (τ.comp φ.toLinearMap) x = (σ.comp ψ.toLinearMap) x) ↔ _
  rw [← LinearMap.ext_iff]
  exact cyclic_stage_eq_iff _ _ (cyclic_comp τ hτ φ) (cyclic_comp σ hσ ψ) p
end Product

section Complex
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]

omit [Fintype I] in
/-- The tested elements are genuine star projections in the source algebra. -/
theorem rankOne_isStarProjection (k : I) (p : N k) :
    IsStarProjection (rankOne (R := ℂ) N k p) := by
  rw [isStarProjection_iff']
  constructor
  · simp [rankOne, ← Pi.single_mul]
  · simp [rankOne, Matrix.star_eq_conjTranspose]

/-- The usual normalized matrix trace: sum of diagonal entries divided by the dimension.
The formula is also defined on empty matrices, but normalization at one uses nonemptiness. -/
noncomputable def normalizedMatrixTrace (M : Type*) [Fintype M] :
    Matrix M M ℂ →ₗ[ℂ] ℂ :=
  (Fintype.card M : ℂ)⁻¹ • Matrix.traceLinearMap M ℂ ℂ

theorem normalizedMatrixTrace_apply {M : Type*} [Fintype M] (a : Matrix M M ℂ) :
    normalizedMatrixTrace M a = a.trace / Fintype.card M := by
  simp [normalizedMatrixTrace, div_eq_mul_inv, mul_comm]

theorem normalizedMatrixTrace_one (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M] :
    normalizedMatrixTrace M 1 = 1 := by
  rw [normalizedMatrixTrace_apply, Matrix.trace_one, div_self]
  exact_mod_cast Fintype.card_ne_zero

theorem cyclic_normalizedMatrixTrace (M : Type*) [Fintype M] [DecidableEq M] :
    Cyclic (normalizedMatrixTrace M) := by
  intro a b
  rw [normalizedMatrixTrace_apply, normalizedMatrixTrace_apply, Matrix.trace_mul_comm]

/-- Actual unital star-algebra homomorphisms into (possibly infinite-dimensional)
complex algebras, with the two components of the named trace as the conclusion. -/
theorem star_trace_predicates_iff {A B : Type*}
    [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B] [Star A] [Star B]
    (φ : Stage (R := ℂ) N →⋆ₐ[ℂ] A) (ψ : Stage (R := ℂ) N →⋆ₐ[ℂ] B)
    (τ : A →ₗ[ℂ] ℂ) (σ : B →ₗ[ℂ] ℂ) (hτ : Cyclic τ) (hσ : Cyclic σ)
    (p : ∀ k, N k) :
    (∀ x, (τ (φ x)).re = (σ (ψ x)).re ∧ (τ (φ x)).im = (σ (ψ x)).im) ↔
      ∀ k, τ (φ (rankOne N k (p k))) = σ (ψ (rankOne N k (p k))) := by
  calc
    _ ↔ (∀ x, τ (φ x) = σ (ψ x)) := forall_congr' (fun _ => Complex.ext_iff.symm)
    _ ↔ _ := ambient_trace_eq_iff φ.toAlgHom ψ.toAlgHom τ σ hτ hσ p

/-- In particular, for unital star homomorphisms into complex matrices of any positive
sizes (not necessarily the same size), rank-one weights determine the normalized traces
of all matched elements. -/
theorem normalized_matrix_embeddings_iff {M P : Type*}
    [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]
    (φ : Stage (R := ℂ) N →⋆ₐ[ℂ] Matrix M M ℂ)
    (ψ : Stage (R := ℂ) N →⋆ₐ[ℂ] Matrix P P ℂ) (p : ∀ k, N k) :
    (∀ x, (φ x).trace / Fintype.card M = (ψ x).trace / Fintype.card P) ↔
      ∀ k, (φ (rankOne N k (p k))).trace / Fintype.card M =
        (ψ (rankOne N k (p k))).trace / Fintype.card P := by
  simpa only [normalizedMatrixTrace_apply, StarAlgHom.coe_toAlgHom] using
    ambient_trace_eq_iff φ.toAlgHom ψ.toAlgHom (normalizedMatrixTrace M)
      (normalizedMatrixTrace P) (cyclic_normalizedMatrixTrace M) (cyclic_normalizedMatrixTrace P) p
end Complex

/-- Invariance under conjugation by any invertible element, hence under the unitary
adjustments that occur when extending a finite-dimensional match. -/
theorem cyclic_units_conjugate {A : Type*} [Semiring A] [Algebra R A]
    (τ : A →ₗ[R] R) (hτ : Cyclic τ) (u : Aˣ) (x : A) :
    τ ((u : A) * x * (↑u⁻¹ : A)) = τ x := by
  rw [hτ, ← mul_assoc, Units.inv_mul, one_mul]

end AFTracialStage

#print axioms AFTracialStage.cyclic_matrix_unit
#print axioms AFTracialStage.cyclic_matrix_apply
#print axioms AFTracialStage.cyclic_stage_apply
#print axioms AFTracialStage.cyclic_stage_eq_iff
#print axioms AFTracialStage.ambient_trace_eq_iff
#print axioms AFTracialStage.rankOne_isStarProjection
#print axioms AFTracialStage.normalizedMatrixTrace_one
#print axioms AFTracialStage.star_trace_predicates_iff
#print axioms AFTracialStage.normalized_matrix_embeddings_iff
#print axioms AFTracialStage.cyclic_units_conjugate
