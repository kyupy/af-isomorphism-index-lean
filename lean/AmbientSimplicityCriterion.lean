import CanonicalPositiveMixing
import StrictStageTraceUniqueness
import CompletedTraceStates

/-! Simplicity in the unital C*-homomorphism characterization: every map
from a realized strict rank presentation into a nonzero C*-algebra is
injective. No use of an ideal quotient or classification theorem. -/

open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace AFAlgebraicLimit

open AFPrimeObstruction.FiniteStageExtraction AFPrimeObstruction.ScaledRankBatch
open AFContinuousGame AFContinuousGame.CanonicalRankGame AFBratteli AFFiniteMove
open AFFiniteConjugacy (matrixUnit matrixUnit_sum_diag)

noncomputable section

section Matrices
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}
variable {B : Type} [CStarAlgebra B]

omit [Fintype J] in
/-- A nonzero entry of a killed element forces the entire corresponding
matrix block into the kernel. -/
theorem kills_block_of_entry (f : Stage d →⋆ₐ[ℂ] B) (z : Stage d) (hz : f z = 0)
    (j : J) (a b : Fin (d j)) (hab : z j a b ≠ 0) (r s : Fin (d j)) :
    f (matrixUnit j r s) = 0 := by
  have hm : matrixUnit j r a * z * matrixUnit j b s =
      (z j a b) • matrixUnit j r s := by
    funext l
    by_cases hl : l = j
    · subst l
      simp only [Pi.mul_apply, Pi.smul_apply, matrixUnit, Pi.single_eq_same,
        Matrix.single_mul_mul_single, one_mul, mul_one]
      ext x y
      by_cases hx : r = x <;> by_cases hy : s = y <;>
        simp [hx, hy]
    · simp [Pi.mul_apply, matrixUnit, Pi.single_eq_of_ne hl]
  have hf := congrArg f hm
  simp only [map_mul, hz, mul_zero, zero_mul, map_smul] at hf
  exact (smul_eq_zero.mp hf.symm).resolve_left hab

omit [Fintype J] [DecidableEq J] in
private theorem exists_nonzero_entry (z : Stage d) (j : J) (hz : z j ≠ 0) :
    ∃ a b, z j a b ≠ 0 := by
  by_contra! h
  exact hz (by ext a b; exact h a b)

end Matrices

variable {A : Type} [CStarAlgebra A]
  {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {R : RankSystem I} {CA : TracialStageChain A} {τ : A →ₗ[ℂ] ℂ} {H : Type} [AddCommGroup H]
  (E : QuotientIdentification R H) (L : MatrixChainRealization R CA E.trace τ)
  {B : Type} [CStarAlgebra B] [Nontrivial B]

/-- The kernel of a unital ambient star homomorphism cannot meet any
finite stage nontrivially: a killed old block would kill every block of
the single later stage supplied by canonical positive mixing. -/
theorem matrix_leg_composite_injective (f : A →⋆ₐ[ℂ] B) (i : ℕ) :
    Function.Injective (f.comp (L.leg i)) := by
  intro x y hxy
  by_contra hne
  let z := x - y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hk : (f.comp (L.leg i)) z = 0 := by
    change (f.comp (L.leg i)) (x-y) = 0
    rw [map_sub, hxy, sub_self]
  have hex : ∃ k, z k ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨k, hzk⟩ := hex
  obtain ⟨a, b, hab⟩ := exists_nonzero_entry z k hzk
  let e : Stage (R.dim i) := matrixUnit (N := fun l => Fin (R.dim i l)) k (L.point i k) (L.point i k)
  have he : (f.comp (L.leg i)) e = 0 := kills_block_of_entry _ z hk k a b hab _ _
  obtain ⟨j, h, hfull⟩ := eventual_positive_column E L i k
  let v := L.transition h e
  let g := f.comp (L.leg j)
  have hg : g v = 0 := by
    change f (L.leg j (L.transition h e)) = 0
    have hleg := DFunLike.congr_fun (L.coherent h) e
    change L.leg j (L.transition h e) = L.leg i e at hleg
    rw [hleg]
    exact he
  have hall (l : I j) (r s : Fin (R.dim j l)) : g (matrixUnit l r s) = 0 := by
    have hv : v l ≠ 0 := by
      intro hv
      have ht := matches_actualMult (L.transition h) (L.point i) k l
      change (v l).trace = (actualMult (L.transition h) (L.point i) l k : ℂ) at ht
      rw [hv, Matrix.trace_zero] at ht
      have hz : actualMult (L.transition h) (L.point i) l k = 0 := by exact_mod_cast ht.symm
      exact (hfull l).ne' hz
    obtain ⟨a, b, hb⟩ := exists_nonzero_entry v l hv
    exact kills_block_of_entry g v hg l a b hb r s
  have h1 : g (1 : Stage (R.dim j)) = 0 := by
    rw [← matrixUnit_sum_diag (N := fun l => Fin (R.dim j l)), map_sum]
    exact Finset.sum_eq_zero (fun k _ => hall k.1 k.2 k.2)
  exact one_ne_zero ((map_one g).symm.trans h1)

include E L in
/-- Simplicity in the star-homomorphism characterization. The proposition
does not presuppose or construct the C*-norm on an abstract ideal quotient. -/
theorem injective_unital_star_hom (f : A →⋆ₐ[ℂ] B) : Function.Injective f := by
  have hf : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1
      (fun x => by simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le f x)
  let N : Set A := {x | ‖f x‖ = ‖x‖}
  have hclosed : IsClosed N := isClosed_eq (continuous_norm.comp hf) continuous_norm
  have hdense : (⋃ i, (CA.obj i : Set A)) ⊆ N := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hi' : x ∈ (L.leg i).range := L.onto i ▸ hi
    obtain ⟨y, rfl⟩ := hi'
    change ‖(f.comp (L.leg i)) y‖ = ‖L.leg i y‖
    rw [NonUnitalStarAlgHom.norm_map _ (matrix_leg_composite_injective E L f i),
      NonUnitalStarAlgHom.norm_map _ (L.injective i)]
  have hall (x : A) : ‖f x‖ = ‖x‖ := by
    apply closure_minimal hdense hclosed
    rw [CA.dense.closure_eq]
    trivial
  intro x y hxy
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hall, map_sub, hxy, sub_self, norm_zero]

end
end AFAlgebraicLimit

#print axioms AFAlgebraicLimit.kills_block_of_entry
#print axioms AFAlgebraicLimit.matrix_leg_composite_injective
#print axioms AFAlgebraicLimit.injective_unital_star_hom


namespace AFScheduledMatrix

open AFAlgebraicLimit AFAlgebraicLimit.StrictStageTrace

noncomputable section

variable (α : Type) [Preorder α] [DecidableLT α] [Encodable α] [DecidableEq α]
  (p : ℕ → ℕ)

/-- The actual scheduled AF completion has exactly one tracial state. -/
theorem computedAF_trace_unique (σ : ComputedAF α p →L[ℂ] ℂ)
    (cyclic : AFTracialStage.Cyclic σ.toLinearMap)
    (positive : ∀ x, 0 ≤ σ (star x * x)) (unit : σ 1 = 1) :
    σ = computedAFTrace α p :=
  state_unique_of_quotient σ (computedIdentification α p) (computedAFPresentation α p)
    cyclic positive unit

/-- Every unital star hom from the actual scheduled completion to a
nonzero C*-algebra is injective. -/
theorem computedAF_unital_star_hom_injective {B : Type} [CStarAlgebra B] [Nontrivial B]
    (f : ComputedAF α p →⋆ₐ[ℂ] B) : Function.Injective f :=
  injective_unital_star_hom (computedIdentification α p) (computedAFPresentation α p) f

end
end AFScheduledMatrix

#print axioms AFScheduledMatrix.computedAF_trace_unique
#print axioms AFScheduledMatrix.computedAF_unital_star_hom_injective
