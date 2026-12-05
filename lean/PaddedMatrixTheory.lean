import CanonicalOmegaStrategy
import CanonicalRankTransfer
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Terminal conditional integration: for actual dense matrix presentations
of the modeled padded groups, every sentence of the checked finite tracial
grammar has equal values. No claim about existence of the presentations. -/
namespace AFPrimeObstruction
namespace PaddedMatrixTheory

open scoped Ordinal ComplexOrder Matrix Matrix.Norms.L2Operator
open AFPadding AFGroupGame AFContinuousGame AFContinuousGame.CanonicalRankGame
open FiniteStageExtraction CanonicalOmegaStrategy ScaledRankBatch
open AFFiniteConjugacy (matrixUnit)
open AFBratteli

section Presentation

variable {A : Type} [CStarAlgebra A]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {RA : RankSystem I} {CA : TracialStageChain A}
variable {tA : RankLimit RA →+ ℚ} {τA : A →ₗ[ℂ] ℂ}
variable (L : MatrixChainRealization RA CA tA τA)

include L in
omit [∀ i, Fintype (I i)] in
/-- A point in each displayed matrix block certifies its positive size. -/
theorem presentation_dim_pos (i : ℕ) (k : I i) : 0 < RA.dim i k :=
  Nat.zero_lt_of_lt (L.point i k).isLt

omit [∀ i, Fintype (I i)] in
private theorem blockClass_eq_single (i : ℕ) (k : I i) :
    blockClass RA i k = rankLeg RA i (Pi.single k 1) := by
  unfold blockClass
  apply congrArg (rankLeg RA i)
  funext j
  by_cases h : j = k <;> simp [h]

include L in
omit [∀ i, Fintype (I i)] in
/-- No displayed rank-one class disappears. Eventual vanishing would make
its finite transition image a projection of rank zero in every block,
which contradicts injectivity of the ambient leg. No faithfulness hypothesis
on the prescribed trace is needed for this argument. -/
theorem presentation_block_survives (i : ℕ) (k : I i) : blockClass RA i k ≠ 0 := by
  intro hz
  have hz' : rankLeg RA i (Pi.single k 1) = rankLeg RA i 0 := by
    rw [← blockClass_eq_single, hz, map_zero]
  obtain ⟨j, hij, hzero⟩ := (rankLeg_eq_iff_eventual RA i _ _).mp hz'
  rw [L.rank_transition, map_zero] at hzero
  let p : Stage (RA.dim i) := matrixUnit k (L.point i k) (L.point i k)
  have hproj : IsStarProjection p := by
    simpa only [p] using
      AFFiniteConjugacy.matrixUnit_diagonal_projection (N := fun l : I i => Fin (RA.dim i l)) k (L.point i k)
  have hs : L.transition hij p = 0 := by
    funext l
    let ev : Stage (RA.dim j) →⋆ₐ[ℂ] Matrix (Fin (RA.dim j l)) (Fin (RA.dim j l)) ℂ :=
      { Pi.evalAlgHom ℂ (fun w => Matrix (Fin (RA.dim j w)) (Fin (RA.dim j w)) ℂ) l
        with map_star' := fun _ => rfl }
    have hq := hproj.map (ev.comp (L.transition hij))
    change IsStarProjection ((L.transition hij p) l) at hq
    have hk := congrFun hzero l
    change ((actualMult (L.transition hij) (L.point i) l k : ℕ) : ℤ) = 0 at hk
    have htr := matches_actualMult (L.transition hij) (L.point i) k l
    have hm : actualMult (L.transition hij) (L.point i) l k = 0 := by exact_mod_cast hk
    rw [hm, Nat.cast_zero] at htr
    change ((L.transition hij p) l).trace = 0 at htr
    change (L.transition hij p) l = 0
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    have hself := hq.isSelfAdjoint
    change ((L.transition hij p) l)ᴴ = (L.transition hij p) l at hself
    rw [hself, hq.isIdempotentElem.eq, htr]
  have hp : p = 0 := by
    apply L.injective i
    have he := DFunLike.congr_fun (L.coherent hij) p
    change L.leg j (L.transition hij p) = L.leg i p at he
    rw [hs, map_zero] at he
    exact he.symm.trans (map_zero _).symm
  have hentry := congrFun (congrFun (congrFun hp k) (L.point i k)) (L.point i k)
  simp [p, matrixUnit, Matrix.single_apply_same] at hentry

end Presentation

section Terminal

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
  [∀ i, DecidableEq (I i)] [∀ j, DecidableEq (J j)]
variable {RA : RankSystem I} {RB : RankSystem J}
variable {CA : TracialStageChain A} {CB : TracialStageChain B}
variable {τA : A →L[ℂ] ℂ} {τB : B →L[ℂ] ℂ}

/-- Terminal theorem for any empty strict group game at rank omega squared.
The operator norm and real and imaginary trace predicates are those in the
actual matrix presentations; initial charts are not an input. -/
theorem sentence_values_of_empty_scaled_game {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (E : QuotientIdentification RA H) (F : QuotientIdentification RB K)
    (L : MatrixChainRealization RA CA E.trace τA.toLinearMap)
    (R : MatrixChainRealization RB CB F.trace τB.toLinearMap)
    (game : DynamicScaledEF (Ordinal.omega0 * Ordinal.omega0) PEmpty
      (PEmpty.elim : PEmpty → AFTraceKernel.Group H)
      (PEmpty.elim : PEmpty → AFTraceKernel.Group K))
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv :=
  (strategyFromEmpty RA RB E F (presentation_dim_pos L) (presentation_dim_pos R)
    (presentation_block_survives L) (presentation_block_survives R) game).sentence_values_eq_of_canonical_matrix_strategies L R φ

/-- Main conditional integration: actual compatible dense finite matrix
presentations of the padded tree groups have equal tracial sentence values.
This theorem does not construct those matrix presentations. -/
theorem padded_matrix_sentence_values_eq {X Y : Type} [LinearOrder X] [LinearOrder Y]
    (tag : ℕ → ℕ) (hx : HasLeastIndex X) (hy : HasLeastIndex Y)
    (E : QuotientIdentification RA
      (TreeG tag (Blocks X (Ordinal.omega0 * (Ordinal.omega0 * Ordinal.omega0)))))
    (F : QuotientIdentification RB
      (TreeG tag (Blocks Y (Ordinal.omega0 * (Ordinal.omega0 * Ordinal.omega0)))))
    (L : MatrixChainRealization RA CA E.trace τA.toLinearMap)
    (R : MatrixChainRealization RB CB F.trace τB.toLinearMap)
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv :=
  (strategyFromPaddedTrees RA RB tag hx hy E F (presentation_dim_pos L)
    (presentation_dim_pos R) (presentation_block_survives L) (presentation_block_survives R)).sentence_values_eq_of_canonical_matrix_strategies L R φ

end Terminal
end PaddedMatrixTheory
end AFPrimeObstruction
#print axioms AFPrimeObstruction.PaddedMatrixTheory.presentation_dim_pos
#print axioms AFPrimeObstruction.PaddedMatrixTheory.presentation_block_survives
#print axioms AFPrimeObstruction.PaddedMatrixTheory.sentence_values_of_empty_scaled_game
#print axioms AFPrimeObstruction.PaddedMatrixTheory.padded_matrix_sentence_values_eq
