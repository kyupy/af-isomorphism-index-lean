import CanonicalRankMetricGame
import CanonicalAnchoredReply

/-!
# Matrix charts for canonical rank-game placements

A presentation relates an actual dense chain of full matrix products to
its canonical finite-rank quotient through explicit transition laws.
A chart identifies a common placement with concrete maps into those
matrix products, retaining both old columns in the quotient.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace AFContinuousGame.CanonicalRankGame

open AFPrimeObstruction.FiniteStageExtraction AFBratteli
open AFFiniteConjugacy (matrixUnit)
open AFFiniteMove

noncomputable section

section MatrixRanks
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {a : I → ℕ} {b : J → ℕ}

/-- Actual natural multiplicities of a finite unital star homomorphism,
computed from ranks of the images of rank-one matrix units. -/
def actualMult (f : Stage a →⋆ₐ[ℂ] Stage b) (p : ∀ i, Fin (a i)) : Matrix J I ℕ :=
  fun j i => (f (matrixUnit i (p i) (p i)) j).rank

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem matches_actualMult (f : Stage a →⋆ₐ[ℂ] Stage b) (p : ∀ i, Fin (a i)) :
    MatchesMultiplicity f p (actualMult f p) := by
  intro i j
  let ev : Stage b →⋆ₐ[ℂ] Matrix (Fin (b j)) (Fin (b j)) ℂ :=
    { Pi.evalAlgHom ℂ (fun k => Matrix (Fin (b k)) (Fin (b k)) ℂ) j
      with map_star' := fun _ => rfl }
  exact AFFiniteConjugacy.trace_projection_eq_rank
    ((AFFiniteConjugacy.matrixUnit_diagonal_projection (N := fun k => Fin (a k)) i (p i)).map (ev.comp f))

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem actualMult_eq (f : Stage a →⋆ₐ[ℂ] Stage b) (p : ∀ i, Fin (a i))
    (M : Matrix J I ℕ) (h : MatchesMultiplicity f p M) : actualMult f p = M := by
  funext j i
  exact_mod_cast ((matches_actualMult f p i j).symm.trans (h i j))

omit [Fintype J] [DecidableEq J] in
theorem actualMult_pushDims (f : Stage a →⋆ₐ[ℂ] Stage b) (p : ∀ i, Fin (a i)) :
    pushDims a (actualMult f p) = b := by
  funext j
  have h := trace_of_matchesMultiplicity f p (actualMult f p) (matches_actualMult f p) 1 j
  simp only [map_one, Pi.one_apply, Matrix.trace_one, Fintype.card_fin] at h
  exact_mod_cast h.symm

end MatrixRanks

section Presentations

variable {A : Type} [CStarAlgebra A]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {RA : RankSystem I} {CA : TracialStageChain A}
variable {tA : RankLimit RA →+ ℚ} {τA : A →ₗ[ℂ] ℂ}

/-- The explicit analytic realization premise of the canonical rank game:
actual finite product charts exhaust the supplied dense chain. Each
connecting star map induces the indicated canonical rank transition and
the ambient complex trace restricts to the canonical group trace weights. -/
structure MatrixChainRealization (RA : RankSystem I) (CA : TracialStageChain A)
    (tA : RankLimit RA →+ ℚ) (τA : A →ₗ[ℂ] ℂ) where
  leg : ∀ i, Stage (RA.dim i) →⋆ₐ[ℂ] A
  injective : ∀ i, Function.Injective (leg i)
  onto : ∀ i, (leg i).range = CA.obj i
  point : ∀ i j, Fin (RA.dim i j)
  transition : ∀ {i j}, i ≤ j → Stage (RA.dim i) →⋆ₐ[ℂ] Stage (RA.dim j)
  coherent : ∀ {i j} (h : i ≤ j), (leg j).comp (transition h) = leg i
  rank_transition : ∀ {i j} (h : i ≤ j) k,
    RA.move h (Pi.single k 1) = castRank (fun l => actualMult (transition h) (point i) l k)
  cyclic : AFTracialStage.Cyclic τA
  trace_leg : ∀ i j, τA (leg i (matrixUnit j (point i j) (point i j))) =
    (quotientWeights RA tA i j : ℂ)

namespace MatrixChainRealization

variable (C : MatrixChainRealization RA CA tA τA)

/-- The arithmetic representation formula for a finite rank column. -/
theorem column_leg {O : Type} (n : ℕ) (M : I n → O → ℕ) (k : O) :
    rankLeg RA n (castRank (fun j => M j k)) = pullLabels (blockClass RA n) M k := by
  have h := congrArg (rankLeg RA n) (rank_vector_decomposition (castRank (fun j => M j k)))
  rw [map_sum] at h
  simp only [castRank, natCast_zsmul, map_nsmul] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [blockClass]
  have he : (Pi.single j 1 : I n → ℤ) = (fun l => if l = j then 1 else 0) := by
    funext l
    by_cases hl : l = j
    · simp [hl]
    · simp [hl]
  rw [he]

/-- Moving an actual rank column agrees with the finite matrix on rank
coordinates. This is the required transition law on arbitrary vectors,
derived from the supplied law on basis vectors. -/
theorem move_columns {i j : ℕ} (h : i ≤ j) (v : Rank I i) :
    RA.move h v = ∑ k, v k • castRank (fun l => actualMult (C.transition h) (C.point i) l k) := by
  have he := congrArg (RA.move h) (rank_vector_decomposition v)
  rw [map_sum] at he
  simpa only [map_zsmul, C.rank_transition h] using he.symm

/-- The actual composite has the rank column predicted by the canonical
transition, including for maps into a stage that are not chart arrows. -/
theorem move_actualMult {O : Type} [Fintype O] [DecidableEq O] {d : O → ℕ}
    {i j : ℕ} (h : i ≤ j) (f : Stage d →⋆ₐ[ℂ] Stage (RA.dim i))
    (p : ∀ k, Fin (d k)) (k : O) :
    RA.move h (castRank (fun l => actualMult f p l k)) =
      castRank (fun l => actualMult ((C.transition h).comp f) p l k) := by
  have hc := matchesMultiplicity_comp f (C.transition h) p (C.point i)
    (actualMult f p) (actualMult (C.transition h) (C.point i))
    (matches_actualMult f p) (matches_actualMult (C.transition h) (C.point i))
  have hM := actualMult_eq _ _ _ hc
  rw [hM, C.move_columns]
  funext l
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, castRank, Matrix.mul_apply,
    Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The transition's rank prediction is the ordinary block trace of
the image of every chosen rank-one generator. -/
theorem transition_trace {O : Type} [Fintype O] [DecidableEq O] {d : O → ℕ}
    {i j : ℕ} (h : i ≤ j) (f : Stage d →⋆ₐ[ℂ] Stage (RA.dim i))
    (p : ∀ k, Fin (d k)) (k : O) (l : I j) :
    ((C.transition h) (f (matrixUnit k (p k) (p k))) l).trace =
      (RA.move h (castRank (fun m => actualMult f p m k)) l : ℂ) := by
  rw [C.move_actualMult h f p k]
  simpa only [castRank, Int.cast_natCast, StarAlgHom.comp_apply]
    using matches_actualMult ((C.transition h).comp f) p k l

end MatrixChainRealization
end Presentations
end
end AFContinuousGame.CanonicalRankGame

#print axioms AFContinuousGame.CanonicalRankGame.matches_actualMult
#print axioms AFContinuousGame.CanonicalRankGame.actualMult_pushDims
#print axioms AFContinuousGame.CanonicalRankGame.MatrixChainRealization.column_leg
#print axioms AFContinuousGame.CanonicalRankGame.MatrixChainRealization.move_columns
#print axioms AFContinuousGame.CanonicalRankGame.MatrixChainRealization.transition_trace
