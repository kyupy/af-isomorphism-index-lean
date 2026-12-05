import CanonicalRankCharts
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! Concrete common-placement charts over the two canonical rank limits. -/

open scoped BigOperators Matrix.Norms.L2Operator

namespace AFContinuousGame.CanonicalRankGame

open AFPrimeObstruction.FiniteStageExtraction AFBratteli
open AFFiniteConjugacy (matrixUnit)
open AFFiniteMove

noncomputable section

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
  [∀ i, DecidableEq (I i)] [∀ j, DecidableEq (J j)]
variable {RA : RankSystem I} {RB : RankSystem J}
variable {CA : TracialStageChain A} {CB : TracialStageChain B}
variable {tA : RankLimit RA →+ ℚ} {tB : RankLimit RB →+ ℚ}
variable {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}

private theorem blockClass_single {K : ℕ → Type} [∀ k, DecidableEq (K k)]
    (R : RankSystem K) (n : ℕ) (k : K n) :
    blockClass R n k = rankLeg R n (Pi.single k 1) := by
  unfold blockClass
  apply congrArg (rankLeg R n)
  funext l
  by_cases hl : l = k <;> simp [hl]

private theorem id_column {K : Type} [DecidableEq K] {d : K → ℕ}
    (p : ∀ k, Fin (d k)) (k : K) :
    (fun j => (actualMult (StarAlgHom.id ℂ (Stage d)) p j k : ℤ)) = Pi.single k 1 := by
  have h : MatchesMultiplicity (StarAlgHom.id ℂ (Stage d)) p (fun j i => if j = i then 1 else 0) := by
    intro i j
    change (matrixUnit (N := fun i => Fin (d i)) i (p i) (p i) j).trace =
      ((if j = i then 1 else 0 : ℕ) : ℂ)
    by_cases hj : j = i
    · subst j
      simp [matrixUnit, Matrix.trace_single_eq_same]
    · simp [matrixUnit, hj]
  rw [actualMult_eq _ _ _ h]
  funext j
  by_cases hj : j = k <;> simp [hj]

/-- A common finite matrix algebra placed in two ambient chain stages,
with the actual multiplicity columns realizing both group labels. -/
structure MatrixPlacement
    (L : MatrixChainRealization RA CA tA τA) (R : MatrixChainRealization RB CB tB τB)
    (p : Profile RA RB) where
  i : ℕ
  j : ℕ
  f : Stage p.dim →⋆ₐ[ℂ] Stage (RA.dim i)
  g : Stage p.dim →⋆ₐ[ℂ] Stage (RB.dim j)
  point : ∀ k, Fin (p.dim k)
  leftClass : ∀ k, rankLeg RA i (castRank (fun l => actualMult f point l k)) = p.a k
  rightClass : ∀ k, rankLeg RB j (castRank (fun l => actualMult g point l k)) = p.b k
  norm_eq : ∀ z, ‖L.leg i (f z)‖ = ‖R.leg j (g z)‖
  trace_eq : ∀ z, τA (L.leg i (f z)) = τB (R.leg j (g z))

namespace MatrixPlacement

variable {L : MatrixChainRealization RA CA tA τA} {R : MatrixChainRealization RB CB tB τB}
variable {p : Profile RA RB}

def metric (P : MatrixPlacement L R p) : FiniteStagePlacement CA CB τA τB where
  Stage := Stage p.dim
  intoA := (L.leg P.i).comp P.f
  intoB := (R.leg P.j).comp P.g
  indexA := P.i
  indexB := P.j
  insideA z := by
    rw [← L.onto]
    exact ⟨P.f z, rfl⟩
  insideB z := by
    rw [← R.onto]
    exact ⟨P.g z, rfl⟩
  agreesNorm := P.norm_eq
  agreesTrace := P.trace_eq

omit [∀ j, Fintype (J j)] in
/-- The actual chosen-side transition supplies the group game's legal
refinement matrix. The quotient equation follows from coherence. -/
theorem read_left (P : MatrixPlacement L R p) {i : ℕ} (hi : P.i ≤ i) :
    let m := actualMult ((L.transition hi).comp P.f) P.point
    pushDims p.dim m = RA.dim i ∧ pullLabels (blockClass RA i) m = p.a := by
  dsimp only
  refine ⟨actualMult_pushDims _ _, ?_⟩
  funext k
  rw [← MatrixChainRealization.column_leg (RA := RA) i
    (fun l h => actualMult ((L.transition hi).comp P.f) P.point l h) k]
  rw [← L.move_actualMult hi P.f P.point k, rankLeg_coherent, P.leftClass]

omit [∀ i, Fintype (I i)] in
/-- Right-side chosen refinement, with the same canonical interpretation. -/
theorem read_right (P : MatrixPlacement L R p) {j : ℕ} (hj : P.j ≤ j) :
    let m := actualMult ((R.transition hj).comp P.g) P.point
    pushDims p.dim m = RB.dim j ∧ pullLabels (blockClass RB j) m = p.b := by
  dsimp only
  refine ⟨actualMult_pushDims _ _, ?_⟩
  funext k
  rw [← MatrixChainRealization.column_leg (RA := RB) j
    (fun l h => actualMult ((R.transition hj).comp P.g) P.point l h) k]
  rw [← R.move_actualMult hj P.g P.point k, rankLeg_coherent, P.rightClass]

/-- Implement a compatible group reply and keep a new matrix chart,
ready to feed back into the group strategy at the next rank. -/
theorem implement_left (P : MatrixPlacement L R p) {i : ℕ} (hi : P.i ≤ i)
    (b : I i → RankLimit RB)
    (hanchor : pullLabels b (actualMult ((L.transition hi).comp P.f) P.point) = p.b)
    (hv : Valid RA RB tA tB (leftProfile RA RB i b)) :
    ∃ Q : MatrixPlacement L R (leftProfile RA RB i b), Nonempty (P.metric.Extension Q.metric) ∧
      ∀ x ∈ CA.obj i, ∃ z, Q.metric.intoA z = x := by
  let f := (L.transition hi).comp P.f
  let m := actualMult f P.point
  have hanch (k : p.Block) :
      (∑ a, (m a k : ℤ) • b a) =
        rankLeg RB P.j (castRank (fun l => actualMult P.g P.point l k)) := by
    rw [P.rightClass]
    simpa only [natCast_zsmul, pullLabels] using congrFun hanchor k
  have htrA (k : I i) :
      τA (L.leg i (matrixUnit k (L.point i k) (L.point i k))) = (tB (b k) : ℂ) := by
    rw [L.trace_leg, quotientWeights, ← blockClass_single]
    exact congrArg (fun z : ℚ => (z : ℂ)) (hv.trace_eq k)
  obtain ⟨j, _, _, v, hvleg, E, hEA, φ, hEB, hφ⟩ :=
    implement_anchored_reply RB tB τA τB L.cyclic R.cyclic
      (L.leg i) R.leg (L.injective i) R.injective
      (fun h => R.transition h) (fun _ h => R.coherent h)
      f P.g P.point (L.point i) R.point m (matches_actualMult f P.point)
      (fun k => castRank (fun l => actualMult P.g P.point l k))
      (fun _ h k l => R.transition_trace h P.g P.point k l)
      b (fun k => (hv.positiveB k).1) (fun k => (hv.positiveB k).2)
      hv.scaleB hanch htrA R.trace_leg P.j
  let Q : MatrixPlacement L R (leftProfile RA RB i b) :=
    { i := i
      j := j
      f := StarAlgHom.id ℂ _
      g := φ
      point := L.point i
      leftClass := fun k => by
        change rankLeg RA i (castRank (fun l => actualMult (StarAlgHom.id ℂ _) (L.point i) l k)) =
          blockClass RA i k
        exact (congrArg (rankLeg RA i) (id_column (L.point i) (k : I i))).trans
          (blockClass_single RA i (k : I i)).symm
      rightClass := fun k => by
        change rankLeg RB j (castRank (fun l => actualMult φ (L.point i) l k)) = b k
        rw [actualMult_eq _ _ _ hφ]
        exact hvleg k
      norm_eq := fun z => by
        change ‖L.leg i z‖ = ‖R.leg j (φ z)‖
        rw [← hEA]
        have hz := E.norm_eq z
        rwa [hEB] at hz
      trace_eq := fun z => by
        change τA (L.leg i z) = τB (R.leg j (φ z))
        rw [← hEA]
        have hz := E.trace_eq z
        rwa [hEB] at hz }
  refine ⟨Q, ⟨⟨E.extend, ?_, ?_⟩⟩, ?_⟩
  · intro z
    change L.leg i (E.extend z) = L.leg P.i (P.f z)
    calc
      _ = E.intoA (E.extend z) := DFunLike.congr_fun hEA.symm (E.extend z)
      _ = L.leg i (L.transition hi (P.f z)) := E.overA z
      _ = _ := DFunLike.congr_fun (L.coherent hi) (P.f z)
  · intro z
    change R.leg j (φ (E.extend z)) = R.leg P.j (P.g z)
    have he := E.overB z
    rwa [hEB] at he
  · intro x hx
    rw [← L.onto] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, hz⟩

private def flipProfile (p : Profile RA RB) : Profile RB RA where
  Block := p.Block
  dim := p.dim
  a := p.b
  b := p.a

private def flip (P : MatrixPlacement L R p) : MatrixPlacement R L (flipProfile p) where
  i := P.j
  j := P.i
  f := P.g
  g := P.f
  point := P.point
  leftClass := P.rightClass
  rightClass := P.leftClass
  norm_eq z := (P.norm_eq z).symm
  trace_eq z := (P.trace_eq z).symm

/-- Right-side implementation by interchanging the ambient presentations. -/
theorem implement_right (P : MatrixPlacement L R p) {j : ℕ} (hj : P.j ≤ j)
    (a : J j → RankLimit RA)
    (hanchor : pullLabels a (actualMult ((R.transition hj).comp P.g) P.point) = p.a)
    (hv : Valid RA RB tA tB (rightProfile RA RB j a)) :
    ∃ Q : MatrixPlacement L R (rightProfile RA RB j a), Nonempty (P.metric.Extension Q.metric) ∧
      ∀ y ∈ CB.obj j, ∃ z, Q.metric.intoB z = y := by
  have hv' : Valid RB RA tB tA (leftProfile RB RA j a) :=
    ⟨hv.dim_pos, hv.positiveB, hv.positiveA, hv.scaleB, hv.scaleA, fun k => (hv.trace_eq k).symm⟩
  obtain ⟨Q, ⟨e⟩, cov⟩ := P.flip.implement_left hj a hanchor hv'
  exact ⟨Q.flip, ⟨⟨e.embed, e.overB, e.overA⟩⟩, cov⟩

end MatrixPlacement

/-- Once the two actual matrix presentations and an initial matched
placement at every rank are supplied, the canonical quotient strategy
alone chooses the moves. No anchored realization hypothesis is needed:
both exact moves are constructed from the supplied stage charts. -/
def Strategy.ofMatrixPresentations
    (S : Strategy RA RB tA tB)
    (L : MatrixChainRealization RA CA tA τA) (R : MatrixChainRealization RB CB tB τB)
    (initial : ∀ k, ∃ p, S.allowed k p ∧ Nonempty (MatrixPlacement L R p)) :
    FiniteStageResponseKernel CA CB τA τB where
  allowed k Q := ∃ p, ∃ P : MatrixPlacement L R p, S.allowed k p ∧ Q = P.metric
  seed k := by
    obtain ⟨p, hp, ⟨P⟩⟩ := initial k
    exact ⟨P.metric, p, P, hp, rfl⟩
  lower h hp := by
    obtain ⟨p, P, hp, hP⟩ := hp
    exact ⟨p, P, S.lower h hp, hP⟩
  left hp i hi := by
    obtain ⟨p, P, hp, rfl⟩ := hp
    obtain ⟨hd, he⟩ := P.read_left hi
    obtain ⟨b, hb, hrel⟩ := S.left hp i _ hd he
    obtain ⟨Q, hExt, hCov⟩ := P.implement_left hi b hrel (S.good hb)
    exact ⟨Q.metric, ⟨_, Q, hb, rfl⟩, hExt, hCov⟩
  right hp j hj := by
    obtain ⟨p, P, hp, rfl⟩ := hp
    obtain ⟨hd, he⟩ := P.read_right hj
    obtain ⟨a, ha, hrel⟩ := S.right hp j _ hd he
    obtain ⟨Q, hExt, hCov⟩ := P.implement_right hj a hrel (S.good ha)
    exact ⟨Q.metric, ⟨_, Q, ha, rfl⟩, hExt, hCov⟩

/-- The actual matrix stage presentation version of the implication, with
only the group strategy and the initial charts still as hypotheses. -/
theorem Strategy.sentence_values_eq_of_matrix_presentations
    {τA : A →L[ℂ] ℂ} {τB : B →L[ℂ] ℂ}
    (S : Strategy RA RB tA tB)
    (L : MatrixChainRealization RA CA tA τA.toLinearMap)
    (R : MatrixChainRealization RB CB tB τB.toLinearMap)
    (initial : ∀ k, ∃ p, S.allowed k p ∧ Nonempty (MatrixPlacement L R p))
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv :=
  (S.ofMatrixPresentations L R initial).sentence_values_eq φ

end
end AFContinuousGame.CanonicalRankGame

#print axioms AFContinuousGame.CanonicalRankGame.MatrixPlacement.read_left
#print axioms AFContinuousGame.CanonicalRankGame.MatrixPlacement.read_right
#print axioms AFContinuousGame.CanonicalRankGame.MatrixPlacement.implement_left

#print axioms AFContinuousGame.CanonicalRankGame.MatrixPlacement.implement_right
#print axioms AFContinuousGame.CanonicalRankGame.Strategy.ofMatrixPresentations
#print axioms AFContinuousGame.CanonicalRankGame.Strategy.sentence_values_eq_of_matrix_presentations
