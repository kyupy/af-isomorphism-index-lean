import FiniteTraceProfile
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Star.StarAlgHom

/-! Explicit block diagonal implementation of a simultaneous finite rank
presentation. This does not establish that such a presentation exists in a
given inductive limit. -/
namespace AFPrimeObstruction
namespace FiniteRankLift

open scoped BigOperators Matrix
open AFTraceKernel

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Stage {ι : Type*} (d : ι → ℕ) := (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℂ

variable (d : I → ℕ) (e : J → ℕ) (m : J → I → ℕ)

abbrev Copies (j : J) := Σ i, Fin (m j i)
abbrev Amplified (j : J) := Σ b : Copies m j, Fin (d b.1)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem card_amplified (j : J) : Fintype.card (Amplified d m j) = ∑ i, m j i * d i := by
  rw [Fintype.card_sigma, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  simp

private noncomputable def amplitude (hu : ∀ j, (∑ i, m j i * d i) = e j) (j : J) :
    Amplified d m j ≃ Fin (e j) :=
  Fintype.equivOfCardEq (by rw [card_amplified, hu, Fintype.card_fin])

private def rawBlock (j : J) (x : Stage d) :
    Matrix (Amplified d m j) (Amplified d m j) ℂ :=
  Matrix.blockDiagonal' (fun b : Copies m j => x b.1)

private noncomputable def row (hu : ∀ j, (∑ i, m j i * d i) = e j) (j : J) :
    Stage d →⋆ₐ[ℂ] Matrix (Fin (e j)) (Fin (e j)) ℂ :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ (amplitude d e m hu j)).toStarAlgHom.comp
    { toFun := rawBlock d m j
      map_one' := Matrix.blockDiagonal'_one
      map_zero' := Matrix.blockDiagonal'_zero
      map_add' := fun _ _ => Matrix.blockDiagonal'_add _ _
      map_mul' := fun _ _ => Matrix.blockDiagonal'_mul _ _
      commutes' := fun r => by
        simp only [Algebra.algebraMap_eq_smul_one, rawBlock]
        rw [show (fun b : Copies m j => (r • (1 : Stage d)) b.1) =
          r • (1 : ∀ b : Copies m j, Matrix (Fin (d b.1)) (Fin (d b.1)) ℂ) from rfl]
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
      map_star' := fun x => (Matrix.blockDiagonal'_conjTranspose (fun b : Copies m j => x b.1)).symm }

/-- Repeat each source block exactly the prescribed number of times in each
target block; the size equation supplies the reindexing. -/
noncomputable def blockLift (hu : ∀ j, (∑ i, m j i * d i) = e j) : Stage d →⋆ₐ[ℂ] Stage e where
  toFun x j := row d e m hu j x
  map_one' := funext (fun j => map_one (row d e m hu j))
  map_zero' := funext (fun j => map_zero (row d e m hu j))
  map_add' x y := funext (fun j => map_add (row d e m hu j) x y)
  map_mul' x y := funext (fun j => map_mul (row d e m hu j) x y)
  commutes' r := funext (fun j => (row d e m hu j).commutes r)
  map_star' x := funext (fun j => map_star (row d e m hu j) x)

omit [Fintype J] [DecidableEq J] in
theorem blockLift_injective (hu : ∀ j, (∑ i, m j i * d i) = e j)
    (hcol : ∀ i, ∃ j, 0 < m j i) : Function.Injective (blockLift d e m hu) := by
  intro x y hxy
  funext i
  obtain ⟨j, hj⟩ := hcol i
  have hh := congrFun hxy j
  change Matrix.reindexStarAlgEquiv ℂ ℂ (amplitude d e m hu j) (rawBlock d m j x) =
    Matrix.reindexStarAlgEquiv ℂ ℂ (amplitude d e m hu j) (rawBlock d m j y) at hh
  have hh' := (Matrix.reindexStarAlgEquiv ℂ ℂ (amplitude d e m hu j)).injective hh
  let b : Copies m j := ⟨i, ⟨0, hj⟩⟩
  ext a c
  have he := congrFun (congrFun hh' ⟨b, a⟩) ⟨b, c⟩
  simpa only [rawBlock, Matrix.blockDiagonal'_apply_eq] using he

omit [Fintype J] [DecidableEq J] in
theorem blockLift_trace_row (hu : ∀ j, (∑ i, m j i * d i) = e j) (x : Stage d) (j : J) :
    ((blockLift d e m hu x) j).trace =
      ∑ i, (m j i : ℂ) * (x i).trace := by
  change (Matrix.reindexStarAlgEquiv ℂ ℂ (amplitude d e m hu j) (rawBlock d m j x)).trace = _
  change (∑ a, (rawBlock d m j x) ((amplitude d e m hu j).symm a) ((amplitude d e m hu j).symm a)) = _
  calc
    _ = (rawBlock d m j x).trace :=
      (amplitude d e m hu j).symm.sum_comp (fun a => (rawBlock d m j x) a a)
    _ = _ := by
      rw [rawBlock, Matrix.trace_blockDiagonal', ← Finset.univ_sigma_univ, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ _ : Fin (m j i), (x i).trace) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Rational weights times the unnormalized complex matrix traces. -/
def weightedTrace {ι : Type*} [Fintype ι] {a : ι → ℕ}
    (w : ι → ℚ) (x : Stage a) : ℂ := ∑ i, (w i : ℂ) * (x i).trace

omit [DecidableEq J] in
theorem blockLift_weightedTrace (hu : ∀ j, (∑ i, m j i * d i) = e j)
    (w : J → ℚ) (r : I → ℚ) (hr : ∀ i, (∑ j, w j * (m j i : ℚ)) = r i) (x : Stage d) :
    weightedTrace w (blockLift d e m hu x) = weightedTrace r x := by
  have hcast (i : I) : (∑ j, (w j : ℂ) * (m j i : ℂ)) = (r i : ℂ) := by
    exact_mod_cast hr i
  calc
    _ = ∑ j, ∑ i, ((w j : ℂ) * (m j i : ℂ)) * (x i).trace := by
      simp only [weightedTrace, blockLift_trace_row, Finset.mul_sum, mul_assoc]
    _ = ∑ i, (∑ j, (w j : ℂ) * (m j i : ℂ)) * (x i).trace := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [hcast, weightedTrace]


section Profile

variable {H : Type*} [AddCommGroup H]

/-- The weights read off from a simultaneous finite rank map. -/
def rankWeights (rank : (J → ℤ) →+ AFTraceKernel.Group H) (j : J) : ℚ :=
  traceQ (rank (Pi.single j (1 : ℤ)))

theorem rank_trace_formula (rank : (J → ℤ) →+ AFTraceKernel.Group H) (v : J → ℤ) :
    traceQ (rank v) = ∑ j, rankWeights rank j * (v j : ℚ) := by
  let τ := traceQ.comp rank
  change τ v = _
  have he : τ (∑ j, Pi.single j (v j)) = τ v := congrArg τ (Finset.univ_sum_single v)
  rw [map_sum] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  have hh : Pi.single j (v j) = v j • Pi.single (M := fun _ : J => ℤ) j (1 : ℤ) := by
    funext k
    by_cases hjk : k = j
    · subst k
      simp
    · simp [Pi.single_eq_of_ne hjk]
  rw [hh, map_zsmul, zsmul_eq_mul, mul_comm]
  rfl

/-- A finite rank presentation for a given positive profile. The target scale
must be reflected at this stage: equality with its image detects the actual
dimension vector, but no general injectivity is required. -/
structure SimultaneousRanks (a : I → AFTraceKernel.Group H) (u : AFTraceKernel.Group H)
    (e : J → ℕ) where
  rank : (J → ℤ) →+ AFTraceKernel.Group H
  column : I → J → ℕ
  image : ∀ i, rank (fun j => (column i j : ℤ)) = a i
  scale : rank (fun j => (e j : ℤ)) = u
  reflectsScale : ∀ v : J → ℤ, rank v = u → v = fun j => (e j : ℤ)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem rows_of_rankPresentation {a : I → AFTraceKernel.Group H} {u : AFTraceKernel.Group H}
    (S : SimultaneousRanks a u e) (hs : (∑ i, d i • a i) = u) :
    ∀ j, (∑ i, S.column i j * d i) = e j := by
  let v : J → ℤ := ∑ i, d i • (fun j => (S.column i j : ℤ))
  have hv : S.rank v = u := by
    simp only [v, map_sum, map_nsmul, S.image, hs]
  have he := S.reflectsScale v hv
  intro j
  have hj := congrFun he j
  change v j = (e j : ℤ) at hj
  simp only [v, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at hj
  exact_mod_cast (show (∑ i, (S.column i j : ℤ) * (d i : ℤ)) = (e j : ℤ) by simpa only [mul_comm] using hj)

omit [Fintype I] [DecidableEq I] in
theorem weights_of_rankPresentation {a : I → AFTraceKernel.Group H} {u : AFTraceKernel.Group H}
    (S : SimultaneousRanks a u e) (r : I → ℚ) (hr : ∀ i, traceQ (a i) = r i) :
    ∀ i, (∑ j, rankWeights S.rank j * (S.column i j : ℚ)) = r i := by
  intro i
  have hi := rank_trace_formula S.rank (fun j => (S.column i j : ℤ))
  rw [S.image, hr] at hi
  simpa only [Int.cast_natCast] using hi.symm

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem columns_of_rankPresentation {a : I → AFTraceKernel.Group H} {u : AFTraceKernel.Group H}
    (S : SimultaneousRanks a u e) (ha : ∀ i, a i ≠ 0) :
    ∀ i, ∃ j, 0 < S.column i j := by
  intro i
  by_contra! h
  have hz : (fun j => (S.column i j : ℤ)) = 0 := by
    funext j
    have hj : S.column i j = 0 := Nat.eq_zero_of_le_zero (h j)
    simp [hj]
  exact ha i ((S.image i).symm.trans (hz ▸ S.rank.map_zero))

/-- The simultaneous representatives of a finite positive profile produce an
actual unital injective complex *-algebra homomorphism, preserving the full
weighted matrix trace. -/
theorem lift_profile {a : I → AFTraceKernel.Group H} {u : AFTraceKernel.Group H}
    (S : SimultaneousRanks a u e) (r : I → ℚ)
    (ha : ∀ i, Pos (a i) ∧ a i ≠ 0 ∧ traceQ (a i) = r i) (hs : (∑ i, d i • a i) = u) :
    ∃ F : Stage d →⋆ₐ[ℂ] Stage e, Function.Injective F ∧
      ∀ x, weightedTrace (rankWeights S.rank) (F x) = weightedTrace r x := by
  let hu := rows_of_rankPresentation d e S hs
  refine ⟨blockLift d e (fun j i => S.column i j) hu, ?_, ?_⟩
  · exact blockLift_injective d e _ hu (columns_of_rankPresentation e S (fun i => (ha i).2.1))
  · exact blockLift_weightedTrace d e _ hu _ r (weights_of_rankPresentation e S r (fun i => (ha i).2.2))

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
/-- The integer multiplicity matrix commutes with the given rank realization
on every formal source rank vector, not just the unit. -/
theorem rankLift_commutes {a : I → AFTraceKernel.Group H} {u : AFTraceKernel.Group H}
    (S : SimultaneousRanks a u e) (v : I → ℤ) :
    S.rank (∑ i, v i • (fun j => (S.column i j : ℤ))) = ∑ i, v i • a i := by
  simp only [map_sum, map_zsmul, S.image]

/-- Direct interface to occurrence in the strict trace group: positivity and
the scale equation supply one tuple, and a joint finite presentation for that
tuple is what is needed to lift it. Here the presentation is a hypothesis,
not a conclusion about arbitrary finite subsets of an AF limit. -/
theorem lift_occurs {u : AFTraceKernel.Group H} {r : I → ℚ}
    (h : FiniteTraceProfile.Occurs d r u)
    (joint : ∀ a : I → AFTraceKernel.Group H,
      (∀ i, Pos (a i) ∧ a i ≠ 0 ∧ traceQ (a i) = r i) →
      (∑ i, d i • a i) = u → Nonempty (SimultaneousRanks a u e)) :
    ∃ (a : I → AFTraceKernel.Group H) (S : SimultaneousRanks a u e)
      (F : Stage d →⋆ₐ[ℂ] Stage e), Function.Injective F ∧
        ∀ x, weightedTrace (rankWeights S.rank) (F x) = weightedTrace r x := by
  obtain ⟨a, ha, hs⟩ := h
  obtain ⟨S⟩ := joint a ha hs
  obtain ⟨F, hF, ht⟩ := lift_profile d e S r ha hs
  exact ⟨a, S, F, hF, ht⟩

end Profile
end FiniteRankLift
end AFPrimeObstruction
#print axioms AFPrimeObstruction.FiniteRankLift.blockLift_injective
#print axioms AFPrimeObstruction.FiniteRankLift.blockLift_trace_row
#print axioms AFPrimeObstruction.FiniteRankLift.blockLift_weightedTrace
#print axioms AFPrimeObstruction.FiniteRankLift.rank_trace_formula
#print axioms AFPrimeObstruction.FiniteRankLift.rows_of_rankPresentation
#print axioms AFPrimeObstruction.FiniteRankLift.weights_of_rankPresentation
#print axioms AFPrimeObstruction.FiniteRankLift.columns_of_rankPresentation
#print axioms AFPrimeObstruction.FiniteRankLift.lift_profile
#print axioms AFPrimeObstruction.FiniteRankLift.rankLift_commutes
#print axioms AFPrimeObstruction.FiniteRankLift.lift_occurs
