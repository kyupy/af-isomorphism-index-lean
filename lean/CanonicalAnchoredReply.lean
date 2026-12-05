import AnchoredRankDiagrams
import CommonStageExtension

/-!
# Implementing one compatible canonical rank reply

The target canonical quotient catches positivity, the unit, and all the
old finite rank relations together. The checked finite anchored move then
gives ambient norm and trace agreement and fixes every old element.
The target stage chain is given, including its genuine ambient embeddings
and its rank/trace compatibility; this does not realize a dimension group.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace AFContinuousGame
namespace CanonicalRankGame

open AFPrimeObstruction.FiniteStageExtraction AFBratteli
open AFFiniteConjugacy (matrixUnit)
open AFFiniteMove

section Reply

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
variable {K O : Type} [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O]
variable {J : ℕ → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
variable (R : RankSystem J) (t : RankLimit R →+ ℚ)
variable {d : K → ℕ} {old : O → ℕ} {r : ℕ}

/-- Integrate canonical quotient exactification with the checked finite
inner correction. The new common source is the entire played stage
`Stage d`; the other placement is in a sufficiently late target stage.
Both old ambient maps and the prescribed new quotient labels are retained. -/
theorem implement_anchored_reply
    (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ)
    (cycA : AFTracialStage.Cyclic τA) (cycB : AFTracialStage.Cyclic τB)
    (α : Stage d →⋆ₐ[ℂ] A) (β : ∀ j, Stage (R.dim j) →⋆ₐ[ℂ] B)
    (hα : Function.Injective α) (hβ : ∀ j, Function.Injective (β j))
    (step : ∀ {j}, r ≤ j → Stage (R.dim r) →⋆ₐ[ℂ] Stage (R.dim j))
    (coh : ∀ (j) (h : r ≤ j), (β j).comp (step h) = β r)
    (oldA : Stage old →⋆ₐ[ℂ] Stage d) (oldB : Stage old →⋆ₐ[ℂ] Stage (R.dim r))
    (p : ∀ i, Fin (old i)) (pA : ∀ i, Fin (d i)) (pB : ∀ j k, Fin (R.dim j k))
    (m : Matrix K O ℕ) (hm : MatchesMultiplicity oldA p m)
    (anchor : O → Rank J r)
    (transition : ∀ j (h : r ≤ j) i k,
      ((step h) (oldB (matrixUnit i (p i) (p i))) k).trace =
        (R.move h (anchor i) k : ℂ))
    (a : K → RankLimit R)
    (hpos : ∀ i, LimitCone R (a i)) (hne : ∀ i, a i ≠ 0)
    (hsum : (∑ i, d i • a i) = rankUnit R)
    (hanchor : ∀ k, (∑ i, (m i k : ℤ) • a i) = rankLeg R r (anchor k))
    (trA : ∀ i, τA (α (matrixUnit i (pA i) (pA i))) = (t (a i) : ℂ))
    (trB : ∀ j k, τB (β j (matrixUnit k (pB j k) (pB j k))) =
      (quotientWeights R t j k : ℂ))
    (floor : ℕ) :
    ∃ n, floor ≤ n ∧ r ≤ n ∧ ∃ v : K → Dim J n,
      (∀ i, rankLeg R n (castRank (v i)) = a i) ∧
      ∃ Q : CommonStageExtension (S := Stage d) (α.comp oldA) ((β r).comp oldB) τA τB,
        Q.intoA = α ∧ ∃ φ : Stage d →⋆ₐ[ℂ] Stage (R.dim n),
          Q.intoB = (β n).comp φ ∧ MatchesMultiplicity φ pA (fun j i => v i j) := by
  obtain ⟨n, hn, hr, v, hv, hdim, hw, ha⟩ := anchored_profile_caught R t
    (max floor r) d a hpos hsum (fun k i => (m i k : ℤ)) (fun _ => r) anchor hanchor
  have hrn : r ≤ n := (le_max_right _ _).trans hn
  let N : Matrix (J n) K ℕ := fun j i => v i j
  have hcover (i : K) : ∃ j, 0 < N j i := by
    by_contra! h
    have hv0 : castRank (v i) = 0 := by
      funext j
      have hz : v i j = 0 := Nat.eq_zero_of_le_zero (h j)
      simp [castRank, hz]
    exact hne i (by rw [← hv i, hv0, map_zero])
  have hmatch (i : O) (j : J n) :
      (((step hrn).comp oldB) (matrixUnit i (p i) (p i)) j).trace =
        ((N * m) j i : ℂ) := by
    rw [StarAlgHom.comp_apply, transition n hrn]
    have h := congrFun (ha i) j
    simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, castRank] at h
    rw [← h, Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hweights (i : K) :
      τA (α (matrixUnit i (pA i) (pA i))) =
        ∑ j, (N j i : ℂ) * τB (β n (matrixUnit j (pB n j) (pB n j))) := by
    rw [trA, ← hw i]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [trB, mul_comm]
  obtain ⟨Q, hQA, φ, hQB, hφ⟩ :=
    common_stage_extend_left τA τB cycA cycB α (β n) hα (hβ n)
      (StarAlgEquiv.refl ℂ (Stage old)) oldA ((step hrn).comp oldB) pA (pB n)
      p m (show UnitalDims d (R.dim n) N from funext hdim) hcover hm hmatch hweights
  let Q' : CommonStageExtension (S := Stage d) (α.comp oldA) ((β r).comp oldB) τA τB :=
    { extend := Q.extend
      intoA := Q.intoA
      intoB := Q.intoB
      overA := Q.overA
      overB := fun z => by
        rw [Q.overB z]
        change (β n) (step hrn (oldB z)) = (β r) (oldB z)
        exact DFunLike.congr_fun (coh n hrn) (oldB z)
      isoA := Q.isoA
      isoB := Q.isoB
      trace_eq := Q.trace_eq }
  exact ⟨n, (le_max_left _ _).trans hn, hrn, v, hv, Q', hQA, φ, hQB, hφ⟩

end Reply
end CanonicalRankGame
end AFContinuousGame

#print axioms AFContinuousGame.CanonicalRankGame.implement_anchored_reply
