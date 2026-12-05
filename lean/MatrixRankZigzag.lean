import CofinalRankZigzag
import CanonicalRankCharts
import ZigzagExactification

/-! Exact finite matrix intertwining for given presentations. -/
open scoped BigOperators
open Matrix

namespace AFPrimeObstruction.QuotientRankIntertwining
noncomputable section

open FiniteStageExtraction AFBratteli AFFiniteMove AFContinuousGame AFContinuousGame.CanonicalRankGame
open AFFiniteConjugacy (matrixUnit product_repr_conjugates_of_trace)
open AFFiniteConjugacy.Exactification

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
variable {RA : RankSystem I} {RB : RankSystem J}
variable {E : ConeUnitIso RA RB} {i j k : ℕ}
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
variable {CA : TracialStageChain A} {CB : TracialStageChain B}
variable {tA : RankLimit RA →+ ℚ} {tB : RankLimit RB →+ ℚ}
variable {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}
variable (L : MatrixChainRealization RA CA tA τA) (R : MatrixChainRealization RB CB tB τB)

def Leg.matrixMap (F : Leg RA RB E i j) :
    Stage (RA.dim i) →⋆ₐ[ℂ] Stage (RB.dim j) :=
  AFBratteli.lift (funext F.dim_eq)

omit [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] in
theorem Leg.matrix_multiplicity (F : Leg RA RB E i j) (p : ∀ a, Fin (RA.dim i a)) :
    MatchesMultiplicity F.matrixMap p (fun b a => F.col a b) :=
  fun a b => trace_rankOne_lift (funext F.dim_eq) a (p a) b

/-- Exact rank equations are the block-trace equalities required by finite
unitary conjugacy, using the supplied transition rank laws. -/
theorem composite_block_trace (q : ∀ b, Fin (RB.dim j b)) (F : Leg RA RB E i j) (G : Leg RB RA E.symm j k)
    (h : i ≤ k) (eqRank : G.hom.comp F.hom = RA.move h) (a : I i) (b : I k) :
    (G.matrixMap (F.matrixMap (matrixUnit a (L.point i a) (L.point i a))) b).trace =
    (L.transition h (matrixUnit a (L.point i a) (L.point i a)) b).trace := by
  have hm := matchesMultiplicity_comp F.matrixMap G.matrixMap (L.point i) q
    (fun b a => F.col a b : Matrix (J j) (I i) ℕ) (fun b a => G.col a b : Matrix (I k) (J j) ℕ)
    (F.matrix_multiplicity _) (G.matrix_multiplicity _) a b
  simp only [StarAlgHom.comp_apply] at hm
  rw [hm]
  have he := congrFun (DFunLike.congr_fun eqRank (Pi.single a 1)) b
  change G.hom (F.hom (Pi.single a 1)) b = _ at he
  rw [F.on_basis, L.rank_transition h a] at he
  change (∑ u, (castRank (F.col a) u) • castRank (G.col u)) b = _ at he
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, castRank] at he
  change ((∑ u, G.col u b * F.col a u : ℕ) : ℂ) = _
  rw [matches_actualMult (L.transition h) (L.point i) a b]
  push_cast
  have hh : (∑ u, (F.col a u : ℤ) * (G.col u b : ℤ)) =
      (actualMult (L.transition h) (L.point i) b a : ℤ) := he
  exact_mod_cast (show (∑ u, (↑(G.col u b) : ℤ) * (↑(F.col a u) : ℤ)) =
      ↑(actualMult (L.transition h) (L.point i) b a) from by
    rw [← hh]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

/-- Transfer any rational quotient trace equality to the full complex
traces on the actual finite-stage map. -/
theorem matrix_leg_trace (F : Leg RA RB E i j)
    (htrace : ∀ x, tB (E.equiv x) = tA x) (x : Stage (RA.dim i)) :
    τB (R.leg j (F.matrixMap x)) = τA (L.leg i x) := by
  let tb' := τB.comp ((R.leg j).comp F.matrixMap).toAlgHom.toLinearMap
  let ta' := τA.comp (L.leg i).toAlgHom.toLinearMap
  have hcycb := AFTracialStage.cyclic_comp τB R.cyclic ((R.leg j).comp F.matrixMap).toAlgHom
  have hcyca := AFTracialStage.cyclic_comp τA L.cyclic (L.leg i).toAlgHom
  change tb' x = ta' x
  rw [AFTracialStage.cyclic_stage_apply tb' hcycb (L.point i),
    AFTracialStage.cyclic_stage_apply ta' hcyca (L.point i)]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change τB (R.leg j (F.matrixMap (matrixUnit a (L.point i a) (L.point i a)))) =
    τA (L.leg i (matrixUnit a (L.point i a) (L.point i a)))
  let tj' := τB.comp (R.leg j).toAlgHom.toLinearMap
  change tj' (F.matrixMap (matrixUnit a (L.point i a) (L.point i a))) = _
  rw [AFTracialStage.cyclic_stage_apply tj'
    (AFTracialStage.cyclic_comp τB R.cyclic (R.leg j).toAlgHom) (R.point j), L.trace_leg]
  change (∑ b, (F.matrixMap (matrixUnit a (L.point i a) (L.point i a)) b).trace *
    τB (R.leg j (matrixUnit b (R.point j b) (R.point j b)))) = _
  have hw (b : J j) :
      (F.matrixMap (matrixUnit a (L.point i a) (L.point i a)) b).trace =
        (F.col a b : ℂ) := F.matrix_multiplicity (L.point i) a b
  simp only [hw]
  simp only [R.trace_leg]
  have he := quotient_weight_formula RB tB j (castRank (F.col a))
  rw [F.label a, htrace] at he
  simpa only [castRank, Int.cast_natCast, mul_comm, quotientWeights, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_natCast] using
    congrArg (fun r : ℚ => (r : ℂ)) he.symm

private theorem cancel_middle {X Y W : Type}
    [Ring X] [Ring Y] [Ring W] [StarRing X] [StarRing Y] [StarRing W]
    [Algebra ℂ X] [Algebra ℂ Y] [Algebra ℂ W]
    (f : X →⋆ₐ[ℂ] Y) (g : Y →⋆ₐ[ℂ] W) (u : unitary Y) (v : unitary W) :
    (postConj (v * imageUnitary g (star u)) g).comp (postConj u f) =
      (postConj v g).comp f := by
  apply StarAlgHom.ext
  intro x
  change Unitary.conjStarAlgAut ℂ W (v * imageUnitary g (star u))
      (g (Unitary.conjStarAlgAut ℂ Y u (f x))) = Unitary.conjStarAlgAut ℂ W v (g (f x))
  rw [Unitary.conjStarAlgAut_mul_apply, map_conj_apply, ← Unitary.conjStarAlgAut_symm,
    StarAlgEquiv.symm_apply_apply]

variable (Z : CofinalZigzag E)

theorem CofinalZigzag.leftStep (n : ℕ) : Z.left n ≤ Z.left (n + 1) :=
  (Z.left_strict (Nat.lt_succ_self n)).le

theorem CofinalZigzag.rightStep (n : ℕ) : Z.right n ≤ Z.right (n + 1) :=
  (Z.right_strict (Nat.lt_succ_self n)).le

/-- An actual matrix zigzag with both exact identities and the chosen
rational trace preserved on the forward legs. -/
structure MatrixIntertwining (Z : CofinalZigzag E)
    (L : MatrixChainRealization RA CA tA τA) (R : MatrixChainRealization RB CB tB τB) where
  f : ∀ n, Stage (RA.dim (Z.left n)) →⋆ₐ[ℂ] Stage (RB.dim (Z.right n))
  g : ∀ n, Stage (RB.dim (Z.right n)) →⋆ₐ[ℂ] Stage (RA.dim (Z.left (n + 1)))
  exactLeft : ∀ n, (g n).comp (f n) = L.transition (Z.leftStep n)
  exactRight : ∀ n, (f (n+1)).comp (g n) = R.transition (Z.rightStep n)
  traceForward : ∀ n x, τB (R.leg (Z.right n) (f n x)) = τA (L.leg (Z.left n) x)

private def forwardCorrection
    (v : ∀ n, unitary (Stage (RA.dim (Z.left (n + 1)))))
    (w : ∀ n, unitary (Stage (RB.dim (Z.right (n + 1))))) :
    ∀ n, unitary (Stage (RB.dim (Z.right n)))
  | 0 => 1
  | n+1 => w n * imageUnitary (Z.forward (n+1)).matrixMap
    (star (v n * imageUnitary (Z.backward n).matrixMap (star (forwardCorrection v w n))))

/-- The rank zigzag can be lifted and simultaneously exactified for all
adjacent pairs. Earlier corrections are transported before later ones
are applied. -/
theorem CofinalZigzag.matrixIntertwining (htrace : ∀ x, tB (E.equiv x) = tA x) :
    Nonempty (MatrixIntertwining Z L R) := by
  have hl (n : ℕ) := product_repr_conjugates_of_trace
    ((Z.backward n).matrixMap.comp (Z.forward n).matrixMap) (L.transition (Z.leftStep n))
    (L.point (Z.left n))
    (composite_block_trace L (R.point (Z.right n)) (Z.forward n) (Z.backward n)
      (Z.leftStep n) (Z.left_pair n))
  have hr (n : ℕ) := product_repr_conjugates_of_trace
    ((Z.forward (n+1)).matrixMap.comp (Z.backward n).matrixMap) (R.transition (Z.rightStep n))
    (R.point (Z.right n))
    (composite_block_trace R (L.point (Z.left (n+1))) (Z.backward n) (Z.forward (n+1))
      (Z.rightStep n) (Z.right_pair n))
  choose v hv using hl
  choose w hw using hr
  let u := forwardCorrection Z v w
  let z (n : ℕ) := v n * imageUnitary (Z.backward n).matrixMap (star (u n))
  refine ⟨⟨fun n => postConj (u n) (Z.forward n).matrixMap,
    fun n => postConj (z n) (Z.backward n).matrixMap, ?_, ?_, ?_⟩⟩
  · intro n
    rw [show z n = v n * imageUnitary (Z.backward n).matrixMap (star (u n)) from rfl,
      cancel_middle]
    exact StarAlgHom.ext (hv n)
  · intro n
    rw [show u (n+1) = w n * imageUnitary (Z.forward (n+1)).matrixMap (star (z n)) from rfl,
      cancel_middle]
    exact StarAlgHom.ext (hw n)
  · intro n x
    have he : τB (R.leg (Z.right n) (postConj (u n) (Z.forward n).matrixMap x)) =
        τB (R.leg (Z.right n) ((Z.forward n).matrixMap x)) := by
      let t := τB.comp (R.leg (Z.right n)).toAlgHom.toLinearMap
      have tc := AFTracialStage.cyclic_comp τB R.cyclic (R.leg (Z.right n)).toAlgHom
      change t (postConj (u n) (Z.forward n).matrixMap x) = t ((Z.forward n).matrixMap x)
      change AFTracialStage.Cyclic t at tc
      rw [postConj_apply, tc, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    exact he.trans (matrix_leg_trace L R (Z.forward n) htrace x)

end
end AFPrimeObstruction.QuotientRankIntertwining

#print axioms AFPrimeObstruction.QuotientRankIntertwining.composite_block_trace
#print axioms AFPrimeObstruction.QuotientRankIntertwining.matrix_leg_trace

#print axioms AFPrimeObstruction.QuotientRankIntertwining.CofinalZigzag.matrixIntertwining
