import CanonicalPlayedStages

/-! Canonical positive profiles supply initial placements, so the group
strategy and two actual matrix presentations suffice for tracial theory. -/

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

namespace MatrixChainRealization

variable (L : MatrixChainRealization RA CA tA τA)

/-- An actual finite image's ambient rank-one trace evaluates its
canonical rank class. This does not choose a trace norm on the algebra. -/
theorem trace_of_actual_column {O : Type} [Fintype O] [DecidableEq O] {d : O → ℕ}
    {i : ℕ} (f : Stage d →⋆ₐ[ℂ] Stage (RA.dim i))
    (p : ∀ k, Fin (d k)) (k : O) :
    τA (L.leg i (f (matrixUnit k (p k) (p k)))) =
      (tA (rankLeg RA i (castRank (fun l => actualMult f p l k))) : ℂ) := by
  have h := AFTracialStage.cyclic_stage_apply (N := fun k => Fin (RA.dim i k))
    (τA.comp (L.leg i).toAlgHom.toLinearMap)
    (AFTracialStage.cyclic_comp τA L.cyclic (L.leg i).toAlgHom)
    (L.point i) (f (matrixUnit k (p k) (p k)))
  change τA (L.leg i (f (matrixUnit k (p k) (p k)))) =
    ∑ l, (f (matrixUnit k (p k) (p k)) l).trace *
      τA (L.leg i (matrixUnit l (L.point i l) (L.point i l))) at h
  rw [h, quotient_weight_formula]
  simp only [L.trace_leg, castRank, Int.cast_natCast,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, mul_comm]
  exact Finset.sum_congr rfl (fun l _ => congrArg _ (matches_actualMult f p k l))

omit [∀ i, DecidableEq (I i)] in
/-- Every finite positive nonzero profile of the correct unit class
lifts to an actual injective finite stage map with the given rank classes. -/
theorem realize_columns {O : Type} [Fintype O] [DecidableEq O] {d : O → ℕ}
    (p : ∀ k, Fin (d k)) (a : O → RankLimit RA)
    (hp : ∀ k, LimitCone RA (a k) ∧ a k ≠ 0)
    (hu : (∑ k, d k • a k) = rankUnit RA) :
    ∃ i, ∃ f : Stage d →⋆ₐ[ℂ] Stage (RA.dim i), Function.Injective f ∧
      ∀ k, rankLeg RA i (castRank (fun l => actualMult f p l k)) = a k := by
  obtain ⟨i, _, v, hv, hdim⟩ := finite_common_stage RA (canonicalLimit RA) 0 d a
    (fun k => (hp k).1) hu
  let m : Matrix (I i) O ℕ := fun l k => v k l
  have hm : UnitalDims d (RA.dim i) m := funext hdim
  have covers (k : O) : ∃ l, 0 < m l k := by
    by_contra! hh
    have hz : castRank (v k) = 0 := by
      funext l
      have he : v k l = 0 := Nat.eq_zero_of_le_zero (hh l)
      simp [castRank, he]
    have he := hv k
    change rankLeg RA i (castRank (v k)) = a k at he
    rw [hz, map_zero] at he
    exact (hp k).2 he.symm
  let f := lift hm
  have hf : MatchesMultiplicity f p m := fun k l => trace_rankOne_lift hm k (p k) l
  refine ⟨i, f, lift_injective hm covers, fun k => ?_⟩
  rw [actualMult_eq f p m hf]
  exact hv k

end MatrixChainRealization

/-- In actual presentations every valid canonical group position already
has an initial common matrix chart. No extra seed realization is assumed. -/
theorem MatrixPlacement.of_valid
    (L : MatrixChainRealization RA CA tA τA) (R : MatrixChainRealization RB CB tB τB)
    {p : Profile RA RB} (h : Valid RA RB tA tB p) :
    Nonempty (MatrixPlacement L R p) := by
  let point : ∀ k, Fin (p.dim k) := fun k => ⟨0, h.dim_pos k⟩
  obtain ⟨i, f, hf, hfa⟩ := MatrixChainRealization.realize_columns (RA := RA) point p.a h.positiveA h.scaleA
  obtain ⟨j, g, hg, hgb⟩ := MatrixChainRealization.realize_columns (RA := RB) point p.b h.positiveB h.scaleB
  have tr := (AFTracialStage.ambient_trace_eq_iff (N := fun k => Fin (p.dim k))
    ((L.leg i).comp f).toAlgHom ((R.leg j).comp g).toAlgHom τA τB L.cyclic R.cyclic point).2
  refine ⟨⟨i, j, f, g, point, hfa, hgb, ?_, ?_⟩⟩
  · intro z
    exact (NonUnitalStarAlgHom.norm_map ((L.leg i).comp f) ((L.injective i).comp hf) z).trans
      (NonUnitalStarAlgHom.norm_map ((R.leg j).comp g) ((R.injective j).comp hg) z).symm
  · apply tr
    intro k
    change τA (L.leg i (f (matrixUnit k (point k) (point k)))) =
      τB (R.leg j (g (matrixUnit k (point k) (point k))))
    rw [L.trace_of_actual_column f point, R.trace_of_actual_column g point, hfa, hgb, h.trace_eq]

/-- Canonical scaled ordered-group strategy plus actual coherent norm-dense
matrix presentations entails equal values for every finite tracial sentence.
Both initial placements and all subsequent anchored replies are constructed.
The presentation and its compatibility with the rank systems are inputs. -/
theorem Strategy.sentence_values_eq_of_canonical_matrix_strategies
    {τA : A →L[ℂ] ℂ} {τB : B →L[ℂ] ℂ}
    (S : Strategy RA RB tA tB)
    (L : MatrixChainRealization RA CA tA τA.toLinearMap)
    (R : MatrixChainRealization RB CB tB τB.toLinearMap)
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv := by
  apply S.sentence_values_eq_of_matrix_presentations L R _ φ
  intro k
  obtain ⟨p, hp⟩ := S.seed k
  exact ⟨p, hp, MatrixPlacement.of_valid L R (S.good hp)⟩

end
end AFContinuousGame.CanonicalRankGame

#print axioms AFContinuousGame.CanonicalRankGame.MatrixChainRealization.trace_of_actual_column
#print axioms AFContinuousGame.CanonicalRankGame.MatrixChainRealization.realize_columns
#print axioms AFContinuousGame.CanonicalRankGame.MatrixPlacement.of_valid
#print axioms AFContinuousGame.CanonicalRankGame.Strategy.sentence_values_eq_of_canonical_matrix_strategies
