import ScheduledAFCompletion

/-! A nonzero positive rank class is an order unit in the strict trace
group. The canonical quotient makes this an eventual all-block mixing
statement for each concrete finite-stage rank-one generator. -/

open scoped BigOperators Matrix.Norms.L2Operator

namespace AFAlgebraicLimit

open AFPrimeObstruction.FiniteStageExtraction AFPrimeObstruction.ScaledRankBatch
open AFContinuousGame AFContinuousGame.CanonicalRankGame AFTraceKernel

noncomputable section

variable {A : Type} [CStarAlgebra A]
  {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {R : RankSystem I} {CA : TracialStageChain A} {τ : A →ₗ[ℂ] ℂ}
  {H : Type} [AddCommGroup H]
  (E : QuotientIdentification R H) (L : MatrixChainRealization R CA E.trace τ)

omit [∀ n, Fintype (I n)] in
private theorem rank_basis_eq (i : ℕ) (k : I i) :
    blockClass R i k = rankLeg R i (Pi.single k 1) := by
  unfold blockClass
  apply congrArg (rankLeg R i)
  funext l
  by_cases hl : l = k <;> simp [hl]

omit [∀ n, Fintype (I n)] in
private theorem rank_basis_in_cone (i : ℕ) (k : I i) : LimitCone R (blockClass R i k) := by
  refine ⟨i, (Pi.single k 1 : Dim I i), ?_⟩
  change rankLeg R i (castRank (Pi.single k 1 : Dim I i)) = blockClass R i k
  rw [rank_basis_eq]
  apply congrArg (rankLeg R i)
  funext l
  by_cases hl : l = k <;> simp [castRank, hl]

omit [∀ n, Fintype (I n)] in
/-- Every finite-stage source block eventually reaches every block of a
single later stage. This is the standard Bratteli mixing implication of
a simple scaled ordered rank group, stated directly for actual maps. -/
theorem eventual_positive_column (i : ℕ) (k : I i) :
    ∃ j : ℕ, ∃ h : i ≤ j,
      ∀ l, 0 < actualMult (L.transition h) (L.point i) l k := by
  let x := blockClass R i k
  have hp : Pos (E.equiv x) := (E.cone_iff _).mp (rank_basis_in_cone i k)
  have hn : E.equiv x ≠ 0 := by
    intro h
    have hx : x = 0 := E.equiv.injective (h.trans (map_zero _).symm)
    exact AFPrimeObstruction.PaddedMatrixTheory.presentation_block_survives L i k hx
  obtain ⟨m, _, hm⟩ := positive_order_unit (E.equiv x) hp hn (unit : AFTraceKernel.Group H)
  have hcone : LimitCone R (m • x - rankUnit R) := by
    apply (E.cone_iff _).mpr
    rw [map_sub, map_nsmul, E.unit_eq, cone]
    rcases hm with hm | hm
    · exact Or.inl (sub_eq_zero.mpr hm.symm)
    · exact Or.inr (by rw [map_sub]; exact sub_pos.mpr hm)
  obtain ⟨r, w, hw⟩ := hcone
  change rankLeg R r (castRank w) = m • x - rankUnit R at hw
  have he : rankLeg R i (m • Pi.single k 1 - castRank (R.dim i)) =
      rankLeg R r (castRank w) := by
    rw [hw, map_sub, map_nsmul, rankLeg_dim, ← rank_basis_eq]
  obtain ⟨j, hij, hrj, hj⟩ :=
    (rankLeg_eq_iff_eventual_between R _ _).mp he
  refine ⟨j, hij, fun l => ?_⟩
  by_contra! hz
  have hz' : actualMult (L.transition hij) (L.point i) l k = 0 := Nat.eq_zero_of_le_zero hz
  have hnonneg : 0 ≤ R.move hrj (castRank w) l :=
    R.move_nonneg hrj (fun a => Int.natCast_nonneg (w a)) l
  have hdim : (0 : ℤ) < R.dim j l := by
    exact_mod_cast AFPrimeObstruction.PaddedMatrixTheory.presentation_dim_pos L j l
  rw [map_sub, map_nsmul, R.move_dim, L.rank_transition] at hj
  have h := congrFun hj l
  change (m : ℤ) * (actualMult (L.transition hij) (L.point i) l k : ℤ) -
    (R.dim j l : ℤ) = R.move hrj (castRank w) l at h
  rw [hz'] at h
  omega

end
end AFAlgebraicLimit

#print axioms AFAlgebraicLimit.eventual_positive_column
