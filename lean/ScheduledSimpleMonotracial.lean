import FiniteSpectralIdealIntersection

/-! The actual scheduled completions are simple as rings and have a unique tracial
state. The simplicity proof uses no ideal-quotient or classification theorem. -/
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace AFAlgebraicLimit.IdealIntersection
open AFPrimeObstruction.FiniteStageExtraction AFPrimeObstruction.ScaledRankBatch
open AFContinuousGame AFContinuousGame.CanonicalRankGame AFBratteli AFFiniteMove
open AFFiniteConjugacy (matrixUnit matrixUnit_sum_diag)

noncomputable section
variable {A : Type} [CStarAlgebra A]

section MatrixBlocks
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

omit [Fintype J] in
lemma ideal_contains_matrixUnit_of_entry (I : TwoSidedIdeal A) (f : Stage d →⋆ₐ[ℂ] A)
    (z : Stage d) (hz : f z ∈ I) (j : J) (a b : Fin (d j)) (hab : z j a b ≠ 0)
    (r s : Fin (d j)) : f (matrixUnit j r s) ∈ I := by
  have hm : matrixUnit j r a * z * matrixUnit j b s =
      (z j a b) • matrixUnit j r s := by
    funext l
    by_cases hl : l = j
    · subst l
      simp only [Pi.mul_apply, Pi.smul_apply, matrixUnit, Pi.single_eq_same,
        Matrix.single_mul_mul_single, one_mul, mul_one]
      ext x y
      by_cases hx : r = x <;> by_cases hy : s = y <;> simp [hx, hy]
    · simp [Pi.mul_apply, matrixUnit, Pi.single_eq_of_ne hl]
  have hf : f (matrixUnit j r a * z * matrixUnit j b s) ∈ I := by
    rw [map_mul, map_mul]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hz)
  rw [hm, map_smul] at hf
  have hs := I.mul_mem_left (algebraMap ℂ A (z j a b)⁻¹) _ hf
  rwa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hab, one_smul] at hs

omit [Fintype J] [DecidableEq J] in
private lemma exists_nonzero_entry (z : Stage d) (j : J) (hz : z j ≠ 0) :
    ∃ a b, z j a b ≠ 0 := by
  by_contra! h
  exact hz (by ext a b; exact h a b)

end MatrixBlocks

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {R : RankSystem J} {CA : TracialStageChain A} {τ : A →ₗ[ℂ] ℂ} {H : Type} [AddCommGroup H]
  (E : QuotientIdentification R H) (L : MatrixChainRealization R CA E.trace τ)

include E L in
/-- If the stage rank presentation has the prescribed strict order and its
canonical cone, then there are no proper nonzero algebraic two-sided ideals;
in particular there are no such closed ideals. -/
theorem matrix_chain_ideals_trivial (I : TwoSidedIdeal A) : I = ⊥ ∨ I = ⊤ := by
  classical
  by_cases hzero : I = ⊥
  · exact Or.inl hzero
  right
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! hn
    apply hzero
    exact le_antisymm (fun z hz => (TwoSidedIdeal.mem_bot (x := z)).mpr (hn z hz)) bot_le
  have hd : Dense (⋃ i, Set.range (L.leg i)) := by
    have he (i : ℕ) : Set.range (L.leg i) = (CA.obj i : Set A) := by
      change ((L.leg i).range : Set A) = _
      rw [L.onto i]
    simp only [he]
    exact CA.dense
  obtain ⟨i, z, -, hzn, hz⟩ := exists_projection_in_ideal L.leg
    (fun i => NonUnitalStarAlgHom.isometry (L.leg i) (L.injective i)) hd
    (fun _ => matrixProduct_finite_spectrum) I hx hxn
  obtain ⟨k, hzk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! hh
    exact hzn (funext hh)
  obtain ⟨a, b, hab⟩ := exists_nonzero_entry z k hzk
  let e : Stage (R.dim i) := matrixUnit (N := fun l => Fin (R.dim i l)) k (L.point i k) (L.point i k)
  have he : L.leg i e ∈ I := ideal_contains_matrixUnit_of_entry I _ z hz k a b hab _ _
  obtain ⟨j, h, hfull⟩ := eventual_positive_column E L i k
  let v := L.transition h e
  have hvI : L.leg j v ∈ I := by
    change L.leg j (L.transition h e) ∈ I
    exact (DFunLike.congr_fun (L.coherent h) e).symm ▸ he
  have hall (l : J j) (r s : Fin (R.dim j l)) : L.leg j (matrixUnit l r s) ∈ I := by
    have hv : v l ≠ 0 := by
      intro hv
      have ht := matches_actualMult (L.transition h) (L.point i) k l
      change (v l).trace = (actualMult (L.transition h) (L.point i) l k : ℂ) at ht
      rw [hv, Matrix.trace_zero] at ht
      have hn : actualMult (L.transition h) (L.point i) l k = 0 := by exact_mod_cast ht.symm
      exact (hfull l).ne' hn
    obtain ⟨a, b, hb⟩ := exists_nonzero_entry v l hv
    exact ideal_contains_matrixUnit_of_entry I _ v hvI l a b hb r s
  apply I.eq_top
  rw [← map_one (L.leg j), ← matrixUnit_sum_diag (N := fun l => Fin (R.dim j l)), map_sum]
  exact sum_mem (fun s _ => hall s.1 s.2 s.2)

end
end AFAlgebraicLimit.IdealIntersection

namespace AFScheduledMatrix
open AFAlgebraicLimit AFAlgebraicLimit.IdealIntersection
noncomputable section

variable (α : Type) [Preorder α] [DecidableLT α] [Encodable α] [DecidableEq α] (p : ℕ → ℕ)

theorem computedAFTrace_one : computedAFTrace α p 1 = 1 :=
  IsometricSequence.normalizedCompletedTrace_one (computedIdentification α p).trace
    (isometricSequence (computedChain α p)) (stagePoint (computedChain α p))
    (analytic_rank_law (computedChain α p)) (computedTrace_positive α p) (computedTrace_unit α p)

theorem computedAFTrace_positive (x : ComputedAF α p) : 0 ≤ computedAFTrace α p (star x * x) :=
  IsometricSequence.normalizedCompletedTrace_star_mul_self_nonneg (computedIdentification α p).trace
    (isometricSequence (computedChain α p)) (stagePoint (computedChain α p))
    (analytic_rank_law (computedChain α p)) (computedTrace_positive α p) (computedTrace_unit α p) x

theorem computedAF_unique_tracial_state :
    ∃! σ : ComputedAF α p →L[ℂ] ℂ, AFTracialStage.Cyclic σ.toLinearMap ∧
      (∀ x, 0 ≤ σ (star x * x)) ∧ σ 1 = 1 := by
  exact ⟨computedAFTrace α p, ⟨(computedAFPresentation α p).cyclic,
    computedAFTrace_positive α p, computedAFTrace_one α p⟩,
    fun σ h => computedAF_trace_unique α p σ h.1 h.2.1 h.2.2⟩

theorem computedAF_isSimpleRing : IsSimpleRing (ComputedAF α p) := by
  have hne : (1 : ComputedAF α p) ≠ 0 := by
    intro h
    have ht := computedAFTrace_one α p
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  let : Nontrivial (ComputedAF α p) := ⟨⟨1, 0, hne⟩⟩
  exact IsSimpleRing.of_eq_bot_or_eq_top
    (matrix_chain_ideals_trivial (computedIdentification α p) (computedAFPresentation α p))

end
end AFScheduledMatrix

#print axioms AFAlgebraicLimit.IdealIntersection.matrix_chain_ideals_trivial
#print axioms AFScheduledMatrix.computedAF_unique_tracial_state
#print axioms AFScheduledMatrix.computedAF_isSimpleRing
