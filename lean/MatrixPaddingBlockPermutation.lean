import MatrixPaddingCoherence

/-! Direct sums commute with zero padding up to an explicit permutation unitary. -/
namespace AFAlgebraicLimit.Amplification

noncomputable section
variable {A : Type*} [CStarAlgebra A]
variable {ι κ ρ μ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]

omit [Fintype μ] in
theorem reindex_trans (e : ι ≃ κ) (f : κ ≃ ρ) (x : CStarMatrix ι ι A) :
    CStarMatrix.reindexₐ ℂ A (e.trans f) x =
      CStarMatrix.reindexₐ ℂ A f (CStarMatrix.reindexₐ ℂ A e x) := rfl

theorem reindex_sumBlocks (e : ι ≃ ρ) (f : κ ≃ μ)
    (x : CStarMatrix ι ι A) (y : CStarMatrix κ κ A) :
    CStarMatrix.reindexₐ ℂ A (Equiv.sumCongr e f) (sumBlocks x y) =
      sumBlocks (CStarMatrix.reindexₐ ℂ A e x) (CStarMatrix.reindexₐ ℂ A f y) := by
  ext (i | i) (j | j) <;> rfl

theorem reindex_swap_inner_blocks (x : CStarMatrix ι ι A) (y : CStarMatrix κ κ A)
    (z : CStarMatrix ρ ρ A) (w : CStarMatrix μ μ A) :
    CStarMatrix.reindexₐ ℂ A (Equiv.sumSumSumComm ι κ ρ μ)
      (sumBlocks (sumBlocks x y) (sumBlocks z w)) =
        sumBlocks (sumBlocks x z) (sumBlocks y w) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

theorem padTo_eq_reindex {m k : ℕ} (h : m ≤ k) (x : FinMatrix A m) :
    padTo h x = CStarMatrix.reindexₐ ℂ A (paddedIndex h) (sumBlocks x (0 : FinMatrix A (k-m))) := rfl

/-- From order (x, its padding, y, its padding) to order
(x, y, first padding, second padding), at the same total matrix size. -/
def blockPaddingPermutation {m n k l : ℕ} (hm : m ≤ k) (hn : n ≤ l) : Equiv.Perm (Fin (k+l)) :=
  let E := (Equiv.sumCongr (paddedIndex hm) (paddedIndex hn)).trans finSumFinEquiv
  let F := (Equiv.sumSumSumComm (Fin m) (Fin (k-m)) (Fin n) (Fin (l-n))).trans
    ((Equiv.sumCongr finSumFinEquiv (finSumFinEquiv.trans (finCongr (by omega)))).trans
      (paddedIndex (Nat.add_le_add hm hn)))
  E.symm.trans F

theorem reindex_blockAdd_padTo {m n k l : ℕ} (hm : m ≤ k) (hn : n ≤ l)
    (x : FinMatrix A m) (y : FinMatrix A n) :
    CStarMatrix.reindexₐ ℂ A (blockPaddingPermutation hm hn) (blockAdd (padTo hm x) (padTo hn y)) =
      padTo (Nat.add_le_add hm hn) (blockAdd x y) := by
  let Z := sumBlocks (sumBlocks x (0 : FinMatrix A (k-m))) (sumBlocks y (0 : FinMatrix A (l-n)))
  let E := (Equiv.sumCongr (paddedIndex hm) (paddedIndex hn)).trans finSumFinEquiv
  let F := (Equiv.sumSumSumComm (Fin m) (Fin (k-m)) (Fin n) (Fin (l-n))).trans
    ((Equiv.sumCongr finSumFinEquiv (finSumFinEquiv.trans (finCongr (by omega)))).trans
      (paddedIndex (Nat.add_le_add hm hn)))
  have he : CStarMatrix.reindexₐ ℂ A E Z = blockAdd (padTo hm x) (padTo hn y) := by
    simp only [E, Z, reindex_trans, reindex_sumBlocks, padTo_eq_reindex, blockAdd]
  have hf : CStarMatrix.reindexₐ ℂ A F Z = padTo (Nat.add_le_add hm hn) (blockAdd x y) := by
    simp only [F, Z, reindex_trans, reindex_swap_inner_blocks, reindex_sumBlocks,
      padTo_eq_reindex, blockAdd, sumBlocks_zero, map_zero]
  rw [← he, ← hf]
  change CStarMatrix.reindexₐ ℂ A (E.symm.trans F) (CStarMatrix.reindexₐ ℂ A E Z) = _
  rw [← reindex_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-- Stable block addition is canonical up to a concrete permutation unitary. -/
theorem padTo_blockAdd_unitary {m n k l : ℕ} (hm : m ≤ k) (hn : n ≤ l)
    (x : FinMatrix A m) (y : FinMatrix A n) :
    ∃ u : FinMatrix A (k+l), star u*u = 1 ∧ u*star u = 1 ∧
      u * blockAdd (padTo hm x) (padTo hn y) * star u =
        padTo (Nat.add_le_add hm hn) (blockAdd x y) := by
  let e := blockPaddingPermutation hm hn
  refine ⟨indexUnitary e, indexUnitary_star_mul e, indexUnitary_mul_star e, ?_⟩
  rw [reindex_unitary_conjugacy]
  exact reindex_blockAdd_padTo hm hn x y

end
end AFAlgebraicLimit.Amplification

#print axioms AFAlgebraicLimit.Amplification.padTo_blockAdd_unitary
