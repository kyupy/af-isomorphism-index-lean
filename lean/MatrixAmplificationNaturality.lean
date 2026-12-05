import CompletedMatrixAmplification
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-! Naturality of finite C*-matrix amplification for blocks, corners, and isomorphisms. -/

namespace AFAlgebraicLimit.Amplification

noncomputable section
open scoped Matrix
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The two diagonal blocks with zero off-diagonal corners. -/
def sumBlocks (x : CStarMatrix ι ι A) (y : CStarMatrix κ κ A) :
    CStarMatrix (ι ⊕ κ) (ι ⊕ κ) A :=
  CStarMatrix.ofMatrix (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x) 0 0
    (CStarMatrix.ofMatrix.symm y))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumBlocks_zero : sumBlocks (0 : CStarMatrix ι ι A) (0 : CStarMatrix κ κ A) = 0 := by
  exact Matrix.fromBlocks_zero

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumBlocks_add (x x' : CStarMatrix ι ι A) (y y' : CStarMatrix κ κ A) :
    sumBlocks (x+x') (y+y') = sumBlocks x y + sumBlocks x' y' := by
  ext (i | i) (j | j) <;> simp [sumBlocks]

omit [DecidableEq ι] [DecidableEq κ] in
theorem sumBlocks_mul (x x' : CStarMatrix ι ι A) (y y' : CStarMatrix κ κ A) :
    sumBlocks (x*x') (y*y') = sumBlocks x y * sumBlocks x' y' := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x * CStarMatrix.ofMatrix.symm x') 0 0
    (CStarMatrix.ofMatrix.symm y * CStarMatrix.ofMatrix.symm y') =
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x) 0 0 (CStarMatrix.ofMatrix.symm y) *
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x') 0 0 (CStarMatrix.ofMatrix.symm y')
  rw [Matrix.fromBlocks_multiply]
  simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumBlocks_star (x : CStarMatrix ι ι A) (y : CStarMatrix κ κ A) :
    sumBlocks (star x) (star y) = star (sumBlocks x y) := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x)ᴴ 0 0 (CStarMatrix.ofMatrix.symm y)ᴴ =
    (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x) 0 0 (CStarMatrix.ofMatrix.symm y))ᴴ
  rw [Matrix.fromBlocks_conjTranspose]
  simp

theorem matrixMap_sumBlocks (φ : A →⋆ₐ[ℂ] B) (x : CStarMatrix ι ι A) (y : CStarMatrix κ κ A) :
    matrixMap (ι ⊕ κ) φ (sumBlocks x y) = sumBlocks (matrixMap ι φ x) (matrixMap κ φ y) := by
  ext (i | i) (j | j) <;> simp [sumBlocks]

theorem matrixMap_reindex (φ : A →⋆ₐ[ℂ] B) (e : ι ≃ κ) (x : CStarMatrix ι ι A) :
    matrixMap κ φ (CStarMatrix.reindexₐ ℂ A e x) =
      CStarMatrix.reindexₐ ℂ B e (matrixMap ι φ x) := by
  ext i j
  rfl

abbrev FinMatrix (A : Type*) (n : ℕ) := CStarMatrix (Fin n) (Fin n) A

/-- Ordinary size-adding direct sum, with the left block first. -/
def blockAdd {m n : ℕ} (x : FinMatrix A m) (y : FinMatrix A n) : FinMatrix A (m+n) :=
  CStarMatrix.reindexₐ ℂ A finSumFinEquiv (sumBlocks x y)

/-- The usual zero-corner padding into any larger matrix size. -/
def padTo {m k : ℕ} (h : m ≤ k) (x : FinMatrix A m) : FinMatrix A k :=
  CStarMatrix.reindexₐ ℂ A (finCongr (Nat.add_sub_of_le h)) (blockAdd x (0 : FinMatrix A (k-m)))

theorem matrixMap_blockAdd {m n : ℕ} (φ : A →⋆ₐ[ℂ] B) (x : FinMatrix A m) (y : FinMatrix A n) :
    matrixMap (Fin (m+n)) φ (blockAdd x y) =
      blockAdd (matrixMap (Fin m) φ x) (matrixMap (Fin n) φ y) := by
  simp only [blockAdd, matrixMap_reindex, matrixMap_sumBlocks]

theorem matrixMap_padTo {m k : ℕ} (h : m ≤ k) (φ : A →⋆ₐ[ℂ] B) (x : FinMatrix A m) :
    matrixMap (Fin k) φ (padTo h x) = padTo h (matrixMap (Fin m) φ x) := by
  simp [padTo, matrixMap_reindex, matrixMap_blockAdd]

theorem blockAdd_mul {m n : ℕ} (x x' : FinMatrix A m) (y y' : FinMatrix A n) :
    blockAdd (x*x') (y*y') = blockAdd x y * blockAdd x' y' := by
  simp only [blockAdd, sumBlocks_mul, map_mul]

theorem blockAdd_star {m n : ℕ} (x : FinMatrix A m) (y : FinMatrix A n) :
    blockAdd (star x) (star y) = star (blockAdd x y) := by
  simp only [blockAdd, sumBlocks_star, map_star]

theorem padTo_mul {m k : ℕ} (h : m ≤ k) (x y : FinMatrix A m) :
    padTo h (x*y) = padTo h x * padTo h y := by
  simp only [padTo, ← map_mul, ← blockAdd_mul, zero_mul]

theorem padTo_star {m k : ℕ} (h : m ≤ k) (x : FinMatrix A m) :
    padTo h (star x) = star (padTo h x) := by
  simp only [padTo, ← map_star, ← blockAdd_star, star_zero]

theorem projection_blockAdd {m n : ℕ} {p : FinMatrix A m} {q : FinMatrix A n}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : IsStarProjection (blockAdd p q) := by
  rw [isStarProjection_iff] at hp hq ⊢
  exact ⟨by rw [IsIdempotentElem, ← blockAdd_mul, hp.1.eq, hq.1.eq],
    by rw [isSelfAdjoint_iff, ← blockAdd_star, hp.2.star_eq, hq.2.star_eq]⟩

theorem projection_padTo {m k : ℕ} (h : m ≤ k) {p : FinMatrix A m}
    (hp : IsStarProjection p) : IsStarProjection (padTo h p) := by
  rw [isStarProjection_iff] at hp ⊢
  exact ⟨by rw [IsIdempotentElem, ← padTo_mul, hp.1.eq],
    by rw [isSelfAdjoint_iff, ← padTo_star, hp.2.star_eq]⟩

/-- A base C*-isomorphism induces an isomorphism at every finite matrix level. -/
def matrixIso (n : Type*) [Fintype n] [DecidableEq n] (e : A ≃⋆ₐ[ℂ] B) :
    CStarMatrix n n A ≃⋆ₐ[ℂ] CStarMatrix n n B :=
  StarAlgEquiv.ofBijective (matrixMap n e.toStarAlgHom) ⟨matrixMap_injective n e.injective,
    fun x => ⟨matrixMap n e.symm.toStarAlgHom x, by ext i j; exact e.apply_symm_apply (x i j)⟩⟩

@[simp] theorem matrixIso_apply (n : Type*) [Fintype n] [DecidableEq n] (e : A ≃⋆ₐ[ℂ] B)
    (x : CStarMatrix n n A) :
    matrixIso n e x = matrixMap n e.toStarAlgHom x := rfl

theorem matrixIso_blockAdd {m n : ℕ} (e : A ≃⋆ₐ[ℂ] B) (x : FinMatrix A m) (y : FinMatrix A n) :
    matrixIso (Fin (m+n)) e (blockAdd x y) =
      blockAdd (matrixIso (Fin m) e x) (matrixIso (Fin n) e y) :=
  matrixMap_blockAdd e.toStarAlgHom x y

theorem matrixIso_padTo {m k : ℕ} (h : m ≤ k) (e : A ≃⋆ₐ[ℂ] B) (x : FinMatrix A m) :
    matrixIso (Fin k) e (padTo h x) = padTo h (matrixIso (Fin m) e x) :=
  matrixMap_padTo h e.toStarAlgHom x

/-- Fixed-level equivalence witnesses transport and reflect through the induced isomorphism. -/
theorem matrixIso_mvn_iff {n : ℕ} (e : A ≃⋆ₐ[ℂ] B) (p q : FinMatrix A n) :
    (∃ v : FinMatrix B n, star v * v = matrixIso (Fin n) e p ∧
      v * star v = matrixIso (Fin n) e q) ↔
    (∃ v : FinMatrix A n, star v * v = p ∧ v * star v = q) := by
  let E := matrixIso (Fin n) e
  change (∃ v : FinMatrix B n, star v * v = E p ∧ v * star v = E q) ↔ _
  constructor
  · rintro ⟨v, hp, hq⟩
    refine ⟨E.symm v, ?_, ?_⟩
    · simpa only [map_mul, map_star, E.symm_apply_apply] using congrArg E.symm hp
    · simpa only [map_mul, map_star, E.symm_apply_apply] using congrArg E.symm hq
  · rintro ⟨v, hp, hq⟩
    exact ⟨E v, by simpa only [map_mul, map_star] using congrArg E hp,
      by simpa only [map_mul, map_star] using congrArg E hq⟩

/-- Common-size stable witnesses are preserved and reflected, without assuming that the
isomorphism sends particular source stages to target stages. -/
theorem matrixIso_common_size_mvn_iff {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k)
    (e : A ≃⋆ₐ[ℂ] B) (p : FinMatrix A m) (q : FinMatrix A n) :
    (∃ v : FinMatrix B k, star v * v = padTo hm (matrixIso (Fin m) e p) ∧
      v * star v = padTo hn (matrixIso (Fin n) e q)) ↔
    (∃ v : FinMatrix A k, star v * v = padTo hm p ∧ v * star v = padTo hn q) := by
  simpa only [matrixIso_padTo] using matrixIso_mvn_iff e (padTo hm p) (padTo hn q)

end
end AFAlgebraicLimit.Amplification

#print axioms AFAlgebraicLimit.Amplification.matrixIso_blockAdd
#print axioms AFAlgebraicLimit.Amplification.matrixIso_common_size_mvn_iff
