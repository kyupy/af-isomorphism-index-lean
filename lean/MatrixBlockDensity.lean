import MatrixAmplificationNaturality

/-! Isometric blocks, coherent stage approximation, and density transported through ambient isomorphisms. -/
namespace AFAlgebraicLimit.Amplification

noncomputable section
variable {A : Type*} [CStarAlgebra A]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
def sumBlocksHom :
    CStarMatrix ι ι A × CStarMatrix κ κ A →⋆ₙₐ[ℂ] CStarMatrix (ι ⊕ κ) (ι ⊕ κ) A where
  toFun z := sumBlocks z.1 z.2
  map_zero' := sumBlocks_zero
  map_add' x y := sumBlocks_add x.1 y.1 x.2 y.2
  map_mul' x y := sumBlocks_mul x.1 y.1 x.2 y.2
  map_smul' c x := by
    ext (i | i) (j | j) <;> simp [sumBlocks]
  map_star' x := sumBlocks_star x.1 x.2

omit [DecidableEq ι] [DecidableEq κ] in
theorem sumBlocksHom_injective :
    Function.Injective (sumBlocksHom (A := A) (ι := ι) (κ := κ)) := by
  intro x y h
  apply Prod.ext
  · ext i j
    exact CStarMatrix.ext_iff.mpr h (Sum.inl i) (Sum.inl j)
  · ext i j
    exact CStarMatrix.ext_iff.mpr h (Sum.inr i) (Sum.inr j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem norm_sumBlocks [PartialOrder A] [StarOrderedRing A]
    (x : CStarMatrix ι ι A) (y : CStarMatrix κ κ A) : ‖sumBlocks x y‖ = max ‖x‖ ‖y‖ := by
  exact NonUnitalStarAlgHom.norm_map sumBlocksHom sumBlocksHom_injective (x,y)

theorem norm_blockAdd [PartialOrder A] [StarOrderedRing A] {m n : ℕ}
    (x : FinMatrix A m) (y : FinMatrix A n) : ‖blockAdd x y‖ = max ‖x‖ ‖y‖ := by
  rw [blockAdd, StarAlgEquiv.norm_map, norm_sumBlocks]

theorem blockAdd_sub {m n : ℕ} (x x' : FinMatrix A m) (y y' : FinMatrix A n) :
    blockAdd (x-x') (y-y') = blockAdd x y - blockAdd x' y' := by
  unfold blockAdd
  rw [← map_sub]
  congr 1
  exact (map_sub (sumBlocksHom (A := A) (ι := Fin m) (κ := Fin n)) (x,y) (x',y'))

theorem norm_blockAdd_sub [PartialOrder A] [StarOrderedRing A] {m n : ℕ}
    (x x' : FinMatrix A m) (y y' : FinMatrix A n) :
    ‖blockAdd x y - blockAdd x' y'‖ = max ‖x-x'‖ ‖y-y'‖ := by
  rw [← blockAdd_sub, norm_blockAdd]

theorem norm_padTo_sub [PartialOrder A] [StarOrderedRing A] {m k : ℕ}
    (h : m ≤ k) (x y : FinMatrix A m) : ‖padTo h x - padTo h y‖ = ‖x-y‖ := by
  rw [padTo, padTo, ← map_sub, StarAlgEquiv.norm_map, norm_blockAdd_sub, sub_self,
    norm_zero, max_eq_left (norm_nonneg _)]

variable {S : ℕ → Type*} [∀ i, CStarAlgebra (S i)] (D : IsometricSequence S)

local instance densityStageOrder (i : ℕ) : PartialOrder (S i) := CStarAlgebra.spectralOrder _
local instance densityStageOrdered (i : ℕ) : StarOrderedRing (S i) := CStarAlgebra.spectralOrderedRing _
local instance densityAmbientOrder : PartialOrder D.Completed := CStarAlgebra.spectralOrder _
local instance densityAmbientOrdered : StarOrderedRing D.Completed := CStarAlgebra.spectralOrderedRing _

theorem amplifiedLeg_blockAdd {m n : ℕ} (i : ℕ) (x : FinMatrix (S i) m) (y : FinMatrix (S i) n) :
    amplifiedLeg (Fin (m+n)) D i (blockAdd x y) =
      blockAdd (amplifiedLeg (Fin m) D i x) (amplifiedLeg (Fin n) D i y) :=
  matrixMap_blockAdd (D.completedLeg i) x y

theorem amplifiedLeg_padTo {m k : ℕ} (h : m ≤ k) (i : ℕ) (x : FinMatrix (S i) m) :
    amplifiedLeg (Fin k) D i (padTo h x) = padTo h (amplifiedLeg (Fin m) D i x) :=
  matrixMap_padTo h (D.completedLeg i) x

/-- Two ambient projections can be approximated together in one stage, with the
same tolerance for each block and for their external block sum. -/
theorem common_stage_block_projection_approx {m n : ℕ}
    {p : FinMatrix D.Completed m} {q : FinMatrix D.Completed n}
    (hp : IsStarProjection p) (hq : IsStarProjection q) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∃ x : FinMatrix (S i) m, ∃ y : FinMatrix (S i) n,
      IsStarProjection x ∧ IsStarProjection y ∧
      ‖amplifiedLeg (Fin m) D i x - p‖ < ε ∧
      ‖amplifiedLeg (Fin n) D i y - q‖ < ε ∧
      ‖amplifiedLeg (Fin (m+n)) D i (blockAdd x y) - blockAdd p q‖ < ε := by
  obtain ⟨i, x, hx, dx⟩ := amplified_projection_approx (Fin m) D hp hε
  obtain ⟨j, y, hy, dy⟩ := amplified_projection_approx (Fin n) D hq hε
  let f := matrixMap (Fin m) (D.map (le_max_left i j))
  let g := matrixMap (Fin n) (D.map (le_max_right i j))
  have ex : amplifiedLeg (Fin m) D (max i j) (f x) = amplifiedLeg (Fin m) D i x :=
    amplifiedLeg_coherent (Fin m) D (le_max_left i j) x
  have ey : amplifiedLeg (Fin n) D (max i j) (g y) = amplifiedLeg (Fin n) D j y :=
    amplifiedLeg_coherent (Fin n) D (le_max_right i j) y
  refine ⟨max i j, f x, g y, hx.map f, hy.map g, by rwa [ex], by rwa [ey], ?_⟩
  rw [amplifiedLeg_blockAdd, ex, ey, norm_blockAdd_sub]
  exact max_lt dx dy

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every matrix level of an ambient isomorphism carries our dense stage union
to a dense union in the target C*-matrix norm. No target stage alignment is assumed. -/
theorem matrixIso_amplifiedLegs_dense (n : Type*) [Fintype n] [DecidableEq n]
    (e : D.Completed ≃⋆ₐ[ℂ] B) :
    Dense (⋃ i, Set.range fun x => matrixIso n e (amplifiedLeg n D i x)) := by
  let E := matrixIso n e
  have hd : Dense (E '' (⋃ i, Set.range (amplifiedLeg n D i))) :=
    E.surjective.denseRange.dense_image (StarAlgEquiv.isometry E).continuous
      (amplifiedLegs_dense n D)
  apply hd.mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, y, rfl⟩

end
end AFAlgebraicLimit.Amplification

#print axioms AFAlgebraicLimit.Amplification.norm_blockAdd_sub
#print axioms AFAlgebraicLimit.Amplification.norm_padTo_sub
#print axioms AFAlgebraicLimit.Amplification.common_stage_block_projection_approx
#print axioms AFAlgebraicLimit.Amplification.matrixIso_amplifiedLegs_dense
