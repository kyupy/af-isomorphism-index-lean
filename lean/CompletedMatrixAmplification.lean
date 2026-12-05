import ProjectionSpectralCut
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Fixed finite matrix amplifications of an actual completed C*-union. -/

namespace AFAlgebraicLimit.Amplification

noncomputable section
variable (n : Type*) [Fintype n] [DecidableEq n]

/-- Entrywise matrix amplification of a unital star homomorphism. -/
def matrixMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) : CStarMatrix n n A →⋆ₐ[ℂ] CStarMatrix n n B where
  toFun x := x.map φ
  map_one' := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]
    split <;> simp
  map_zero' := by ext i j; simp [CStarMatrix.zero_apply]
  map_add' x y := by ext i j; simp
  map_mul' x y := by
    ext i k
    simp [CStarMatrix.mul_apply, map_sum]
  commutes' r := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.algebraMap_apply]
    split
    · exact φ.commutes r
    · exact map_zero φ
  map_star' x := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.star_apply, map_star]

@[simp] theorem matrixMap_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (x : CStarMatrix n n A) (i j : n) :
    matrixMap n φ x i j = φ (x i j) := rfl

theorem matrixMap_injective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {φ : A →⋆ₐ[ℂ] B} (hφ : Function.Injective φ) :
    Function.Injective (matrixMap n φ) := CStarMatrix.map_injective hφ

theorem matrixMap_isometry {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    {φ : A →⋆ₐ[ℂ] B} (hφ : Function.Injective φ) :
    Isometry (matrixMap n φ) := by
  exact NonUnitalStarAlgHom.isometry (matrixMap n φ).toNonUnitalStarAlgHom
    (matrixMap_injective n hφ)

variable {S : ℕ → Type*} [∀ i, CStarAlgebra (S i)] (D : IsometricSequence S)

local instance stageOrder (i : ℕ) : PartialOrder (S i) := CStarAlgebra.spectralOrder _
local instance stageOrdered (i : ℕ) : StarOrderedRing (S i) := CStarAlgebra.spectralOrderedRing _
local instance ambientOrder : PartialOrder D.Completed := CStarAlgebra.spectralOrder _
local instance ambientOrdered : StarOrderedRing D.Completed := CStarAlgebra.spectralOrderedRing _

/-- The same coherent sequence with every algebra and map amplified entrywise. -/
def amplifiedSequence : IsometricSequence (fun i => CStarMatrix n n (S i)) where
  map h := matrixMap n (D.map h)
  map_refl x := by ext i j; exact D.map_refl (x i j)
  map_trans h g x := by ext i j; exact D.map_trans h g (x i j)
  isometric h := matrixMap_isometry n (D.isometric h).injective

/-- The actual stage map into matrices over the original completion. -/
def amplifiedLeg (i : ℕ) : CStarMatrix n n (S i) →⋆ₐ[ℂ] CStarMatrix n n D.Completed :=
  matrixMap n (D.completedLeg i)

theorem amplifiedLeg_isometry (i : ℕ) : Isometry (amplifiedLeg n D i) :=
  matrixMap_isometry n (D.completedLeg_isometry i).injective

theorem amplifiedLeg_coherent {i j : ℕ} (h : i ≤ j) (x : CStarMatrix n n (S i)) :
    amplifiedLeg n D j ((amplifiedSequence n D).map h x) = amplifiedLeg n D i x := by
  ext a b
  exact D.completedLeg_coherent h (x a b)

/-- Operator-norm density of the amplified stage union; entries that start in
different stages are promoted to one common stage. -/
theorem amplifiedLegs_dense : Dense (⋃ i, Set.range (amplifiedLeg n D i)) := by
  classical
  let U : Set D.Completed := ⋃ i, Set.range (D.completedLeg i)
  have hd : Dense U := D.completedLegs_dense
  let V : Set (n → n → D.Completed) := Set.pi Set.univ (fun _ : n => Set.pi Set.univ (fun _ : n => U))
  have hV : Dense V := dense_pi _ (fun _ _ => dense_pi _ (fun _ _ => hd))
  have hVc : Dense (CStarMatrix.ofMatrix '' V : Set (CStarMatrix n n D.Completed)) :=
    (CStarMatrix.ofMatrix (m := n) (n := n) (A := D.Completed)).surjective.denseRange.dense_image
      (by rw [CStarMatrix.ofMatrix_eq_ofMatrixL]; exact CStarMatrix.ofMatrixL.continuous) hV
  apply hVc.mono
  rintro _ ⟨x, hx, rfl⟩
  have hx' (a b : n) : ∃ i, ∃ y, D.completedLeg i y = x a b :=
    Set.mem_iUnion.mp (hx a (Set.mem_univ a) b (Set.mem_univ b))
  choose i y hy using hx'
  let j : ℕ := Finset.univ.sup (fun t : n × n => i t.1 t.2)
  have hj (a b : n) : i a b ≤ j := Finset.le_sup (f := fun t : n × n => i t.1 t.2)
    (Finset.mem_univ (a,b))
  let z : CStarMatrix n n (S j) := CStarMatrix.ofMatrix (fun a b => D.map (hj a b) (y a b))
  refine Set.mem_iUnion.mpr ⟨j, z, ?_⟩
  ext a b
  change D.completedLeg j (D.map (hj a b) (y a b)) = x a b
  rw [D.completedLeg_coherent, hy]

/-- Every projection at every fixed finite matrix level over the actual completion
is arbitrarily close to a projection over a single stage at the same matrix level. -/
theorem amplified_projection_approx {p : CStarMatrix n n D.Completed} (hp : IsStarProjection p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∃ q : CStarMatrix n n (S i), IsStarProjection q ∧ ‖amplifiedLeg n D i q - p‖ < ε :=
  ProjectionApproximation.projection_approx_of_dense_ranges _
    (amplifiedLeg_isometry n D) (amplifiedLegs_dense n D) hp hε

end
end AFAlgebraicLimit.Amplification

#print axioms AFAlgebraicLimit.Amplification.amplifiedLegs_dense
#print axioms AFAlgebraicLimit.Amplification.amplified_projection_approx
