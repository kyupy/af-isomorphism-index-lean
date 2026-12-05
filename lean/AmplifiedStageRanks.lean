import StageProjectionRankComparison
import MatrixAmplificationNaturality
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Flatten the ordinary finite matrix amplification of a matrix product.
The operator-norm amplification is an existing CStarMatrix construction. -/
namespace AFPrimeObstruction.AmplifiedStageRanks

open scoped BigOperators ComplexOrder
open Matrix AFBratteli AFFiniteMove
open AFAlgebraicLimit.Amplification
open AFPrimeObstruction.FiniteRankLift (CStage cstarStageEquiv)

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Multiplication preserving flattening with a pair of row and column
indices in each output block. -/
def flattenProduct (n : ℕ) (d : I → ℕ) :
    CStarMatrix (Fin n) (Fin n) (CStage d) ≃⋆ₐ[ℂ]
      ((k : I) → Matrix (Fin n × Fin (d k)) (Fin n × Fin (d k)) ℂ) where
  toFun x k a b := x a.1 b.1 k a.2 b.2
  invFun x := CStarMatrix.ofMatrix (fun a b k => CStarMatrix.ofMatrix (fun c e => x k (a,c) (b,e)))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl
  map_mul' x y := by
    funext k a b
    change (x*y) a.1 b.1 k a.2 b.2 = _
    rw [CStarMatrix.mul_apply]
    simp only [Finset.sum_apply, Pi.mul_apply]
    change (CStarMatrix.ofMatrixStarAlgEquiv.symm
      (∑ c : Fin n, x a.1 c k * y c b.1 k)) a.2 b.2 =
      ((fun (k : I) => Matrix.of (fun (a b : Fin n × Fin (d k)) => x a.1 b.1 k a.2 b.2)) *
        (fun (k : I) => Matrix.of (fun (a b : Fin n × Fin (d k)) => y a.1 b.1 k a.2 b.2))) k a b
    rw [map_sum, Pi.mul_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, map_mul]
    rfl

/-- Use the standard row-major enumeration of the pair index. -/
def flatten (n : ℕ) (d : I → ℕ) :
    CStarMatrix (Fin n) (Fin n) (CStage d) ≃⋆ₐ[ℂ] Stage (fun k => n * d k) where
  toFun x k := Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinEquiv) (flattenProduct n d x k)
  invFun x := (flattenProduct n d).symm
    (fun k => (Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinEquiv)).symm (x k))
  left_inv x := by
    change (flattenProduct n d).symm _ = x
    simp only [StarAlgEquiv.symm_apply_apply]
  right_inv x := by
    funext k
    change Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinEquiv) ((flattenProduct n d
      ((flattenProduct n d).symm (fun k => (Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinEquiv)).symm (x k)))) k) = _
    rw [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  map_mul' x y := by
    funext k
    change Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinEquiv) (flattenProduct n d (x*y) k) = _
    rw [map_mul]
    exact map_mul _ _ _
  map_add' x y := by
    funext k
    rw [map_add]
    exact map_add _ _ _
  map_smul' r x := by
    funext k
    rw [map_smul]
    exact map_smul (Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinEquiv)) r _
  map_star' x := by
    funext k
    rw [map_star]
    exact map_star _ _

omit [Fintype I] [DecidableEq I] in
theorem flatten_trace (n : ℕ) (d : I → ℕ) (x : CStarMatrix (Fin n) (Fin n) (CStage d)) (k : I) :
    (flatten n d x k).trace =
      ∑ a : Fin n, (CStarMatrix.ofMatrixStarAlgEquiv.symm (x a a k)).trace := by
  change (∑ c : Fin (n*d k), x ((finProdFinEquiv (m := n) (n := d k)).symm c).1
      ((finProdFinEquiv (m := n) (n := d k)).symm c).1 k
      ((finProdFinEquiv (m := n) (n := d k)).symm c).2
      ((finProdFinEquiv (m := n) (n := d k)).symm c).2) = _
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := d k))]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rfl

def normedMap {d : I → ℕ} {e : J → ℕ} (φ : Stage d →⋆ₐ[ℂ] Stage e) :
    CStage d →⋆ₐ[ℂ] CStage e :=
  (cstarStageEquiv e).toStarAlgHom.comp (φ.comp (cstarStageEquiv d).symm.toStarAlgHom)

def amplifiedMap (n : ℕ) {d : I → ℕ} {e : J → ℕ} (φ : Stage d →⋆ₐ[ℂ] Stage e) :
    Stage (fun i => n*d i) →⋆ₐ[ℂ] Stage (fun j => n*e j) :=
  (flatten n e).toStarAlgHom.comp
    ((matrixMap (Fin n) (normedMap φ)).comp (flatten n d).symm.toStarAlgHom)

omit [DecidableEq J] in
/-- Amplification acts on each flattened block trace by the original
multiplicity matrix. In particular this does not multiply multiplicities
by the amplification size. -/
theorem amplified_trace (n : ℕ) {d : I → ℕ} {e : J → ℕ}
    (φ : Stage d →⋆ₐ[ℂ] Stage e) (p : ∀ i, Fin (d i)) (M : Matrix J I ℕ)
    (hφ : MatchesMultiplicity φ p M) (x : Stage (fun i => n*d i)) (j : J) :
    ((amplifiedMap n φ) x j).trace = ∑ i, (M j i : ℂ) * (x i).trace := by
  let w := (flatten n d).symm x
  have hw : flatten n d w = x := StarAlgEquiv.apply_symm_apply _ _
  change (flatten n e (matrixMap (Fin n) (normedMap φ) w) j).trace = _
  rw [← hw]
  simp only [flatten_trace, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact trace_of_matchesMultiplicity φ p M hφ ((cstarStageEquiv d).symm (w a a)) j

omit [DecidableEq J] in
theorem amplified_matches (n : ℕ) {d : I → ℕ} {e : J → ℕ}
    (φ : Stage d →⋆ₐ[ℂ] Stage e) (p : ∀ i, Fin (d i)) (M : Matrix J I ℕ)
    (hφ : MatchesMultiplicity φ p M) (p' : ∀ i, Fin (n*d i)) :
    MatchesMultiplicity (amplifiedMap n φ) p' M := by
  intro i j
  rw [amplified_trace n φ p M hφ]
  have he (a : I) : (AFFiniteConjugacy.matrixUnit (N := fun i => Fin (n*d i)) i (p' i) (p' i) a).trace =
      (if a = i then 1 else 0 : ℂ) := by
    by_cases ha : a = i
    · subst a
      simp [AFFiniteConjugacy.matrixUnit]
    · simp [AFFiniteConjugacy.matrixUnit, ha]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem reindex_entry {K L A : Type} [Fintype K] [Fintype L] [CStarAlgebra A]
    (h : K ≃ L) (x : CStarMatrix K K A) (a b : K) :
    CStarMatrix.reindexₐ ℂ A h x (h a) (h b) = x a b := by
  change x (h.symm (h a)) (h.symm (h b)) = _
  simp

omit [DecidableEq I] in
theorem flatten_trace_reindex {m n : ℕ} (h : Fin m ≃ Fin n) (d : I → ℕ)
    (x : FinMatrix (CStage d) m) (i : I) :
    (flatten n d (CStarMatrix.reindexₐ ℂ (CStage d) h x) i).trace =
     (flatten m d x i).trace := by
  rw [flatten_trace, flatten_trace, ← Equiv.sum_comp h]
  simp only [reindex_entry]

omit [DecidableEq I] in
theorem flatten_trace_blockAdd {m n : ℕ} (d : I → ℕ)
    (x : FinMatrix (CStage d) m) (y : FinMatrix (CStage d) n) (i : I) :
    (flatten (m+n) d (blockAdd x y) i).trace =
      (flatten m d x i).trace + (flatten n d y i).trace := by
  rw [flatten_trace, flatten_trace, flatten_trace, ← Equiv.sum_comp finSumFinEquiv]
  simp only [blockAdd, reindex_entry, Fintype.sum_sum_type]
  rfl

omit [DecidableEq I] in
theorem flatten_trace_padTo {m k : ℕ} (h : m ≤ k) (d : I → ℕ)
    (x : FinMatrix (CStage d) m) (i : I) :
    (flatten k d (padTo h x) i).trace = (flatten m d x i).trace := by
  rw [padTo, flatten_trace_reindex, flatten_trace_blockAdd]
  simp

end
end AFPrimeObstruction.AmplifiedStageRanks

#print axioms AFPrimeObstruction.AmplifiedStageRanks.flatten_trace

#print axioms AFPrimeObstruction.AmplifiedStageRanks.amplified_trace
#print axioms AFPrimeObstruction.AmplifiedStageRanks.amplified_matches

#print axioms AFPrimeObstruction.AmplifiedStageRanks.flatten_trace_blockAdd
#print axioms AFPrimeObstruction.AmplifiedStageRanks.flatten_trace_padTo
