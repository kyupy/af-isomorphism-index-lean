import Mathlib.Algebra.Algebra.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite Bratteli stages

Realize rectangular nonnegative integer multiplicities as unital complex star
homomorphisms of finite products of matrices. Compute their block traces and
the exact behavior of dimensions and pulled-back weights under composition.
-/

open scoped BigOperators
open Matrix

namespace AFBratteli

variable {I J K : Type*}

/-- Multisets of block dimensions; a multiplicity matrix has target rows and source columns. -/
def UnitalDims [Fintype I] (a : I → ℕ) (b : J → ℕ) (m : Matrix J I ℕ) : Prop :=
  m *ᵥ a = b

/-- The composed multiplicity matrix automatically carries the source unit to the target unit. -/
theorem unitalDims_mul [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {c : K → ℕ}
    {m : Matrix J I ℕ} {n : Matrix K J ℕ} (hm : UnitalDims a b m) (hn : UnitalDims b c n) :
    UnitalDims a c (n * m) := by
  unfold UnitalDims at *
  rw [← Matrix.mulVec_mulVec, hm, hn]

section Weight
variable {R : Type*} [CommSemiring R]

/-- Pull back the weights on the rank-one generators along a natural multiplicity matrix. -/
def pullWeights [Fintype J] (m : Matrix J I ℕ) (w : J → R) : I → R :=
  w ᵥ* m.map (Nat.castRingHom R)

/-- Pulling back weights along a composite equals successive pullback. -/
theorem pullWeights_mul [Fintype J] [Fintype K]
    (m : Matrix J I ℕ) (n : Matrix K J ℕ) (w : K → R) :
    pullWeights (n * m) w = pullWeights m (pullWeights n w) := by
  simp only [pullWeights, Matrix.map_mul, Matrix.vecMul_vecMul]

/-- A dimension-preserving integer matrix also preserves the weighted value of the unit. -/
theorem pullWeights_unit [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ}
    {m : Matrix J I ℕ} (hm : UnitalDims a b m) (w : J → R) :
    pullWeights m w ⬝ᵥ (fun i => (a i : R)) = w ⬝ᵥ (fun j => (b j : R)) := by
  have h : m.map (Nat.castRingHom R) *ᵥ (fun i => (a i : R)) = (fun j => (b j : R)) := by
    funext j
    simpa only [Function.comp_def, Nat.coe_castRingHom] using
      (RingHom.map_mulVec (Nat.castRingHom R) m a j).symm.trans
        (congrArg (Nat.castRingHom R) (congrFun hm j))
  rw [pullWeights, ← Matrix.dotProduct_mulVec, h]
end Weight

/-- Complex finite-dimensional stage with matrix blocks of the prescribed dimensions. -/
abbrev Stage (a : I → ℕ) := (i : I) → Matrix (Fin (a i)) (Fin (a i)) ℂ

/-- The copies of source blocks contributing to a target block. -/
abbrev Copies (m : Matrix J I ℕ) (j : J) := Σ i : I, Fin (m j i)

/-- Matrix size before choosing the numbering of the target block. -/
abbrev CopyIndex (a : I → ℕ) (m : Matrix J I ℕ) (j : J) :=
  Σ k : Copies m j, Fin (a k.1)

section Lift
variable [Fintype I] [DecidableEq I]
variable {a : I → ℕ} {b : J → ℕ} {m : Matrix J I ℕ}

omit [DecidableEq I] in
theorem copy_card (a : I → ℕ) (m : Matrix J I ℕ) (j : J) :
    Fintype.card (CopyIndex a m j) = (m *ᵥ a) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.card_sigma, Fintype.sum_sigma]

/-- The unreindexed block-diagonal lift in a single target block. -/
def copyHom (a : I → ℕ) (m : Matrix J I ℕ) (j : J) :
    Stage a →⋆ₐ[ℂ] Matrix (CopyIndex a m j) (CopyIndex a m j) ℂ where
  toFun x := Matrix.blockDiagonal' (fun k : Copies m j => x k.1)
  map_one' := Matrix.blockDiagonal'_one
  map_mul' x y := Matrix.blockDiagonal'_mul (fun k : Copies m j => x k.1) (fun k : Copies m j => y k.1)
  map_zero' := Matrix.blockDiagonal'_zero
  map_add' x y := Matrix.blockDiagonal'_add (fun k : Copies m j => x k.1) (fun k : Copies m j => y k.1)
  commutes' r := by
    change Matrix.blockDiagonal' (fun k : Copies m j =>
      algebraMap ℂ (Matrix (Fin (a k.1)) (Fin (a k.1)) ℂ) r) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [show (fun k : Copies m j => r • (1 : Matrix (Fin (a k.1)) (Fin (a k.1)) ℂ)) =
      r • (1 : (k : Copies m j) → Matrix (Fin (a k.1)) (Fin (a k.1)) ℂ) from rfl]
    rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
  map_star' x := (Matrix.blockDiagonal'_conjTranspose (fun k : Copies m j => x k.1)).symm

/-- A natural multiplicity matrix satisfying the unital dimension equation lifts
to a genuine unital star-algebra map between finite products of complex matrices. -/
noncomputable def lift (hm : UnitalDims a b m) : Stage a →⋆ₐ[ℂ] Stage b :=
  let f (j : J) : Stage a →⋆ₐ[ℂ] Matrix (Fin (b j)) (Fin (b j)) ℂ :=
    let e : CopyIndex a m j ≃ Fin (b j) :=
      Fintype.equivOfCardEq ((copy_card a m j).trans ((congrFun hm j).trans (Fintype.card_fin _).symm))
    (Matrix.reindexStarAlgEquiv ℂ ℂ e).toStarAlgHom.comp (copyHom a m j)
  { AlgHom.pi (fun j => (f j).toAlgHom) with
    map_star' := fun x => funext fun j => map_star (f j) x }

private theorem trace_reindex_aux {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (e : P ≃ Q) (x : Matrix P P ℂ) :
    (Matrix.reindexStarAlgEquiv ℂ ℂ e x).trace = x.trace := by
  simp only [Matrix.coe_reindexStarAlgEquiv, Matrix.trace, Matrix.diag, Matrix.reindex_apply]
  exact Equiv.sum_comp e.symm (fun i => x i i)

/-- The target-block trace is exactly the sum of source-block traces with the
prescribed multiplicities. It is the usual (unnormalized) complex matrix trace. -/
theorem trace_lift (hm : UnitalDims a b m) (x : Stage a) (j : J) :
    (lift hm x j).trace = ∑ i, (m j i : ℂ) * (x i).trace := by
  unfold lift
  change (Matrix.reindexStarAlgEquiv ℂ ℂ _ (Matrix.blockDiagonal' (fun k : Copies m j => x k.1))).trace = _
  rw [trace_reindex_aux, Matrix.trace_blockDiagonal']
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _ : Fin (m j i), (x i).trace) = _
  simp [nsmul_eq_mul]


theorem trace_lift_vec (hm : UnitalDims a b m) (x : Stage a) :
    (fun j => (lift hm x j).trace) =
      m.map (Nat.castRingHom ℂ) *ᵥ (fun i => (x i).trace) := by
  funext j
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Nat.coe_castRingHom]
    using trace_lift hm x j

/-- Full trace of each target block in a composite lift agrees with that of a
single lift for the product matrix. This is equality of traces, not equality of
the two maps, whose block index orderings need not be the same. -/
theorem trace_lift_mul [Fintype J] [DecidableEq J] {c : K → ℕ} {n : Matrix K J ℕ}
    (hm : UnitalDims a b m) (hn : UnitalDims b c n) (x : Stage a) (k : K) :
    (lift hn (lift hm x) k).trace = (lift (unitalDims_mul hm hn) x k).trace := by
  have h := congrFun (trace_lift_vec hn (lift hm x)) k
  rw [trace_lift_vec hm x, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    ← trace_lift_vec (unitalDims_mul hm hn) x] at h
  exact h

/-- The weighted tracial functional on a stage uses values on rank-one units
as its weights; it is normalized whenever their dimension-weighted sum is 1. -/
def weightedTrace [Fintype J] (w : J → ℂ) (y : Stage b) : ℂ :=
  w ⬝ᵥ (fun j => (y j).trace)

/-- The actual weighted trace pulls back with the multiplicity matrix. -/
theorem weightedTrace_lift [Fintype J] (hm : UnitalDims a b m)
    (w : J → ℂ) (x : Stage a) :
    weightedTrace w (lift hm x) = weightedTrace (pullWeights m w) x := by
  simp only [weightedTrace, pullWeights, trace_lift_vec hm x, Matrix.dotProduct_mulVec]

/-- A lifted homomorphism is injective if each source block appears in some
target block. No positivity of all entries is needed. -/
theorem lift_injective (hm : UnitalDims a b m)
    (covers : ∀ i, ∃ j, 0 < m j i) : Function.Injective (lift hm) := by
  intro x y h
  funext i
  obtain ⟨j, hj⟩ := covers i
  let k : Copies m j := ⟨i, ⟨0, hj⟩⟩
  let e : CopyIndex a m j ≃ Fin (b j) :=
    Fintype.equivOfCardEq ((copy_card a m j).trans ((congrFun hm j).trans (Fintype.card_fin _).symm))
  have hk : copyHom a m j x = copyHom a m j y :=
    (Matrix.reindexStarAlgEquiv ℂ ℂ e).injective (congrFun h j)
  change Matrix.blockDiagonal' (fun l : Copies m j => x l.1) =
    Matrix.blockDiagonal' (fun l : Copies m j => y l.1) at hk
  exact congrFun (Matrix.blockDiagonal'_injective hk) k

/-- The unnormalized trace of a rank-one image is the natural multiplicity in
the selected target block. This realizes the entries by actual matrix units. -/
theorem trace_rankOne_lift (hm : UnitalDims a b m)
    (i : I) (p : Fin (a i)) (j : J) :
    (lift hm (Pi.single i (Matrix.single p p 1)) j).trace = (m j i : ℂ) := by
  rw [trace_lift]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp
end Lift

end AFBratteli

#print axioms AFBratteli.unitalDims_mul
#print axioms AFBratteli.pullWeights_mul
#print axioms AFBratteli.pullWeights_unit
#print axioms AFBratteli.copy_card
#print axioms AFBratteli.copyHom
#print axioms AFBratteli.lift
#print axioms AFBratteli.trace_lift
#print axioms AFBratteli.trace_lift_mul
#print axioms AFBratteli.weightedTrace_lift
#print axioms AFBratteli.lift_injective
#print axioms AFBratteli.trace_rankOne_lift
