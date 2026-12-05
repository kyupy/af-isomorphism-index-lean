import AnchoredMoveRight
import RankTraceTransport
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A common tracial stage after either anchored move

The input is a prescribed compatible finite multiplicity witness. In either
direction the output is the same kind of finite common-source extension:
it keeps both former placement maps on old elements, isometric and tracial
on the entire new stage, and covers the selected side's full new stage.
No ranks are chosen in this file, and no K₀ or game-language result is used.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace AFFiniteMove
open AFBratteli
open AFFiniteConjugacy (matrixUnit)

section Common
variable {O S A B : Type*} [Ring O] [StarRing O] [Algebra ℂ O]
variable [CStarAlgebra S] [CStarAlgebra A] [CStarAlgebra B]

/-- The common-source algebraic, norm and trace payload of a finite extension. -/
structure CommonStageExtension
    (oldA : O →⋆ₐ[ℂ] A) (oldB : O →⋆ₐ[ℂ] B)
    (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ) where
  extend : O →⋆ₐ[ℂ] S
  intoA : S →⋆ₐ[ℂ] A
  intoB : S →⋆ₐ[ℂ] B
  overA : ∀ z, intoA (extend z) = oldA z
  overB : ∀ z, intoB (extend z) = oldB z
  isoA : Isometry intoA
  isoB : Isometry intoB
  trace_eq : ∀ z, τA (intoA z) = τB (intoB z)

variable {oldA : O →⋆ₐ[ℂ] A} {oldB : O →⋆ₐ[ℂ] B}
variable {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}

/-- The two placements agree on the actual C*-norm, not a matrix entry norm. -/
theorem CommonStageExtension.norm_eq
    (R : CommonStageExtension (S := S) oldA oldB τA τB) (x : S) :
    ‖R.intoA x‖ = ‖R.intoB x‖ :=
  (NonUnitalStarAlgHom.norm_map R.intoA R.isoA.injective x).trans
    (NonUnitalStarAlgHom.norm_map R.intoB R.isoB.injective x).symm

end Common

section Weights
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
variable {a : K → ℕ} {b : J → ℕ}
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Use the genuine ambient traces to calibrate a finite multiplicity
witness. This supplies the trace field of the common placement. -/
theorem ambient_traces_of_rank_weights
    (α : Stage a →⋆ₐ[ℂ] A) (β : Stage b →⋆ₐ[ℂ] B)
    (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ)
    (cycA : AFTracialStage.Cyclic τA) (cycB : AFTracialStage.Cyclic τB)
    (p : ∀ k, Fin (a k)) (q : ∀ j, Fin (b j))
    (m : Matrix J K ℕ) (φ : Stage a →⋆ₐ[ℂ] Stage b)
    (hφ : MatchesMultiplicity φ p m)
    (weights : ∀ k, τA (α (matrixUnit k (p k) (p k))) =
      ∑ j, (m j k : ℂ) * τB (β (matrixUnit j (q j) (q j)))) :
    ∀ x, τA (α x) = τB (β (φ x)) := by
  exact (preserves_trace_iff_mult_weights φ p q m hφ
    (τA.comp α.toAlgHom.toLinearMap) (τB.comp β.toAlgHom.toLinearMap)
    (AFTracialStage.cyclic_comp τA cycA α.toAlgHom)
    (AFTracialStage.cyclic_comp τB cycB β.toAlgHom)).2 weights

end Weights

section Replies
variable {I I' K J : Type*}
variable [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
variable {d : I → ℕ} {d' : I' → ℕ} {a : K → ℕ} {b : J → ℕ}
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ)
variable (cycA : AFTracialStage.Cyclic τA) (cycB : AFTracialStage.Cyclic τB)
variable (α : Stage a →⋆ₐ[ℂ] A) (β : Stage b →⋆ₐ[ℂ] B)
variable (αinj : Function.Injective α) (βinj : Function.Injective β)
variable (h : Stage d ≃⋆ₐ[ℂ] Stage d')
variable (iLeft : Stage d →⋆ₐ[ℂ] Stage a) (iRight : Stage d' →⋆ₐ[ℂ] Stage b)
variable (pA : ∀ k, Fin (a k)) (pB : ∀ j, Fin (b j))

include αinj βinj cycA cycB in
/-- Left-selected move: the common new stage is the entire selected left
stage, and it has an isometric tracial reply into the prescribed right
stage and hence into the right ambient algebra. -/
theorem common_stage_extend_left [Fintype I] [DecidableEq I]
    (p : ∀ i, Fin (d i))
    (n : Matrix K I ℕ) {m : Matrix J K ℕ} (hm : UnitalDims a b m)
    (cover : ∀ k, ∃ j, 0 < m j k)
    (leftMult : ∀ i k, (iLeft (matrixUnit i (p i) (p i)) k).trace = (n k i : ℂ))
    (matchOld : ∀ i j, (iRight (h (matrixUnit i (p i) (p i))) j).trace = ((m * n) j i : ℂ))
    (weights : ∀ k, τA (α (matrixUnit k (pA k) (pA k))) =
      ∑ j, (m j k : ℂ) * τB (β (matrixUnit j (pB j) (pB j)))) :
    ∃ Q : CommonStageExtension (S := Stage a)
        (α.comp iLeft) (β.comp (iRight.comp h.toStarAlgHom)) τA τB,
      Q.intoA = α ∧
      ∃ φ : Stage a →⋆ₐ[ℂ] Stage b, Q.intoB = β.comp φ ∧ MatchesMultiplicity φ pA m := by
  obtain ⟨φ, inj, holds, ranks, _⟩ :=
    extend_anchored_stage h iLeft iRight p n hm cover leftMult matchOld
  have mult : MatchesMultiplicity φ pA m := fun k j => ranks k (pA k) j
  refine ⟨{
    extend := iLeft
    intoA := α
    intoB := β.comp φ
    overA := fun _ => rfl
    overB := fun x => congrArg β (holds x)
    isoA := NonUnitalStarAlgHom.isometry α αinj
    isoB := NonUnitalStarAlgHom.isometry (β.comp φ) (βinj.comp inj)
    trace_eq := ambient_traces_of_rank_weights α β τA τB cycA cycB pA pB m φ mult weights
    }, rfl, φ, rfl, mult⟩

include αinj βinj cycA cycB in
/-- Right-selected move: the common new stage is the entire selected right
stage, with the same orientation of ambient trace and anchor equations. -/
theorem common_stage_extend_right [Fintype I'] [DecidableEq I']
    (p : ∀ i, Fin (d' i))
    (n : Matrix J I' ℕ) {m : Matrix K J ℕ} (hm : UnitalDims b a m)
    (cover : ∀ j, ∃ k, 0 < m k j)
    (rightMult : ∀ i j, (iRight (matrixUnit i (p i) (p i)) j).trace = (n j i : ℂ))
    (matchOld : ∀ i k, (iLeft (h.symm (matrixUnit i (p i) (p i))) k).trace = ((m * n) k i : ℂ))
    (weights : ∀ j, τB (β (matrixUnit j (pB j) (pB j))) =
      ∑ k, (m k j : ℂ) * τA (α (matrixUnit k (pA k) (pA k)))) :
    ∃ Q : CommonStageExtension (S := Stage b)
        (α.comp iLeft) (β.comp (iRight.comp h.toStarAlgHom)) τA τB,
      Q.intoB = β ∧
      ∃ φ : Stage b →⋆ₐ[ℂ] Stage a, Q.intoA = α.comp φ ∧ MatchesMultiplicity φ pB m := by
  obtain ⟨φ, inj, holds, ranks, _⟩ :=
    extend_anchored_stage_right h iLeft iRight p n hm cover rightMult matchOld
  have mult : MatchesMultiplicity φ pB m := fun j k => ranks j (pB j) k
  refine ⟨{
    extend := iRight.comp h.toStarAlgHom
    intoA := α.comp φ
    intoB := β
    overA := fun x => congrArg α (holds x)
    overB := fun _ => rfl
    isoA := NonUnitalStarAlgHom.isometry (α.comp φ) (αinj.comp inj)
    isoB := NonUnitalStarAlgHom.isometry β βinj
    trace_eq := fun x =>
      (ambient_traces_of_rank_weights β α τB τA cycB cycA pB pA m φ mult weights x).symm
    }, rfl, φ, rfl, mult⟩

end Replies
end AFFiniteMove

#print axioms AFFiniteMove.CommonStageExtension.norm_eq
#print axioms AFFiniteMove.ambient_traces_of_rank_weights
#print axioms AFFiniteMove.common_stage_extend_left
#print axioms AFFiniteMove.common_stage_extend_right
