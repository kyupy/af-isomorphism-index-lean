import AnchoredMove

/-! The symmetric finite move, oriented so the final matched algebra sits in
the left ambient stage. It exposes the old left anchors as points of that
range, with precisely their former images in the right stage. -/

open Matrix

namespace AFFiniteMove
open AFBratteli
open AFFiniteConjugacy (matrixUnit)

variable {I I' K J : Type*}
variable [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J]
variable {d : I → ℕ} {d' : I' → ℕ} {a : K → ℕ} {b : J → ℕ}

/-- Symmetric anchored extension when the move selects the new right stage.
The reply is an actual right-to-left embedding, and its range is identified
with the selected right algebra. The conclusion explicitly witnesses that
each old left anchor is inside this new range and has its old right image. -/
theorem extend_anchored_stage_right
    (h : Stage d ≃⋆ₐ[ℂ] Stage d')
    (iLeft : Stage d →⋆ₐ[ℂ] Stage a) (iRight : Stage d' →⋆ₐ[ℂ] Stage b)
    (p : ∀ i, Fin (d' i))
    (n : Matrix J I' ℕ) {m : Matrix K J ℕ} (hm : UnitalDims b a m)
    (cover : ∀ k, ∃ j, 0 < m j k)
    (rightMult : ∀ i j, (iRight (matrixUnit i (p i) (p i)) j).trace = (n j i : ℂ))
    (matchOld : ∀ i k, (iLeft (h.symm (matrixUnit i (p i) (p i))) k).trace =
      ((m * n) k i : ℂ)) :
    ∃ φ : Stage b →⋆ₐ[ℂ] Stage a,
      Function.Injective φ ∧
      (∀ x : Stage d, φ (iRight (h x)) = iLeft x) ∧
      (∀ j (q : Fin (b j)) k, (φ (matrixUnit j q q) k).trace = (m k j : ℂ)) ∧
      (∃ E : φ.range ≃⋆ₐ[ℂ] Stage b,
        (∀ y : Stage b, (E.symm y : Stage a) = φ y) ∧
        (∀ x : Stage d, ∃ z : φ.range, (z : Stage a) = iLeft x ∧ E z = iRight (h x))) := by
  obtain ⟨φ, inj, old, mult, E, hE⟩ :=
    extend_anchored_stage h.symm iRight iLeft p n hm cover rightMult matchOld
  have holds (x : Stage d) : φ (iRight (h x)) = iLeft x := by
    rw [old, h.symm_apply_apply]
  refine ⟨φ, inj, holds, mult, E.symm, hE, ?_⟩
  intro x
  refine ⟨E (iRight (h x)), ?_, E.symm_apply_apply _⟩
  rw [hE, holds]

end AFFiniteMove

#print axioms AFFiniteMove.extend_anchored_stage_right
