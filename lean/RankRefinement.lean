import AnchoredMove
import TracialStages

/-!
# Coherent rank refinements of an existing anchored reply

Rank multiplicity matrices compose for arbitrary actual finite-dimensional
unital star homomorphisms. If prescribed new multiplicities commute with
the actual source and target refinements, a compatible corrected reply
exists and transports every old anchor along the same-parity inclusions.
-/

open scoped BigOperators
open Matrix

namespace AFFiniteMove
open AFBratteli
open AFFiniteConjugacy (matrixUnit)

section Multiplicity
variable {I J L : Type*} [Fintype I] [DecidableEq I]
variable {a : I → ℕ} {b : J → ℕ} {c : L → ℕ}

/-- Multiplicity matrix of an actual star homomorphism, as witnessed by
ordinary trace of the chosen rank-one source matrix unit in each target block. -/
def MatchesMultiplicity (φ : Stage a →⋆ₐ[ℂ] Stage b)
    (p : ∀ i, Fin (a i)) (m : Matrix J I ℕ) : Prop :=
  ∀ i j, (φ (matrixUnit i (p i) (p i)) j).trace = (m j i : ℂ)

/-- Multiplicity weights determine the actual block trace of every element,
including images coming from an arbitrary, not necessarily canonical, lift. -/
theorem trace_of_matchesMultiplicity (φ : Stage a →⋆ₐ[ℂ] Stage b)
    (p : ∀ i, Fin (a i)) (m : Matrix J I ℕ)
    (hφ : MatchesMultiplicity φ p m) (x : Stage a) (j : J) :
    (φ x j).trace = ∑ i, (m j i : ℂ) * (x i).trace := by
  let F : Stage a →ₐ[ℂ] Matrix (Fin (b j)) (Fin (b j)) ℂ :=
    (Pi.evalAlgHom ℂ (fun k => Matrix (Fin (b k)) (Fin (b k)) ℂ) j).comp φ.toAlgHom
  let t := Matrix.traceLinearMap (Fin (b j)) ℂ ℂ
  have ht : AFTracialStage.Cyclic t := fun x y => Matrix.trace_mul_comm x y
  have he := AFTracialStage.cyclic_stage_apply (N := fun i => Fin (a i))
    (t.comp F.toLinearMap) (AFTracialStage.cyclic_comp t ht F) p x
  change (φ x j).trace = ∑ i, (x i).trace * (φ (matrixUnit i (p i) (p i)) j).trace at he
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [hφ i j, mul_comm]

omit [Fintype I] in
/-- Actual multiplicity data are functorial under composition. Neither arrow
is assumed to have been constructed via the canonical block-diagonal lift. -/
theorem matchesMultiplicity_comp [Fintype J] [DecidableEq J]
    (φ : Stage a →⋆ₐ[ℂ] Stage b) (ψ : Stage b →⋆ₐ[ℂ] Stage c)
    (p : ∀ i, Fin (a i)) (q : ∀ j, Fin (b j))
    (m : Matrix J I ℕ) (n : Matrix L J ℕ)
    (hφ : MatchesMultiplicity φ p m) (hψ : MatchesMultiplicity ψ q n) :
    MatchesMultiplicity (ψ.comp φ) p (n * m) := by
  intro i l
  rw [StarAlgHom.comp_apply, trace_of_matchesMultiplicity ψ q n hψ]
  simp only [Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hφ i j]

end Multiplicity

section Refine
variable {I I' J J' : Type*}
variable [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable [Fintype J] [DecidableEq J]
variable {a : I → ℕ} {a' : I' → ℕ} {b : J → ℕ} {b' : J' → ℕ}

/-- Continue a previously chosen reply through actual same-parity source
and target refinements. Commutativity of the prescribed multiplicity
square suffices to make the exact square commute on every element of the
previous source stage. In particular this preserves all previously matched
anchors regardless of how the old reply was constructed. -/
theorem refine_anchored_reply
    (old : Stage a →⋆ₐ[ℂ] Stage b)
    (left : Stage a →⋆ₐ[ℂ] Stage a') (right : Stage b →⋆ₐ[ℂ] Stage b')
    (p : ∀ i, Fin (a i)) (q : ∀ j, Fin (b j))
    (oldMat : Matrix J I ℕ) (leftMat : Matrix I' I ℕ) (rightMat : Matrix J' J ℕ)
    {newMat : Matrix J' I' ℕ}
    (hOld : MatchesMultiplicity old p oldMat)
    (hLeft : MatchesMultiplicity left p leftMat) (hRight : MatchesMultiplicity right q rightMat)
    (hm : UnitalDims a' b' newMat)
    (cover : ∀ k, ∃ l, 0 < newMat l k)
    (square : rightMat * oldMat = newMat * leftMat) :
    ∃ new : Stage a' →⋆ₐ[ℂ] Stage b',
      Function.Injective new ∧ new.comp left = right.comp old ∧
      (∀ k (v : Fin (a' k)) l, (new (matrixUnit k v v) l).trace = (newMat l k : ℂ)) ∧
      (∃ E : Stage a' ≃⋆ₐ[ℂ] new.range, ∀ y : Stage a', (E y : Stage b') = new y) := by
  have hComp := matchesMultiplicity_comp old right p q oldMat rightMat hOld hRight
  have hMatch (i : I) (l : J') :
      ((right.comp old) (matrixUnit i (p i) (p i)) l).trace = ((newMat * leftMat) l i : ℂ) := by
    rw [← square]
    exact hComp i l
  obtain ⟨new, hNew, agree, ranks, hRange⟩ :=
    extend_anchored_stage (StarAlgEquiv.refl ℂ (Stage a))
      left (right.comp old) p leftMat hm cover hLeft hMatch
  exact ⟨new, hNew, StarAlgHom.ext agree, ranks, hRange⟩

end Refine
end AFFiniteMove

#print axioms AFFiniteMove.trace_of_matchesMultiplicity
#print axioms AFFiniteMove.matchesMultiplicity_comp
#print axioms AFFiniteMove.refine_anchored_reply
