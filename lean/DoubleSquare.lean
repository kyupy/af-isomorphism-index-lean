import MatrixConjugacy
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Exactify two adjacent finite-stage triangles

Two blockwise trace checks on the original composites suffice. The first
inner conjugation is transported through the second stage homomorphism and
cancelled there, so the second correction remains a postcomposition by an
inner automorphism of its own target. No finite or infinite limit is used.
-/

namespace AFFiniteConjugacy
namespace Exactification

section Transport
variable {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- The unitary image of a unitary element under a unital star homomorphism. -/
def imageUnitary (f : A →⋆ₐ[ℂ] B) (u : unitary A) : unitary B :=
  ⟨f u, Unitary.mem_iff.2
    ⟨by rw [← map_star, ← map_mul, Unitary.coe_star_mul_self, map_one],
     by
       rw [← map_star, ← map_mul]
       change f ((u : A) * ((star u : unitary A) : A)) = 1
       rw [Unitary.coe_mul_star_self, map_one]⟩⟩

/-- An inner automorphism is transported by mapping its unitary. -/
theorem map_conj_apply (f : A →⋆ₐ[ℂ] B) (u : unitary A) (x : A) :
    (Unitary.conjStarAlgAut ℂ B (imageUnitary f u)) (f x) =
      f (Unitary.conjStarAlgAut ℂ A u x) := by
  change f (u : A) * f x * star (f (u : A)) = f ((u : A) * x * star (u : A))
  rw [map_mul, map_mul, map_star]

/-- Postcompose an actual unital star homomorphism by an inner automorphism. -/
def postConj (u : unitary B) (f : A →⋆ₐ[ℂ] B) : A →⋆ₐ[ℂ] B :=
  (Unitary.conjStarAlgAut ℂ B u).toStarAlgHom.comp f

theorem postConj_apply (u : unitary B) (f : A →⋆ₐ[ℂ] B) (x : A) :
    postConj u f x = (u : B) * f x * star (u : B) := rfl

/-- Inner correction preserves injectivity, so embeddings stay embeddings. -/
theorem postConj_injective_iff (u : unitary B) (f : A →⋆ₐ[ℂ] B) :
    Function.Injective (postConj u f) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    apply h
    exact congrArg (Unitary.conjStarAlgAut ℂ B u) hxy
  · intro h
    exact (Unitary.conjStarAlgAut ℂ B u).injective.comp h

end Transport

section Double
variable {I J K L : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {B : J → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
variable {C : K → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable {D : L → Type*} [∀ l, Fintype (D l)] [∀ l, DecidableEq (D l)]

/-- Two neighboring finite-stage triangles can be made to commute exactly by
independent inner corrections of the two target arrows, leaving the earliest
arrow fixed. The trace tests use the original composites, before either
correction. The last equation is the compatibility of their outer square. -/
theorem exactify_adjacent_triangles
    (f : Stage A →⋆ₐ[ℂ] Stage B) (g : Stage B →⋆ₐ[ℂ] Stage C)
    (h : Stage C →⋆ₐ[ℂ] Stage D)
    (iAC : Stage A →⋆ₐ[ℂ] Stage C) (iBD : Stage B →⋆ₐ[ℂ] Stage D)
    (pA : ∀ i, A i) (pB : ∀ j, B j)
    (matchAC : ∀ i k, (g (f (matrixUnit i (pA i) (pA i))) k).trace =
      (iAC (matrixUnit i (pA i) (pA i)) k).trace)
    (matchBD : ∀ j l, (h (g (matrixUnit j (pB j) (pB j))) l).trace =
      (iBD (matrixUnit j (pB j) (pB j)) l).trace) :
    ∃ u : unitary (Stage C), ∃ w : unitary (Stage D),
      (postConj u g).comp f = iAC ∧
      (postConj w h).comp (postConj u g) = iBD ∧
      (postConj w h).comp iAC = iBD.comp f := by
  obtain ⟨u, hu⟩ := product_repr_conjugates_of_trace (g.comp f) iAC pA matchAC
  obtain ⟨v, hv⟩ := product_repr_conjugates_of_trace (h.comp g) iBD pB matchBD
  let w := v * imageUnitary h (star u)
  have hg : (postConj u g).comp f = iAC := by
    apply StarAlgHom.ext
    intro x
    exact hu x
  have hh : (postConj w h).comp (postConj u g) = iBD := by
    apply StarAlgHom.ext
    intro x
    change Unitary.conjStarAlgAut ℂ (Stage D) w
      (h (Unitary.conjStarAlgAut ℂ (Stage C) u (g x))) = iBD x
    unfold w
    rw [Unitary.conjStarAlgAut_mul_apply, map_conj_apply,
      ← Unitary.conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]
    exact hv x
  refine ⟨u, w, hg, hh, ?_⟩
  rw [← hg, ← StarAlgHom.comp_assoc, hh]

end Double
end Exactification
end AFFiniteConjugacy

#print axioms AFFiniteConjugacy.Exactification.map_conj_apply
#print axioms AFFiniteConjugacy.Exactification.postConj_injective_iff
#print axioms AFFiniteConjugacy.Exactification.exactify_adjacent_triangles
