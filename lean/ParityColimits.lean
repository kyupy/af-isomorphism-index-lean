import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Basic

/-!
# Algebraic direct limits of an exact zigzag

Given exact back-and-forth arrows between two sequences of unital complex
star algebras, any colimits satisfying the explicitly stated algebraic
universal property are canonically star-isomorphic. No AF realization,
completion, density, or analytic universal-property claim is made here.
-/

universe u

namespace AFAlgebraicLimit

/-- A sequential colimit in the category of unital complex star algebras
in a common universe. The cocone legs and their intertwining equations are
included. Existence and uniqueness of maps out of the colimit are stated
as separate universal-property fields. -/
structure SeqColimit (S : ℕ → Type u) [∀ n, Semiring (S n)]
    [∀ n, Star (S n)] [∀ n, Algebra ℂ (S n)]
    (step : ∀ n, S n →⋆ₐ[ℂ] S (n + 1))
    (C : Type u) [Semiring C] [Star C] [Algebra ℂ C] where
  leg : ∀ n, S n →⋆ₐ[ℂ] C
  leg_step : ∀ n, (leg (n + 1)).comp (step n) = leg n
  extend {T : Type u} [Semiring T] [Star T] [Algebra ℂ T]
    (q : ∀ n, S n →⋆ₐ[ℂ] T) (agree : ∀ n, (q (n + 1)).comp (step n) = q n) :
      ∃ h : C →⋆ₐ[ℂ] T, ∀ n, h.comp (leg n) = q n
  hom_ext {T : Type u} [Semiring T] [Star T] [Algebra ℂ T]
    {h k : C →⋆ₐ[ℂ] T} (agree : ∀ n, h.comp (leg n) = k.comp (leg n)) : h = k

section Endpoints
variable {E O : ℕ → Type u}
variable [∀ n, Semiring (E n)] [∀ n, Star (E n)] [∀ n, Algebra ℂ (E n)]
variable [∀ n, Semiring (O n)] [∀ n, Star (O n)] [∀ n, Algebra ℂ (O n)]
variable {Ce Co : Type u} [Semiring Ce] [Star Ce] [Algebra ℂ Ce]
variable [Semiring Co] [Star Co] [Algebra ℂ Co]
variable {e : ∀ n, E n →⋆ₐ[ℂ] E (n + 1)} {o : ∀ n, O n →⋆ₐ[ℂ] O (n + 1)}

/-- The two colimit maps are mutually inverse and implement the actual
zigzag arrows on every leg. The local exact identities alone are used; no
assumption of a surjective or injective individual arrow is needed. -/
theorem parity_colimits_equiv
    (LCe : SeqColimit E e Ce) (LCo : SeqColimit O o Co)
    (f : ∀ n, E n →⋆ₐ[ℂ] O n) (g : ∀ n, O n →⋆ₐ[ℂ] E (n + 1))
    (ef : ∀ n, (g n).comp (f n) = e n)
    (of : ∀ n, (f (n + 1)).comp (g n) = o n) :
    ∃ h : Ce ≃⋆ₐ[ℂ] Co,
      (∀ n, h.toStarAlgHom.comp (LCe.leg n) = (LCo.leg n).comp (f n)) ∧
      (∀ n, h.symm.toStarAlgHom.comp (LCo.leg n) = (LCe.leg (n + 1)).comp (g n)) := by
  have forwardAgree (n : ℕ) :
      ((LCo.leg (n + 1)).comp (f (n + 1))).comp (e n) = (LCo.leg n).comp (f n) := by
    rw [← ef n, ← StarAlgHom.comp_assoc, StarAlgHom.comp_assoc (LCo.leg (n + 1)),
      of n, LCo.leg_step]
  have backwardAgree (n : ℕ) :
      ((LCe.leg (n + 2)).comp (g (n + 1))).comp (o n) = (LCe.leg (n + 1)).comp (g n) := by
    rw [← of n, ← StarAlgHom.comp_assoc, StarAlgHom.comp_assoc (LCe.leg (n + 2)),
      ef (n + 1), LCe.leg_step]
  obtain ⟨F, hF⟩ := LCe.extend (fun n => (LCo.leg n).comp (f n)) forwardAgree
  obtain ⟨G, hG⟩ := LCo.extend (fun n => (LCe.leg (n + 1)).comp (g n)) backwardAgree
  have GF : G.comp F = StarAlgHom.id ℂ Ce := by
    apply LCe.hom_ext
    intro n
    rw [StarAlgHom.comp_assoc, hF n, ← StarAlgHom.comp_assoc, hG n,
      StarAlgHom.comp_assoc, ef n, LCe.leg_step, StarAlgHom.id_comp]
  have FG : F.comp G = StarAlgHom.id ℂ Co := by
    apply LCo.hom_ext
    intro n
    rw [StarAlgHom.comp_assoc, hG n, ← StarAlgHom.comp_assoc, hF (n + 1),
      StarAlgHom.comp_assoc, of n, LCo.leg_step, StarAlgHom.id_comp]
  exact ⟨StarAlgEquiv.ofStarAlgHom F G GF FG, hF, hG⟩

/-- An algebraic parity colimit isomorphism preserves the given ambient traces
if the specified forward cocone is trace-preserving at every stage and
each source colimit element lies in the range of a stage leg. This is the
algebraic union hypothesis, not a claim about norm completion. -/
theorem parity_colimits_equiv_preserves_trace
    (LCe : SeqColimit E e Ce) (LCo : SeqColimit O o Co)
    (f : ∀ n, E n →⋆ₐ[ℂ] O n) (g : ∀ n, O n →⋆ₐ[ℂ] E (n + 1))
    (ef : ∀ n, (g n).comp (f n) = e n)
    (of : ∀ n, (f (n + 1)).comp (g n) = o n)
    (τe : Ce → ℂ) (τo : Co → ℂ)
    (covered : ∀ x : Ce, ∃ n y, LCe.leg n y = x)
    (tr : ∀ n x, τe (LCe.leg n x) = τo (LCo.leg n (f n x))) :
    ∃ h : Ce ≃⋆ₐ[ℂ] Co,
      (∀ n, h.toStarAlgHom.comp (LCe.leg n) = (LCo.leg n).comp (f n)) ∧
      (∀ n, h.symm.toStarAlgHom.comp (LCo.leg n) = (LCe.leg (n + 1)).comp (g n)) ∧
      (∀ x, τo (h x) = τe x) := by
  obtain ⟨h, eh, oh⟩ := parity_colimits_equiv LCe LCo f g ef of
  refine ⟨h, eh, oh, ?_⟩
  intro x
  obtain ⟨n, y, rfl⟩ := covered x
  have he := DFunLike.congr_fun (eh n) y
  rw [show h (LCe.leg n y) = LCo.leg n (f n y) from he, tr n y]

end Endpoints
end AFAlgebraicLimit

#print axioms AFAlgebraicLimit.parity_colimits_equiv
#print axioms AFAlgebraicLimit.parity_colimits_equiv_preserves_trace
