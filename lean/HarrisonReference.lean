import PaddedIsoReduction

/-! External Harrison-style order coding, with the exact fixed order used as
reference. We prove the elementary reduction after the order construction,
not existence or computability of that construction. -/
namespace AFPrimeObstruction
namespace HarrisonReference
noncomputable section

open AFTraceKernel PaddedIsoReduction
open scoped Ordinal

/-- Ordinal cells indexed by a single first point followed by the rationals.
The Church–Kleene ordinal is to be supplied externally. -/
abbrev OrderModel (θ : Ordinal.{0}) := (PUnit.{1} ⊕ₗ ℚ) ×ₗ θ.ToType

/-- The Harrison-shaped order is ill-founded for every positive cell ordinal:
use the same cell point in the outer rational blocks 0, -1, -2, ... . -/
theorem orderModel_illFounded {θ : Ordinal.{0}} (hθ : 0 < θ) :
    ¬ WellFounded ((· < ·) : OrderModel θ → OrderModel θ → Prop) := by
  let point : θ.ToType := Ordinal.ToType.mk ⟨0, hθ⟩
  let f (n : ℕ) : OrderModel θ := toLex (toLex (Sum.inr (-(n : ℚ)) : PUnit ⊕ ℚ), point)
  have hf (n : ℕ) : f (n+1) < f n := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    apply Or.inl
    apply Sum.Lex.inr_lt_inr_iff.mpr
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  intro h
  exact (wellFounded_iff_isEmpty_descending_chain.mp h).false ⟨f, hf⟩

/-- An arbitrary actual reference presentation may be used, provided its
order isomorphism type is the Harrison-shaped order. It need not have been
chosen from the indexed inputs. -/
theorem suppliedReference_illFounded {θ : Ordinal.{0}} (hθ : 0 < θ)
    {R : Type*} [LinearOrder R] (hR : Nonempty (R ≃o OrderModel θ)) :
    ¬ WellFounded ((· < ·) : R → R → Prop) := by
  rintro h
  obtain ⟨e⟩ := hR
  have hw : WellFounded (Function.onFun (· < ·) e.symm) := h.onFun
  exact orderModel_illFounded hθ (hw.mono (fun a b hab => e.symm.strictMono hab))

/-- The exact output index set is the branching input index set for the
external order operation. In a computable application, all positives use
the same supplied ordinal θ, and order-coding uniformity is a separate
premise. No ordinal isomorphism witnesses need to be uniform. -/
theorem fixedReference_indexSet {E : Type*} (trees : E → Set (List ℕ))
    (L : E → Type*) [∀ e, LinearOrder (L e)] {R : Type*} [LinearOrder R]
    (P : PrimeTags) {θ : Ordinal.{0}} (hθ : 0 < θ)
    (referenceType : Nonempty (R ≃o OrderModel θ))
    (negative : ∀ e, ¬HasBranch (trees e) → WellFounded ((· < ·) : L e → L e → Prop))
    (positive : ∀ e, HasBranch (trees e) → Nonempty (L e ≃o OrderModel θ)) :
    {e : E | Nonempty (ScaledIso (PaddedKernel P (L e)) (PaddedKernel P R))} =
      {e : E | HasBranch (trees e)} := by
  ext e
  simp only [Set.mem_ofPred_eq]
  exact fixedTarget_scaledIso_iff P (HasBranch (trees e)) (suppliedReference_illFounded hθ referenceType)
    (negative e) (fun he => ⟨(positive e he).some.trans referenceType.some.symm⟩)


/-- Version with an arbitrary source set, for use with the external
lightface analytic order-indexing theorem. The conclusion is an exact
index-set identity, and no effective constructivity is inferred from it. -/
theorem orderCoding_indexSet {E : Type*} (source : Set E)
    (L : E → Type*) [∀ e, LinearOrder (L e)] {R : Type*} [LinearOrder R]
    (P : PrimeTags) {θ : Ordinal.{0}} (hθ : 0 < θ)
    (referenceType : Nonempty (R ≃o OrderModel θ))
    (negative : ∀ e, e ∉ source → WellFounded ((· < ·) : L e → L e → Prop))
    (positive : ∀ e, e ∈ source → Nonempty (L e ≃o OrderModel θ)) :
    {e : E | Nonempty (ScaledIso (PaddedKernel P (L e)) (PaddedKernel P R))} = source := by
  ext e
  simp only [Set.mem_ofPred_eq]
  exact fixedTarget_scaledIso_iff P (e ∈ source) (suppliedReference_illFounded hθ referenceType)
    (negative e) (fun he => ⟨(positive e he).some.trans referenceType.some.symm⟩)

end
end HarrisonReference
end AFPrimeObstruction

#print axioms AFPrimeObstruction.HarrisonReference.orderModel_illFounded
#print axioms AFPrimeObstruction.HarrisonReference.suppliedReference_illFounded
#print axioms AFPrimeObstruction.HarrisonReference.fixedReference_indexSet
#print axioms AFPrimeObstruction.HarrisonReference.orderCoding_indexSet
