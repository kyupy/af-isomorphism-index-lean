import HarrisonOrderAssembly
import AFHarrisonIntervalCore

/-! Adapter from the recovered Harrison interval classes to the pure shape assembly. -/
namespace AFHarrisonIntervalAssembly

open AFPrimeObstruction.HarrisonOrderAssembly AFHarrisonIntervalCore
open scoped Ordinal

noncomputable section

variable {L : Type} [LinearOrder L]

abbrev Q := Quotient (blocks L)

/-- The natural order on the quotient of the well-ordered convex interval classes. -/
@[instance_reducible] def quotientOrder
    (h : ∀ b : L, (block b).IsWF) : LinearOrder (Q (L := L)) :=
  blockOrder (blocks L) (wellFoundedBlockFibres (blocks L) h)

/-- Ordinal type of one block, using precisely the supplied well-foundedness proof. -/
def blockType (b : L) (h : (block b).IsWF) : Ordinal.{0} := by
  letI : WellFoundedLT (block b) := h
  exact Ordinal.type ((· < ·) : block b → block b → Prop)

/-- Shape of a genuine interval-block quotient once the class heights are verified.
Effectiveness is consumed only at the upstream height/well-foundedness premises. -/
theorem intervalHarrisonShape [Countable L] {κ : Ordinal.{0}} (hκ : 0 < κ)
    (hwf : ∀ b : L, (block b).IsWF)
    (a : L) (ha : ∀ x, a ≤ x)
    (ill : ¬ WellFounded ((· < ·) : L → L → Prop))
    (nonterminal : letI : LinearOrder (Q (L := L)) := quotientOrder hwf
      ∀ b : L, (∃ q : Q (L := L), Quotient.mk (blocks L) b < q) → blockType b (hwf b) = κ)
    (terminal : letI : LinearOrder (Q (L := L)) := quotientOrder hwf
      ∀ b : L, (∀ q : Q (L := L), q ≤ Quotient.mk (blocks L) b) → blockType b (hwf b) < κ) :
    ∃ γ : Ordinal.{0}, γ < κ ∧ Nonempty
      (L ≃o (AFPrimeObstruction.HarrisonReference.OrderModel κ ⊕ₗ γ.ToType)) := by
  let : LinearOrder (Q (L := L)) := quotientOrder hwf
  refine rawHarrisonShapeOfBlocks (blocks L) (wellFoundedBlockFibres (blocks L) hwf)
    hκ (convexInQuotient (blocks L) (fun h₁ h₂ hs => (sameBlock_convex h₁ h₂ hs).1))
    ?_ a ha ill ?_ ?_
  · intro x y hxy wf
    change (Set.uIcc x y).IsWF
    rwa [Set.uIcc_of_le hxy]
  · intro q hn
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective q
    let : WellFoundedLT (block b) := hwf b
    exact ⟨(fibreAtRepresentative (blocks L) b).trans
      (ordinalFibreIso (A := block b) (nonterminal b hn)).some⟩
  · intro t ht
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective t
    let : WellFoundedLT (block b) := hwf b
    exact ⟨blockType b (hwf b), terminal b ht,
      ⟨(fibreAtRepresentative (blocks L) b).trans (ordinalFibreIso (A := block b) (κ := blockType b (hwf b)) rfl).some⟩⟩

end
end AFHarrisonIntervalAssembly
