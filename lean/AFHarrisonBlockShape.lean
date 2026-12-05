import AFHarrisonIntervalAssembly
import AFHarrisonBlockLength
import AFChurchKleeneSum
import AFHarrisonTail

/-! Compose the existing Harrison block-length providers with the pure quotient
assembly and the independently checked tail absorption. The admissible least/test
hypotheses are deliberately still supplied by the actual reserve-class lane. -/
namespace AFHarrisonBlockShape

open Set AFHarrisonIntervalCore AFHarrisonBlockLength
open AFHarrisonIntervalAssembly
open AFPrimeObstruction.HarrisonOrderAssembly
open scoped Ordinal

variable {L : Type} [LinearOrder L]

private theorem blockType_congr {b m : L} (h : SameBlock b m)
    (wb : (block b).IsWF) (wm : (block m).IsWF) :
    AFHarrisonIntervalAssembly.blockType b wb = AFHarrisonBlockLength.blockType m wm := by
  let : WellFoundedLT (block b) := wb
  let : WellFoundedLT (block m) := wm
  exact (Set.orderIsoOfEq (block b) (block m) (block_eq_of_same h)).toRelIsoLT.ordinalType_congr

private theorem ckPositive (M : Presentation L) (a : L) :
    0 < AFChurchKleene.omegaCK := by
  have h : (Set.Icc a a).IsWF := by
    rw [Set.Icc_self]
    exact wellFoundedOn_singleton
  exact zero_le.trans_lt (AFChurchKleene.orderType_lt_omegaCK
    (restrictWellOrder M (Set.Icc a a) (closedTest M a a) (closedTest_computable M a a)
      (closedTest_exact M a a) h))

/-- The actual computable block-length providers determine the raw Harrison shape
once the reserve class gives its effective-least and bounded-test facts. -/
theorem rawShape_omegaCK [Countable L] (M : Presentation L) (hAll : ∀ a : L, (block a).IsWF)
    (a : L) (ha : ∀ x, a ≤ x) (ill : ¬ WellFounded ((· < ·) : L → L → Prop))
    {admissible : Set L → Prop} (hasLeast : EffectiveLeast admissible)
    (testEffective : ∀ m : L, (∀ x ∈ block m, m ≤ x) →
      ∀ δ < AFChurchKleene.omegaCK, admissible (TooLong m δ)) :
    ∃ γ : Ordinal.{0}, γ < AFChurchKleene.omegaCK ∧ Nonempty
      (L ≃o (AFHarrisonTail.HarrisonCells AFChurchKleene.omegaCK ℚ ⊕ₗ γ.ToType)) := by
  let : LinearOrder (Q (L := L)) := quotientOrder hAll
  have hmq := projection_monotone (blocks L) (wellFoundedBlockFibres (blocks L) hAll)
    (convexInQuotient (blocks L) (fun h₁ h₂ hb => (sameBlock_convex h₁ h₂ hb).1))
  refine intervalHarrisonShape (ckPositive M a) hAll a ha ill ?_ ?_
  · intro b hb
    obtain ⟨m, hm, hmin⟩ := exists_block_min b (hAll b)
    have hm' : SameBlock b m := hm
    have hmin' : ∀ x ∈ block m, m ≤ x := by simpa only [← block_eq_of_same hm'] using hmin
    have hbq : Quotient.mk (blocks L) m = Quotient.mk (blocks L) b :=
      Quotient.sound (sameBlock_symm hm')
    obtain ⟨q, hq⟩ := hb
    obtain ⟨x, hx⟩ := Quotient.mk_surjective q
    have hmx : Quotient.mk (blocks L) m < Quotient.mk (blocks L) x := by rwa [hbq, hx]
    have hlt : m < x := lt_of_not_ge (fun hr => (not_le_of_gt hmx) (hmq hr))
    have hnot : ¬ SameBlock m x := fun h => hmx.ne (Quotient.sound h)
    exact (blockType_congr hm' (hAll b) (hAll m)).trans
      (nonterminal_type_eq_omegaCK M m hAll hmin' ⟨x, hlt.le, hnot⟩
        hasLeast (testEffective m hmin'))
  · intro b hb
    obtain ⟨m, hm, hmin⟩ := exists_block_min b (hAll b)
    have hm' : SameBlock b m := hm
    have hmin' : ∀ x ∈ block m, m ≤ x := by simpa only [← block_eq_of_same hm'] using hmin
    have hbq : Quotient.mk (blocks L) m = Quotient.mk (blocks L) b :=
      Quotient.sound (sameBlock_symm hm')
    have hLast : ¬ (Later m).Nonempty := by
      rintro ⟨x, hx, hs⟩
      exact hs (Quotient.exact (le_antisymm (hmq hx) (hbq.symm ▸ hb (Quotient.mk (blocks L) x))))
    exact (blockType_congr hm' (hAll b) (hAll m)).trans_lt
      (terminal_type_lt_omegaCK M m (hAll m) hmin' hLast)

/-- The positive ω-sum has a common Harrison shape, consuming the actual
primitive computable sum closure rather than an assumed ordinal-closure input. -/
theorem omegaShape_omegaCK [Countable L] (M : Presentation L) (hAll : ∀ a : L, (block a).IsWF)
    (a : L) (ha : ∀ x, a ≤ x) (ill : ¬ WellFounded ((· < ·) : L → L → Prop))
    {admissible : Set L → Prop} (hasLeast : EffectiveLeast admissible)
    (testEffective : ∀ m : L, (∀ x ∈ block m, m ≤ x) →
      ∀ δ < AFChurchKleene.omegaCK, admissible (TooLong m δ)) :
    Nonempty ((ℕ ×ₗ L) ≃o AFHarrisonTail.HarrisonCells AFChurchKleene.omegaCK ℚ) := by
  obtain ⟨γ, hγ, ⟨raw⟩⟩ := rawShape_omegaCK M hAll a ha ill hasLeast testEffective
  obtain ⟨tail⟩ := AFHarrisonTail.rat_harrison_tail_orderIso hγ
    (fun ⦃α β⦄ hα hβ => @AFChurchKleeneSum.add_lt_omegaCK α β hα hβ)
  exact ⟨(lexProductCongr (OrderIso.refl ℕ) raw).trans tail⟩

/-- The exact pure and effective inputs for one positive raw order; its accepted
raw relation may already be supplied by the synchronized KB implementation. -/
structure PositiveBlockInput {A : Type} (raw : A → A → Prop) where
  L : Type
  lin : LinearOrder L
  countable : Countable L
  rawIso : raw ≃r (@LT.lt L lin.toLT)
  presentation : @Presentation L lin
  allWF : ∀ b : L, (@block L lin b).IsWF
  least : L
  least_le : ∀ x : L, @LE.le L lin.toLE least x
  ill : ¬ WellFounded (@LT.lt L lin.toLT)
  admissible : Set L → Prop
  effectiveLeast : @EffectiveLeast L lin admissible
  tooLongEffective : ∀ m : L, (∀ x ∈ @block L lin m, @LE.le L lin.toLE m x) →
    ∀ δ < AFChurchKleene.omegaCK, admissible (@TooLong L lin m δ)

/-- This conclusion is definitionally the raw Harrison-tail contract used
by the checked synchronized KB source-spec provider. -/
theorem tailFromBlockInput {A : Type} {raw : A → A → Prop} (P : PositiveBlockInput raw) :
    ∃ γ : Ordinal.{0}, γ < AFChurchKleene.omegaCK ∧ Nonempty
      (raw ≃r ((· < ·) : (AFHarrisonTail.HarrisonCells AFChurchKleene.omegaCK ℚ ⊕ₗ γ.ToType) →
        _ → Prop)) := by
  let : LinearOrder P.L := P.lin
  let : Countable P.L := P.countable
  obtain ⟨γ, hγ, ⟨e⟩⟩ := rawShape_omegaCK P.presentation P.allWF P.least P.least_le
    P.ill P.effectiveLeast P.tooLongEffective
  exact ⟨γ, hγ, ⟨P.rawIso.trans e.toRelIsoLT⟩⟩

end AFHarrisonBlockShape

#print axioms AFHarrisonBlockShape.rawShape_omegaCK
#print axioms AFHarrisonBlockShape.omegaShape_omegaCK

#print axioms AFHarrisonBlockShape.tailFromBlockInput
