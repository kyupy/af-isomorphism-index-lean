import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Basic

/-! Pure order-theoretic parts of the Harrison interval decomposition.
No effective ordinal notation system or hyperarithmetic hypothesis appears
here. In the use of these lemmas, those effective arguments establish
well-foundedness and lengths of the convex blocks. -/
namespace AFHarrisonIntervalCore

open Set
open scoped Ordinal

universe u
variable {α : Type u} [LinearOrder α]

/-- Points lie in the same block when the closed interval they delimit is
well-founded. Use the unordered interval to get an equivalence relation. -/
def SameBlock (a b : α) : Prop := (uIcc a b).IsWF

theorem sameBlock_refl (a : α) : SameBlock a a := by
  simpa only [SameBlock, uIcc_self, IsWF] using
    (wellFoundedOn_singleton (r := ((· < ·) : α → α → Prop)) (a := a))

theorem sameBlock_symm {a b : α} (h : SameBlock a b) : SameBlock b a := by
  simpa only [SameBlock, uIcc_comm b a] using h

theorem sameBlock_trans {a b c : α} (hab : SameBlock a b) (hbc : SameBlock b c) :
    SameBlock a c :=
  (IsWF.union hab hbc).mono uIcc_subset_uIcc_union_uIcc

def blocks (α : Type u) [LinearOrder α] : Setoid α where
  r := SameBlock
  iseqv := ⟨sameBlock_refl, sameBlock_symm, sameBlock_trans⟩

def block (a : α) : Set α := {b | SameBlock a b}

theorem sameBlock_convex {a b c : α} (hab : a ≤ b) (hbc : b ≤ c)
    (hac : SameBlock a c) : SameBlock a b ∧ SameBlock b c :=
  ⟨hac.mono (uIcc_subset_uIcc_left (mem_uIcc_of_le hab hbc)),
    hac.mono (uIcc_subset_uIcc_right (mem_uIcc_of_le hab hbc))⟩

/-- If both endpoint blocks are well-founded, any two distinct blocks have a
third between them. This is quotient density stated on representatives;
we do not assume a dense quotient, an order type, or even well-foundedness
of blocks away from the two endpoints. -/
theorem between_blocks {a b : α} (hab : a < b) (hneq : ¬ SameBlock a b)
    (hA : (block a).IsWF) (hB : (block b).IsWF) :
    ∃ c, a < c ∧ c < b ∧ ¬ SameBlock a c ∧ ¬ SameBlock c b := by
  classical
  by_contra h
  apply hneq
  apply (hA.union hB).mono
  intro c hc
  rw [uIcc_of_le hab.le] at hc
  by_cases ha : SameBlock a c
  · exact Or.inl ha
  by_cases hb : SameBlock c b
  · exact Or.inr (sameBlock_symm hb)
  have h₁ : a < c := hc.1.lt_of_ne (fun e => ha (e ▸ sameBlock_refl a))
  have h₂ : c < b := hc.2.lt_of_ne (fun e => hb (e ▸ sameBlock_refl c))
  exact (h ⟨c,h₁,h₂,ha,hb⟩).elim

/-- The global well-founded part uses accessibility in the actual full
order, not boundedness by a guessed ordinal. -/
def wellFoundedPart (α : Type u) [LinearOrder α] : Set α :=
  {a | Acc ((· < ·) : α → α → Prop) a}

theorem wellFoundedPart_downward {a b : α} (ha : a ∈ wellFoundedPart α) (hba : b ≤ a) :
    b ∈ wellFoundedPart α := by
  rcases hba.eq_or_lt with h | h
  · exact h ▸ ha
  · exact ha.inv h

theorem wellFoundedPart_isWF : (wellFoundedPart α).IsWF :=
  ⟨fun a => InvImage.accessible Subtype.val a.property⟩

/-- Every downward-closed well-founded subtype is included in the canonical
one. In particular this identifies the maximal well-ordered initial segment
of any linear order, whether or not the whole order is well-founded. -/
theorem subset_wellFoundedPart {s : Set α} (hs : s.IsWF)
    (down : ∀ ⦃a b⦄, a ∈ s → b ≤ a → b ∈ s) :
    s ⊆ wellFoundedPart α := by
  intro a ha
  exact (hs.apply ⟨a,ha⟩).of_fibration Subtype.val
    (fun b c h => ⟨⟨c,down b.property h.le⟩,h,rfl⟩)

/-- The first interval block is exactly the maximal well-ordered initial
segment as soon as the original order has a least point. This conclusion
does not assume any Harrison length of that segment. -/
theorem first_block_eq_wellFoundedPart (m : α) (hmin : ∀ a : α, m ≤ a) :
    block m = wellFoundedPart α := by
  ext a
  have hI : uIcc m a = Iic a := by
    rw [uIcc_of_le (hmin a)]
    ext b
    simp [hmin b]
  change (uIcc m a).IsWF ↔ a ∈ wellFoundedPart α
  rw [hI]
  constructor
  · intro h
    exact subset_wellFoundedPart h (fun _ _ hb hcb => hcb.trans hb) le_rfl
  · intro h
    exact wellFoundedPart_isWF.mono (fun b hb => wellFoundedPart_downward h hb)

/-- The height computation is reduced to independent predecessor-rank
bounds and cofinality. The proof only uses enumeration of arbitrary well
orders by predecessors, with no effective classification as a premise. -/
theorem type_eq_of_predecessor_bounds {β : Type u} [LinearOrder β] [WellFoundedLT β]
    {κ : Ordinal.{u}}
    (upper : ∀ b : β, typeLT (Iio b) < κ)
    (cofinal : ∀ δ < κ, ∃ b : β, δ ≤ typeLT (Iio b)) :
    typeLT β = κ := by
  apply le_antisymm
  · by_contra h
    obtain ⟨b, hb⟩ := Ordinal.typein_surj (· < ·) (α := β) (lt_of_not_ge h)
    exact (upper b).ne hb
  · by_contra h
    obtain ⟨b, hb⟩ := cofinal (typeLT β) (lt_of_not_ge h)
    have rankLt : Ordinal.typein ((· < ·) : β → β → Prop) b < typeLT β :=
      Ordinal.typein_lt_type ((· < ·) : β → β → Prop) b
    exact rankLt.not_ge hb

end AFHarrisonIntervalCore

#print axioms AFHarrisonIntervalCore.blocks
#print axioms AFHarrisonIntervalCore.between_blocks
#print axioms AFHarrisonIntervalCore.subset_wellFoundedPart
#print axioms AFHarrisonIntervalCore.first_block_eq_wellFoundedPart
#print axioms AFHarrisonIntervalCore.type_eq_of_predecessor_bounds
