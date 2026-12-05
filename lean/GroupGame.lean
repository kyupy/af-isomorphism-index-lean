import GroupSupportPosition

/-!
# Order EF to additive tree-group EF

A full dynamic EF transfer with \`ω\` overhead per solved group rank.
At a terminal position the additive vocabulary is expressed by all
integer linear relations among the played points.
-/

namespace AFGroupGame

open AFPadding
open scoped Ordinal

universe u

variable {A B : Type u} [LinearOrder A] [LinearOrder B]

/-- Winning continuation in the ordinal-clock additive-group game. -/
def DynamicGroup {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (γ : Ordinal.{u}) (ι : Type u) (g : ι → G) (h : ι → H) : Prop :=
  (γ = 0 → GroupMatch g h) ∧ ∀ β < γ,
    (∀ x : G, ∃ y : H, DynamicGroup β (Option ι) (ExtendTuple g x) (ExtendTuple h y)) ∧
    (∀ y : H, ∃ x : G, DynamicGroup β (Option ι) (ExtendTuple g x) (ExtendTuple h y))
termination_by γ

/-- The finite-support invariant yields a winning continuation in the group game. -/
theorem SupportPosition.dynamicGroup {p : ℕ → ℕ} (γ : Ordinal.{u}) (ι : Type u)
    (g : ι → TreeG p A) (h : ι → TreeG p B) (st : SupportPosition p γ g h) :
    DynamicGroup γ ι g h := by
  induction γ using WellFoundedLT.induction generalizing ι with
  | ind γ ih =>
    rw [DynamicGroup]
    refine ⟨fun _ => st.atomic, fun β hb => ⟨?_, ?_⟩⟩
    · intro x
      obtain ⟨y, ⟨r⟩⟩ := st.left_move hb x
      exact ⟨y, ih β hb (Option ι) _ _ r⟩
    · intro y
      obtain ⟨x, ⟨r⟩⟩ := st.right_move hb y
      exact ⟨x, ih β hb (Option ι) _ _ r⟩

/-- Rank α for the tree-group game follows from rank ω·α for the order game. -/
theorem treeGroupEF_transfer (p : ℕ → ℕ) (γ : Ordinal.{u})
    (ho : DynamicEF (ω * γ) PEmpty (PEmpty.elim : PEmpty → A)
      (PEmpty.elim : PEmpty → B)) :
    DynamicGroup γ PEmpty (PEmpty.elim : PEmpty → TreeG p A)
      (PEmpty.elim : PEmpty → TreeG p B) := by
  let st : SupportPosition p γ (PEmpty.elim : PEmpty → TreeG p A)
      (PEmpty.elim : PEmpty → TreeG p B) :=
    ⟨PEmpty, PEmpty.elim, PEmpty.elim, ho, RangeMatch.ofAtomic ho.atomic, fun i => i.elim⟩
  exact st.dynamicGroup γ PEmpty _ _

end AFGroupGame

#print axioms AFGroupGame.SupportPosition.dynamicGroup
#print axioms AFGroupGame.treeGroupEF_transfer
