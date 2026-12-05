import LexBlockCuts

/-!
# Cuts of mixed lexicographic gaps

The index types and common tail type may be non-well-ordered. These are
explicit order isomorphisms of the corresponding subtype intervals.
-/

namespace AFPadding

open Ordinal
open scoped Ordinal

universe u v w

/-- The left inclusion into a lexicographic sum. -/
abbrev lexLeft {A : Type v} {B : Type w} (a : A) : A ⊕ₗ B := toLex (Sum.inl a)

/-- The right inclusion into a lexicographic sum. -/
abbrev lexRight {A : Type v} {B : Type w} (b : B) : A ⊕ₗ B := toLex (Sum.inr b)

/-- The lower cut of a left point stays in the left summand. -/
noncomputable def lowerSumLeft {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]
    (x : A) : Set.Iio x ≃o Set.Iio (lexLeft (B := B) x) := by
  let f : Set.Iio x → Set.Iio (lexLeft (B := B) x) :=
    fun a => ⟨lexLeft a.val, Sum.Lex.inl_lt_inl_iff.mpr a.property⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f ?_) ?_
  · intro a b h
    exact Sum.Lex.inl_lt_inl_iff.mpr h
  · rintro ⟨z, hz⟩
    rcases z with a | b
    · exact ⟨⟨a, Sum.Lex.inl_lt_inl_iff.mp hz⟩, rfl⟩
    · exact (Sum.Lex.not_inr_lt_inl hz).elim

/-- The upper cut of a right point stays in the right summand. -/
noncomputable def upperSumRight {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]
    (x : B) : Set.Ioi x ≃o Set.Ioi (lexRight (A := A) x) := by
  let f : Set.Ioi x → Set.Ioi (lexRight (A := A) x) :=
    fun b => ⟨lexRight b.val, Sum.Lex.inr_lt_inr_iff.mpr b.property⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f ?_) ?_
  · intro a b h
    exact Sum.Lex.inr_lt_inr_iff.mpr h
  · rintro ⟨z, hz⟩
    rcases z with a | b
    · exact (Sum.Lex.not_inr_lt_inl hz).elim
    · exact ⟨⟨b, Sum.Lex.inr_lt_inr_iff.mp hz⟩, rfl⟩

/-- The lower cut of a right point includes the whole left summand. -/
noncomputable def lowerSumRight {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]
    (x : B) : (A ⊕ₗ Set.Iio x) ≃o Set.Iio (lexRight (A := A) x) := by
  let f : (A ⊕ₗ Set.Iio x) → Set.Iio (lexRight (A := A) x) :=
    fun z => match ofLex z with
      | .inl a => ⟨lexLeft a, Sum.Lex.inl_lt_inr a x⟩
      | .inr b => ⟨lexRight b.val, Sum.Lex.inr_lt_inr_iff.mpr b.property⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f ?_) ?_
  · intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mp h)
    · exact Sum.Lex.inl_lt_inr _ _
    · exact (Sum.Lex.not_inr_lt_inl h).elim
    · have hpq : p < q := Sum.Lex.inr_lt_inr_iff.mp h
      exact Sum.Lex.inr_lt_inr_iff.mpr hpq
  · rintro ⟨z, hz⟩
    rcases z with a | b
    · exact ⟨lexLeft a, rfl⟩
    · exact ⟨lexRight ⟨b, Sum.Lex.inr_lt_inr_iff.mp hz⟩, rfl⟩

/-- The upper cut of a left point includes the whole right summand. -/
noncomputable def upperSumLeft {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]
    (x : A) : (Set.Ioi x ⊕ₗ B) ≃o Set.Ioi (lexLeft (B := B) x) := by
  let f : (Set.Ioi x ⊕ₗ B) → Set.Ioi (lexLeft (B := B) x) :=
    fun z => match ofLex z with
      | .inl a => ⟨lexLeft a.val, Sum.Lex.inl_lt_inl_iff.mpr a.property⟩
      | .inr b => ⟨lexRight b, Sum.Lex.inl_lt_inr x b⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f ?_) ?_
  · intro p q h
    rcases p with p | p <;> rcases q with q | q
    · have hpq : p < q := Sum.Lex.inl_lt_inl_iff.mp h
      exact Sum.Lex.inl_lt_inl_iff.mpr hpq
    · exact Sum.Lex.inl_lt_inr _ _
    · exact (Sum.Lex.not_inr_lt_inl h).elim
    · exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp h)
  · rintro ⟨z, hz⟩
    rcases z with a | b
    · exact ⟨lexLeft ⟨a, Sum.Lex.inl_lt_inl_iff.mp hz⟩, rfl⟩
    · exact ⟨lexRight b, rfl⟩

/-- A lexicographic bulk with a separate, not necessarily well-ordered tail. -/
abbrev MixedWith (I : Type v) (γ : Ordinal.{u}) (T : Type w) :=
  Blocks I γ ⊕ₗ T

/-- Reblocking leaves a general common tail unchanged. -/
noncomputable def reblockWith (I : Type v) (T : Type w) [LinearOrder I] [LinearOrder T]
    {β γ : Ordinal.{u}} (h : β ≤ γ) :
    MixedWith I γ T ≃o MixedWith (Blocks I (γ - β)) β T :=
  OrderIso.sumLexCongr (reblockBlocks I h) (OrderIso.refl T)

/-- The lower cut at a bulk point: full preceding cells and its cell's prefix. -/
noncomputable def lowerMixedBulk {I : Type v} (T : Type w) [LinearOrder I] [LinearOrder T]
    {γ : Ordinal.{u}} (i : I) (x : Cell γ) :
    MixedWith (Set.Iio i) γ (Set.Iio x) ≃o
      Set.Iio (lexLeft (B := T) (toLex (i, x) : Blocks I γ)) :=
  (lowerProdCut i x).trans (lowerSumLeft _)

/-- The strict right cut at a bulk point again starts with a full γ-cell.
No least element of the later index cut is needed: a singleton is prepended. -/
noncomputable def upperMixedBulk {I : Type v} (T : Type w) [LinearOrder I] [LinearOrder T]
    {γ : Ordinal.{u}} (hγ : γ ≠ 0) (i : I) (x : Cell γ) :
    MixedWith (PUnit.{v + 1} ⊕ₗ Set.Ioi i) γ T ≃o
      Set.Ioi (lexLeft (B := T) (toLex (i, x) : Blocks I γ)) := by
  let e : Blocks (PUnit.{v + 1} ⊕ₗ Set.Ioi i) γ ≃o
      (Set.Ioi x ⊕ₗ Blocks (Set.Ioi i) γ) :=
    (Prod.Lex.sumLexProdLexDistrib PUnit (Set.Ioi i) (Cell γ)).trans
      (OrderIso.sumLexCongr
        ((Prod.Lex.uniqueProd PUnit (Cell γ)).trans (upperCellIso hγ x).symm)
        (OrderIso.refl _))
  exact (OrderIso.sumLexCongr (e.trans (upperProdCut i x)) (OrderIso.refl T)).trans
    (upperSumLeft _)

end AFPadding

#print axioms AFPadding.lowerMixedBulk
#print axioms AFPadding.upperMixedBulk
