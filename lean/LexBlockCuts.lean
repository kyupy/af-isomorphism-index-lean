import LexBlocks

/-!
# Cuts of lexicographic block orders

Exact lower and upper cut isomorphisms at a point of an arbitrary
lexicographic product. The first coordinate need not be a well-order.
-/

namespace AFPadding

universe u v

open Ordinal
open scoped Ordinal

/-- A lower cut consists of the preceding cells and the current cell's prefix. -/
noncomputable def lowerProdCut {I : Type u} {B : Type v} [LinearOrder I] [LinearOrder B]
    (i : I) (x : B) :
    ((Set.Iio i ×ₗ B) ⊕ₗ Set.Iio x) ≃o Set.Iio (toLex (i, x) : I ×ₗ B) := by
  let f : ((Set.Iio i ×ₗ B) ⊕ₗ Set.Iio x) → Set.Iio (toLex (i, x) : I ×ₗ B) :=
    fun z => match ofLex z with
      | .inl p => ⟨toLex ((ofLex p).1.val, (ofLex p).2),
          Prod.Lex.lt_iff.mpr (Or.inl (ofLex p).1.property)⟩
      | .inr y => ⟨toLex (i, y.val), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, y.property⟩)⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f ?_) ?_
  · intro p q h
    rcases p with p | p <;> rcases q with q | q
    · rcases Prod.Lex.lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp h) with hidx | ⟨hidx, hy⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl hidx)
      · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg Subtype.val hidx, hy⟩)
    · exact Prod.Lex.lt_iff.mpr (Or.inl (ofLex p).1.property)
    · exact (Sum.Lex.not_inr_lt_inl h).elim
    · have hpq : p < q := Sum.Lex.inr_lt_inr_iff.mp h
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hpq⟩)
  · rintro ⟨z, hz⟩
    rcases Prod.Lex.lt_iff.mp hz with hidx | ⟨hidx, hy⟩
    · exact ⟨toLex (Sum.inl (toLex (⟨(ofLex z).1, hidx⟩, (ofLex z).2))), rfl⟩
    · refine ⟨toLex (Sum.inr ⟨(ofLex z).2, hy⟩), Subtype.ext ?_⟩
      exact Prod.ext hidx.symm rfl

/-- An upper cut consists of the current cell's suffix and all later cells. -/
noncomputable def upperProdCut {I : Type u} {B : Type v} [LinearOrder I] [LinearOrder B]
    (i : I) (x : B) :
    (Set.Ioi x ⊕ₗ (Set.Ioi i ×ₗ B)) ≃o Set.Ioi (toLex (i, x) : I ×ₗ B) := by
  let f : (Set.Ioi x ⊕ₗ (Set.Ioi i ×ₗ B)) → Set.Ioi (toLex (i, x) : I ×ₗ B) :=
    fun z => match ofLex z with
      | .inl y => ⟨toLex (i, y.val), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, y.property⟩)⟩
      | .inr p => ⟨toLex ((ofLex p).1.val, (ofLex p).2),
          Prod.Lex.lt_iff.mpr (Or.inl (ofLex p).1.property)⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f ?_) ?_
  · intro p q h
    rcases p with p | p <;> rcases q with q | q
    · have hpq : p < q := Sum.Lex.inl_lt_inl_iff.mp h
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hpq⟩)
    · exact Prod.Lex.lt_iff.mpr (Or.inl (ofLex q).1.property)
    · exact (Sum.Lex.not_inr_lt_inl h).elim
    · rcases Prod.Lex.lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h) with hidx | ⟨hidx, hy⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl hidx)
      · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg Subtype.val hidx, hy⟩)
  · rintro ⟨z, hz⟩
    rcases Prod.Lex.lt_iff.mp hz with hidx | ⟨hidx, hy⟩
    · exact ⟨toLex (Sum.inr (toLex (⟨(ofLex z).1, hidx⟩, (ofLex z).2))), rfl⟩
    · refine ⟨toLex (Sum.inl ⟨(ofLex z).2, hy⟩), Subtype.ext ?_⟩
      exact Prod.ext hidx rfl

end AFPadding

#print axioms AFPadding.lowerProdCut
#print axioms AFPadding.upperProdCut
