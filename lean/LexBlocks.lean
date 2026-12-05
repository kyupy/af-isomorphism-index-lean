import OrdinalPadding
import Mathlib.Order.Hom.Lex

/-!
# Lexicographic reblocking

These order isomorphisms use actual types of points. The outer block index is
an arbitrary linear order: no well-foundedness of it is assumed.
-/

namespace AFPadding

open Ordinal
open scoped Ordinal

universe u v w

/-- The points of an ordinal-sized cell. Using ToType keeps this in universe u. -/
abbrev Cell (γ : Ordinal.{u}) : Type u := (ω ^ γ).ToType

/-- An ordinal cell repeated over an arbitrary linear index order. -/
abbrev Blocks (I : Type v) (γ : Ordinal.{u}) : Type (max v u) := I ×ₗ Cell γ

/-- A bulk of repeated ordinal cells, followed by one common ordinal tail. -/
abbrev Mixed (I : Type v) (γ η : Ordinal.{u}) : Type (max v u) := Blocks I γ ⊕ₗ η.ToType

/-- The actual lexicographic reblocking of one ordinal cell. -/
noncomputable def reblockCell {β γ : Ordinal.{u}} (h : β ≤ γ) :
    Cell γ ≃o (Cell (γ - β) ×ₗ Cell β) := by
  apply OrderIso.ofRelIsoLT
  apply Nonempty.some
  apply Ordinal.type_eq.1
  simpa only [Cell, Ordinal.type_lt_prod_lex, Ordinal.type_toType] using reblock h

/-- The actual reblocking of a repeated cell, without a well-order assumption on I. -/
noncomputable def reblockBlocks (I : Type v) [LinearOrder I] {β γ : Ordinal.{u}} (h : β ≤ γ) :
    Blocks I γ ≃o Blocks (Blocks I (γ - β)) β :=
  (Prod.Lex.prodLexCongr (OrderIso.refl I) (reblockCell h)).trans
    (Prod.Lex.prodLexAssoc I (Cell (γ - β)) (Cell β)).symm

/-- Reblocking a mixed gap leaves the ordinal tail untouched. -/
noncomputable def reblockMixed (I : Type v) [LinearOrder I] {β γ : Ordinal.{u}}
    (η : Ordinal.{u}) (h : β ≤ γ) :
    Mixed I γ η ≃o Mixed (Blocks I (γ - β)) β η :=
  OrderIso.sumLexCongr (reblockBlocks I h) (OrderIso.refl η.ToType)

/-- Transport a strict lower cut along an order isomorphism. -/
def lowerCutCongr {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]
    (e : A ≃o B) (x : A) : Set.Iio x ≃o Set.Iio (e x) where
  toFun y := ⟨e y.val, e.strictMono y.property⟩
  invFun y := ⟨e.symm y.val, by
    calc
      e.symm y.val < e.symm (e x) := e.symm.strictMono y.property
      _ = x := e.symm_apply_apply x⟩
  left_inv y := by ext; exact e.symm_apply_apply _
  right_inv y := by ext; exact e.apply_symm_apply _
  map_rel_iff' := e.le_iff_le

/-- Transport a strict upper cut along an order isomorphism. -/
def upperCutCongr {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]
    (e : A ≃o B) (x : A) : Set.Ioi x ≃o Set.Ioi (e x) where
  toFun y := ⟨e y.val, e.strictMono y.property⟩
  invFun y := ⟨e.symm y.val, by
    calc
      x = e.symm (e x) := (e.symm_apply_apply x).symm
      _ < e.symm y.val := e.symm.strictMono y.property⟩
  left_inv y := by ext; exact e.symm_apply_apply _
  right_inv y := by ext; exact e.apply_symm_apply _
  map_rel_iff' := e.le_iff_le

/-- Flatten the upper cut taken inside a strict ordinal initial segment. -/
def flattenUpper {A : Type v} [LinearOrder A] {top : A} (x : Set.Iio top) :
    Set.Ioi x ≃o Set.Ioo x.val top where
  toFun y := ⟨y.val.val, y.property, y.val.property⟩
  invFun y := ⟨⟨y.val, y.property.2⟩, y.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The strict right tail of a nontrivial cell is order-isomorphic to the cell. -/
noncomputable def upperCellIso {γ : Ordinal.{u}} (hγ : γ ≠ 0) (x : Cell γ) :
    Set.Ioi x ≃o Cell γ := by
  let e : Cell γ ≃o Set.Iio (ω ^ γ) := Ordinal.ToType.mk.symm
  exact (upperCutCongr e x).trans
    ((flattenUpper (e x)).trans ((strictTailOrderIso hγ (e x).property).symm.trans e.symm))

end AFPadding

#print axioms AFPadding.reblockMixed
#print axioms AFPadding.upperCellIso
