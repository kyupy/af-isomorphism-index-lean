import LexMixedCuts

/-!
# Local response for arbitrary lexicographic index orders

At a smaller ordinal budget, either cut of a played point is matched by a cut
of a single reply. The witness relation uses actual linear orders and cuts,
not only ordinals. No well-foundedness of the index order is assumed.
-/

namespace AFPadding

open Ordinal
open scoped Ordinal

universe u

/-- The index order has a least point. -/
def HasLeastIndex (I : Type u) [LinearOrder I] : Prop :=
  ∃ i : I, ∀ j : I, i ≤ j

/-- Mixed gaps have least-bearing index orders and the same tail. -/
structure MixedWitness (β : Ordinal.{u}) (A B : Type u) [LinearOrder A] [LinearOrder B] where
  I : Type u
  J : Type u
  T : Type u
  [ordI : LinearOrder I]
  [ordJ : LinearOrder J]
  [ordT : LinearOrder T]
  leastI : HasLeastIndex I
  leastJ : HasLeastIndex J
  left : A ≃o MixedWith I β T
  right : B ≃o MixedWith J β T

attribute [instance] MixedWitness.ordI MixedWitness.ordJ MixedWitness.ordT

/-- Gaps are isomorphic, or represented by mixed gaps at the stated budget. -/
def RelatedCuts (β : Ordinal.{u}) (A B : Type u) [LinearOrder A] [LinearOrder B] : Prop :=
  Nonempty (A ≃o B) ∨ Nonempty (MixedWitness β A B)

theorem RelatedCuts.symm {β : Ordinal.{u}} {A B : Type u} [LinearOrder A] [LinearOrder B]
    (h : RelatedCuts β A B) : RelatedCuts β B A := by
  rcases h with he | hp
  · obtain ⟨e⟩ := he
    exact Or.inl ⟨e.symm⟩
  · obtain ⟨p⟩ := hp
    exact Or.inr ⟨⟨p.J, p.I, p.T, p.leastJ, p.leastI, p.right, p.left⟩⟩

theorem RelatedCuts.congr {β : Ordinal.{u}} {A B A' B' : Type u}
    [LinearOrder A] [LinearOrder B] [LinearOrder A'] [LinearOrder B']
    (h : RelatedCuts β A B) (e : A' ≃o A) (f : B' ≃o B) : RelatedCuts β A' B' := by
  rcases h with hg | hp
  · obtain ⟨g⟩ := hg
    exact Or.inl ⟨e.trans (g.trans f.symm)⟩
  · obtain ⟨p⟩ := hp
    exact Or.inr ⟨⟨p.I, p.J, p.T, p.leastI, p.leastJ, e.trans p.left, f.trans p.right⟩⟩

theorem relatedMixed {β : Ordinal.{u}} {I J T : Type u}
    [LinearOrder I] [LinearOrder J] [LinearOrder T]
    (hi : HasLeastIndex I) (hj : HasLeastIndex J) :
    RelatedCuts β (MixedWith I β T) (MixedWith J β T) :=
  Or.inr ⟨⟨I, J, T, hi, hj, OrderIso.refl _, OrderIso.refl _⟩⟩

private noncomputable def cellFirst (γ : Ordinal.{u}) : Cell γ :=
  Ordinal.ToType.mk ⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos⟩

private theorem cellFirst_le (γ : Ordinal.{u}) (x : Cell γ) : cellFirst γ ≤ x := by
  unfold cellFirst
  rw [← Ordinal.ToType.mk.apply_symm_apply x]
  exact Ordinal.ToType.mk.monotone (show (0 : Ordinal.{u}) ≤ _ from zero_le)

private theorem first_of_finer_blocks {I : Type u} [LinearOrder I]
    (γ : Ordinal.{u}) (hi : HasLeastIndex I) :
    HasLeastIndex (Blocks I γ) := by
  obtain ⟨i, hi⟩ := hi
  refine ⟨toLex (i, cellFirst γ), fun x => ?_⟩
  rcases lt_or_eq_of_le (hi (ofLex x).1) with h | h
  · exact Prod.Lex.le_iff.mpr (Or.inl h)
  · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, cellFirst_le γ _⟩)

theorem relatedMixed_shrink {β γ : Ordinal.{u}} {I J T : Type u}
    [LinearOrder I] [LinearOrder J] [LinearOrder T]
    (h : β ≤ γ) (hi : HasLeastIndex I) (hj : HasLeastIndex J) :
    RelatedCuts β (MixedWith I γ T) (MixedWith J γ T) :=
  (relatedMixed (β := β) (T := T) (first_of_finer_blocks (γ - β) hi)
    (first_of_finer_blocks (γ - β) hj)).congr
      (reblockWith I T h) (reblockWith J T h)

private theorem cutIndex_least {I : Type u} [LinearOrder I] {x : I}
    (hi : HasLeastIndex I) (h : Nonempty (Set.Iio x)) : HasLeastIndex (Set.Iio x) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j⟩ := h
  exact ⟨⟨i, (hi j.val).trans_lt j.property⟩, fun k => hi k.val⟩

private theorem prefixBlocked_related {β : Ordinal.{u}} {I J T : Type u}
    [LinearOrder I] [LinearOrder J] [LinearOrder T] {i : I} {j : J}
    (hi : HasLeastIndex I) (hj : HasLeastIndex J)
    (h : Nonempty (Set.Iio i) ↔ Nonempty (Set.Iio j)) :
    RelatedCuts β (MixedWith (Set.Iio i) β T) (MixedWith (Set.Iio j) β T) := by
  classical
  by_cases hn : Nonempty (Set.Iio i)
  · exact relatedMixed (cutIndex_least hi hn) (cutIndex_least hj (h.mp hn))
  · let emptyI : IsEmpty (Blocks (Set.Iio i) β) := ⟨fun x => hn ⟨(ofLex x).1⟩⟩
    let emptyJ : IsEmpty (Blocks (Set.Iio j) β) := ⟨fun x => hn (h.mpr ⟨(ofLex x).1⟩)⟩
    exact Or.inl ⟨OrderIso.emptySumLex.trans OrderIso.emptySumLex.symm⟩

private theorem leastAfterCut {I : Type u} [LinearOrder I] (i : I) :
    HasLeastIndex (PUnit.{u + 1} ⊕ₗ Set.Ioi i) := by
  refine ⟨lexLeft PUnit.unit, fun q => ?_⟩
  rcases q with q | q
  · cases q
    exact le_rfl
  · exact Sum.Lex.inl_le_inr _ _

private theorem fineIndex_reply {J : Type u} [LinearOrder J] {δ : Ordinal.{u}}
    (hδ : δ ≠ 0) (hj : HasLeastIndex J) (p : Prop) :
    ∃ j : Blocks J δ, p ↔ Nonempty (Set.Iio j) := by
  classical
  obtain ⟨j, hj⟩ := hj
  let j₀ : Blocks J δ := toLex (j, cellFirst δ)
  have hleast (k : Blocks J δ) : j₀ ≤ k := by
    rcases lt_or_eq_of_le (hj (ofLex k).1) with h | h
    · exact Prod.Lex.le_iff.mpr (Or.inl h)
    · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, cellFirst_le δ _⟩)
  by_cases hp : p
  · let second : Cell δ :=
      Ordinal.ToType.mk ⟨1, Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0, hδ⟩⟩
    let j₁ : Blocks J δ := toLex (j, second)
    have h01 : j₀ < j₁ := by
      apply Prod.Lex.lt_iff.mpr
      refine Or.inr ⟨rfl, ?_⟩
      exact Ordinal.ToType.mk.strictMono (show (0 : Ordinal.{u}) < 1 from zero_lt_one)
    exact ⟨j₁, fun _ => ⟨⟨j₀, h01⟩⟩, fun _ => hp⟩
  · exact ⟨j₀, fun h => (hp h).elim, fun ⟨z⟩ => (z.property.not_ge (hleast z.val)).elim⟩

/-- A mixed pair on arbitrary least-bearing index orders admits a reply
preserving the two new gap relations simultaneously. -/
theorem mixedLocalMove {β γ : Ordinal.{u}} {I J T : Type u}
    [LinearOrder I] [LinearOrder J] [LinearOrder T]
    (h : β < γ) (hi : HasLeastIndex I) (hj : HasLeastIndex J)
    (x : MixedWith I γ T) :
    ∃ y : MixedWith J γ T,
      RelatedCuts β (Set.Iio x) (Set.Iio y) ∧ RelatedCuts β (Set.Ioi x) (Set.Ioi y) := by
  rcases x with p | t
  · let eI := reblockWith I T h.le
    let eJ := reblockWith J T h.le
    let pFine := reblockBlocks I h.le p
    let i := (ofLex pFine).1
    let z := (ofLex pFine).2
    have hδ : γ - β ≠ 0 := Ordinal.sub_ne_zero_iff_lt.mpr h
    obtain ⟨j, hpair⟩ := fineIndex_reply hδ hj (Nonempty (Set.Iio i))
    let qFine : Blocks (Blocks J (γ - β)) β := toLex (j, z)
    let q := (reblockBlocks J h.le).symm qFine
    let y : MixedWith J γ T := lexLeft q
    have eX : eI (lexLeft p) = lexLeft (B := T) (toLex (i, z)) := rfl
    have eY : eJ y = lexLeft (B := T) qFine := by
      change lexLeft (B := T) (reblockBlocks J h.le q) = lexLeft (B := T) qFine
      rw [show reblockBlocks J h.le q = qFine from (reblockBlocks J h.le).apply_symm_apply _]
    have loX : Set.Iio (lexLeft (B := T) p) ≃o MixedWith (Set.Iio i) β (Set.Iio z) := by
      have c := lowerCutCongr eI (lexLeft p)
      rw [eX] at c
      exact c.trans (lowerMixedBulk T i z).symm
    have loY : Set.Iio y ≃o MixedWith (Set.Iio j) β (Set.Iio z) := by
      have c := lowerCutCongr eJ y
      rw [eY] at c
      exact c.trans (lowerMixedBulk T j z).symm
    have hγ : γ ≠ 0 := ne_of_gt ((show (0 : Ordinal.{u}) ≤ β from zero_le).trans_lt h)
    have highX := (upperMixedBulk T hγ (ofLex p).1 (ofLex p).2).symm
    have highY := (upperMixedBulk T hγ (ofLex q).1 (ofLex q).2).symm
    exact ⟨y, (prefixBlocked_related (first_of_finer_blocks _ hi) (first_of_finer_blocks _ hj) hpair).congr
       loX loY,
      (relatedMixed_shrink h.le (leastAfterCut (ofLex p).1) (leastAfterCut (ofLex q).1)).congr
        highX highY⟩
  · refine ⟨lexRight t, ?_, ?_⟩
    · exact (relatedMixed_shrink h.le hi hj).congr (lowerSumRight t).symm (lowerSumRight t).symm
    · exact Or.inl ⟨(upperSumRight t).symm.trans (upperSumRight t)⟩

/-- The mixed-cut relation gives a local move on any isomorphic representatives. -/
theorem relatedCuts_move {β γ : Ordinal.{u}} {A B : Type u}
    [LinearOrder A] [LinearOrder B] (h : β < γ) (p : RelatedCuts γ A B) (x : A) :
    ∃ y : B, RelatedCuts β (Set.Iio x) (Set.Iio y) ∧ RelatedCuts β (Set.Ioi x) (Set.Ioi y) := by
  rcases p with he | hp
  · obtain ⟨e⟩ := he
    exact ⟨e x, Or.inl ⟨lowerCutCongr e x⟩, Or.inl ⟨upperCutCongr e x⟩⟩
  · obtain ⟨p⟩ := hp
    obtain ⟨y, hl, hu⟩ := mixedLocalMove h p.leastI p.leastJ (p.left x)
    let y' := p.right.symm y
    have hb : p.right y' = y := p.right.apply_symm_apply y
    have lo := lowerCutCongr p.right y'
    have up := upperCutCongr p.right y'
    rw [hb] at lo up
    exact ⟨y', hl.congr (lowerCutCongr p.left x) lo, hu.congr (upperCutCongr p.left x) up⟩

/-- Two-sided closure of the mixed relation. -/
theorem relatedCuts_back_and_forth {β γ : Ordinal.{u}} {A B : Type u}
    [LinearOrder A] [LinearOrder B] (h : β < γ) (p : RelatedCuts γ A B) :
    (∀ x : A, ∃ y : B, RelatedCuts β (Set.Iio x) (Set.Iio y) ∧
      RelatedCuts β (Set.Ioi x) (Set.Ioi y)) ∧
    (∀ y : B, ∃ x : A, RelatedCuts β (Set.Iio x) (Set.Iio y) ∧
      RelatedCuts β (Set.Ioi x) (Set.Ioi y)) := by
  refine ⟨relatedCuts_move h p, fun y => ?_⟩
  obtain ⟨x, hl, hu⟩ := relatedCuts_move h p.symm y
  exact ⟨x, hl.symm, hu.symm⟩

end AFPadding

#print axioms AFPadding.mixedLocalMove
#print axioms AFPadding.relatedCuts_back_and_forth
