import LexTupleGaps

/-!
# Dynamic ordinal back-and-forth for padded linear orders

The game uses the decreasing ordinal clock of Games on AF-Algebras,
Definition 2.1, specialized to the discrete signature of a linear order.
At zero, equality and strict order of the played tuple must match.
-/

namespace AFPadding

open Ordinal
open scoped Ordinal

universe u

section Position

variable {A B ι : Type u} [LinearOrder A] [LinearOrder B]

theorem RelatedCuts.lowerRank {β γ : Ordinal.{u}} (h : β ≤ γ)
    (p : RelatedCuts γ A B) : RelatedCuts β A B := by
  rcases p with e | p
  · exact Or.inl e
  · obtain ⟨p⟩ := p
    exact (relatedMixed_shrink h p.leastI p.leastJ).congr p.left p.right

/-- A tuple match whose corresponding strict gaps are related at the remaining rank. -/
structure TuplePosition (γ : Ordinal.{u}) (a : ι → A) (b : ι → B) : Prop where
  atomic : TupleMatch a b
  gaps : ∀ s : ι → Bool, RelatedCuts γ (TupleGap a s) (TupleGap b s)

theorem TuplePosition.symm {γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (p : TuplePosition γ a b) : TuplePosition γ b a :=
  ⟨p.atomic.symm, fun s => (p.gaps s).symm⟩

private theorem forcedExtension {β : Ordinal.{u}} {a : ι → A} {b : ι → B}
    {x : A} {y : B} (s : Option ι → Bool) (t : Bool)
    (p : RelatedCuts β (TupleGap a (s ∘ some)) (TupleGap b (s ∘ some)))
    (ha : ∀ q : TupleGap a (s ∘ some), Side t x q.val)
    (hb : ∀ q : TupleGap b (s ∘ some), Side t y q.val) :
    RelatedCuts β (TupleGap (ExtendTuple a x) s) (TupleGap (ExtendTuple b y) s) := by
  by_cases h : s none = t
  · exact p.congr (extendGapAll (fun q => h.symm ▸ ha q))
      (extendGapAll (fun q => h.symm ▸ hb q))
  · let emptyA := extendGapEmpty (fun q => opposite_side (Ne.symm h) (ha q))
    let emptyB := extendGapEmpty (fun q => opposite_side (Ne.symm h) (hb q))
    exact Or.inl ⟨OrderIso.ofRelIsoLT (RelIso.relIsoOfIsEmpty _ _)⟩

/-- A move from the left at a smaller rank can be answered with the invariant intact. -/
theorem TuplePosition.left_move {β γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (p : TuplePosition γ a b) (h : β < γ) (x : A) :
    ∃ y : B, TuplePosition β (ExtendTuple a x) (ExtendTuple b y) := by
  classical
  by_cases hrep : ∃ i : ι, a i = x
  · obtain ⟨i, rfl⟩ := hrep
    refine ⟨b i, ?_, ?_⟩
    · exact p.atomic.extend (fun j => ⟨(p.atomic j i).1, (p.atomic j i).2, (p.atomic i j).2⟩)
    · intro s
      exact forcedExtension s (s (some i)) ((p.gaps (s ∘ some)).lowerRank h.le)
        (fun q => q.property i) (fun q => q.property i)
  · let q : ι → Bool := fun i => decide (a i < x)
    have hx (i : ι) : Side (q i) (a i) x := by
      by_cases hi : a i < x
      · simp [q, Side, hi]
      · have hi' : x < a i :=
          lt_of_le_of_ne (le_of_not_gt hi) (fun e => hrep ⟨i, e.symm⟩)
        simpa [q, Side, hi] using hi'
    let xq : TupleGap a q := ⟨x, hx⟩
    obtain ⟨y, hl, hu⟩ := relatedCuts_move h (p.gaps q) xq
    refine ⟨y.val, p.atomic.extend (fun i => side_match (hx i) (y.property i)), ?_⟩
    intro s
    by_cases hsame : s ∘ some = q
    · let eX := gapPatternCongr (a := a) hsame
      let eY := gapPatternCongr (a := b) hsame
      let x' := eX.symm xq
      let y' := eY.symm y
      have ex : eX x' = xq := eX.apply_symm_apply xq
      have ey : eY y' = y := eY.apply_symm_apply y
      have hx' : x'.val = x := by
        calc
          x'.val = (eX x').val := (gapPatternCongr_val hsame x').symm
          _ = x := congrArg Subtype.val ex
      have hy' : y'.val = y.val := by
        calc
          y'.val = (eY y').val := (gapPatternCongr_val hsame y').symm
          _ = y.val := congrArg Subtype.val ey
      have htransport :
          RelatedCuts β (TupleGap (ExtendTuple a x'.val) s) (TupleGap (ExtendTuple b y'.val) s) =
            RelatedCuts β (TupleGap (ExtendTuple a x) s) (TupleGap (ExtendTuple b y.val) s) :=
        congrArg₂
          (fun ax by' => RelatedCuts β (TupleGap (ExtendTuple a ax) s) (TupleGap (ExtendTuple b by') s))
          hx' hy'
      cases hs : s none
      · have lX := lowerCutCongr eX x'
        have lY := lowerCutCongr eY y'
        rw [ex] at lX
        rw [ey] at lY
        exact htransport.mp
          (hl.congr (extendGapLower x' hs |>.trans lX) (extendGapLower y' hs |>.trans lY))
      · have uX := upperCutCongr eX x'
        have uY := upperCutCongr eY y'
        rw [ex] at uX
        rw [ey] at uY
        exact htransport.mp
          (hu.congr (extendGapUpper x' hs |>.trans uX) (extendGapUpper y' hs |>.trans uY))
    · obtain ⟨i, hi⟩ : ∃ i, (s ∘ some) i ≠ q i :=
        not_forall.mp (fun e => hsame (funext e))
      exact forcedExtension s (s (some i)) ((p.gaps (s ∘ some)).lowerRank h.le)
        (fun z => separated_side (Ne.symm hi) (hx i) (z.property i))
        (fun z => separated_side (Ne.symm hi) (y.property i) (z.property i))

/-- Symmetric response to a move from the right. -/
theorem TuplePosition.right_move {β γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (p : TuplePosition γ a b) (h : β < γ) (y : B) :
    ∃ x : A, TuplePosition β (ExtendTuple a x) (ExtendTuple b y) := by
  obtain ⟨x, q⟩ := p.symm.left_move h y
  exact ⟨x, q.symm⟩

/-- Before any moves, there is a single whole-order gap. -/
theorem emptyPosition {γ : Ordinal.{u}} (p : RelatedCuts γ A B) :
    TuplePosition γ (PEmpty.elim : PEmpty.{u + 1} → A)
      (PEmpty.elim : PEmpty.{u + 1} → B) := by
  refine ⟨fun i => i.elim, fun s => ?_⟩
  let eA : TupleGap (PEmpty.elim : PEmpty.{u + 1} → A) s ≃o A :=
    ⟨⟨Subtype.val, fun x => ⟨x, fun i => i.elim⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  let eB : TupleGap (PEmpty.elim : PEmpty.{u + 1} → B) s ≃o B :=
    ⟨⟨Subtype.val, fun x => ⟨x, fun i => i.elim⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  exact p.congr eA eB

/-- Winning continuation for the decreasing-ordinal game on linear orders.
At rank zero, the played points induce an isomorphism of their induced
linear orders exactly when all equalities and order comparisons agree. -/
def DynamicEF (γ : Ordinal.{u}) (ι : Type u) (a : ι → A) (b : ι → B) : Prop :=
  (γ = 0 → TupleMatch a b) ∧ ∀ β < γ,
    (∀ x : A, ∃ y : B, DynamicEF β (Option ι) (ExtendTuple a x) (ExtendTuple b y)) ∧
    (∀ y : B, ∃ x : A, DynamicEF β (Option ι) (ExtendTuple a x) (ExtendTuple b y))
termination_by γ

/-- The invariant yields a winning continuation at the current clock value. -/
theorem TuplePosition.dynamicEF (γ : Ordinal.{u}) (ι : Type u)
    (a : ι → A) (b : ι → B) (p : TuplePosition γ a b) : DynamicEF γ ι a b := by
  induction γ using WellFoundedLT.induction generalizing ι with
  | ind γ ih =>
    rw [DynamicEF]
    refine ⟨fun _ => p.atomic, fun β h => ⟨?_, ?_⟩⟩
    · intro x
      obtain ⟨y, p'⟩ := p.left_move h x
      exact ⟨y, ih β h (Option ι) _ _ p'⟩
    · intro y
      obtain ⟨x, p'⟩ := p.right_move h y
      exact ⟨x, ih β h (Option ι) _ _ p'⟩

end Position

/-- The full dynamic EF game from the empty tuple on padded linear orders. -/
theorem padded_dynamicEF {γ : Ordinal.{u}} {I J T : Type u}
    [LinearOrder I] [LinearOrder J] [LinearOrder T]
    (hi : HasLeastIndex I) (hj : HasLeastIndex J) :
    DynamicEF γ PEmpty (PEmpty.elim : PEmpty → MixedWith I γ T)
      (PEmpty.elim : PEmpty → MixedWith J γ T) :=
  (emptyPosition (relatedMixed hi hj)).dynamicEF γ PEmpty _ _

/-- The original padding theorem, with no added common tail. -/
theorem blocks_dynamicEF {γ : Ordinal.{u}} {I J : Type u}
    [LinearOrder I] [LinearOrder J] (hi : HasLeastIndex I) (hj : HasLeastIndex J) :
    DynamicEF γ PEmpty (PEmpty.elim : PEmpty → Blocks I γ)
      (PEmpty.elim : PEmpty → Blocks J γ) := by
  have p : RelatedCuts γ (Blocks I γ) (Blocks J γ) :=
    (relatedMixed (T := PEmpty.{u + 1}) hi hj).congr
      OrderIso.sumLexEmpty.symm OrderIso.sumLexEmpty.symm
  exact (emptyPosition p).dynamicEF γ PEmpty _ _

end AFPadding

#print axioms AFPadding.TuplePosition.left_move
#print axioms AFPadding.TuplePosition.right_move
#print axioms AFPadding.padded_dynamicEF
#print axioms AFPadding.blocks_dynamicEF
