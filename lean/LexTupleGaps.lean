import LexMixedWitness

/-!
# The strict gaps of a tuple in a linear order

A Boolean pattern assigns to each old coordinate the side containing all
points of the gap. This handles unsorted tuples and repeated coordinates
without having to enumerate the distinct played points.
-/

namespace AFPadding

universe u

section LinearOrders

variable {ι A B : Type u} [LinearOrder A] [LinearOrder B]

/-- True selects the strict upper side; false selects the strict lower side. -/
def Side (s : Bool) (center point : A) : Prop :=
  if s then center < point else point < center

/-- A gap consists of points on prescribed strict sides of all played points. -/
def TupleGap (a : ι → A) (s : ι → Bool) :=
  {x : A // ∀ i, Side (s i) (a i) x}

instance (a : ι → A) (s : ι → Bool) : LinearOrder (TupleGap a s) :=
  inferInstanceAs (LinearOrder {x : A // ∀ i, Side (s i) (a i) x})

/-- Play a new coordinate at none, keeping old coordinates at some. -/
def ExtendTuple (a : ι → A) (x : A) : Option ι → A
  | none => x
  | some i => a i

/-- Equality and the strict order are both preserved by a legal terminal match. -/
def TupleMatch (a : ι → A) (b : ι → B) : Prop :=
  ∀ i j, (a i = a j ↔ b i = b j) ∧ (a i < a j ↔ b i < b j)

theorem TupleMatch.symm {a : ι → A} {b : ι → B} (h : TupleMatch a b) : TupleMatch b a :=
  fun i j => ⟨(h i j).1.symm, (h i j).2.symm⟩

theorem TupleMatch.extend {a : ι → A} {b : ι → B} (h : TupleMatch a b)
    {x : A} {y : B}
    (hs : ∀ i, (a i = x ↔ b i = y) ∧ (a i < x ↔ b i < y) ∧ (x < a i ↔ y < b i)) :
    TupleMatch (ExtendTuple a x) (ExtendTuple b y) := by
  intro i j
  cases i <;> cases j
  · simp [ExtendTuple]
  · rename_i j
    exact ⟨by simpa only [ExtendTuple, eq_comm] using (hs j).1, (hs j).2.2⟩
  · rename_i i
    exact ⟨(hs i).1, (hs i).2.1⟩
  · rename_i i j
    exact h i j

theorem side_ne {c x : A} {s : Bool} (h : Side s c x) : c ≠ x := by
  cases s
  · exact (show x < c from h).ne.symm
  · exact (show c < x from h).ne

theorem side_match {c x : A} {d y : B} {s : Bool}
    (h : Side s c x) (k : Side s d y) :
    (c = x ↔ d = y) ∧ (c < x ↔ d < y) ∧ (x < c ↔ y < d) := by
  have hn := side_ne h
  have kn := side_ne k
  cases s
  · have hx : x < c := h
    have ky : y < d := k
    simp [hn, kn, hx, ky, hx.not_gt, ky.not_gt]
  · have hx : c < x := h
    have ky : d < y := k
    simp [hn, kn, hx, ky, hx.not_gt, ky.not_gt]

theorem separated_side {c x z : A} {s t : Bool} (hne : s ≠ t)
    (hx : Side s c x) (hz : Side t c z) : Side t x z := by
  cases s <;> cases t
  · exact (hne rfl).elim
  · exact (show x < c from hx).trans (show c < z from hz)
  · exact (show z < c from hz).trans (show c < x from hx)
  · exact (hne rfl).elim

theorem opposite_side {c x : A} {s t : Bool} (hne : s ≠ t) (h : Side s c x) :
    ¬Side t c x := by
  cases s <;> cases t
  · exact (hne rfl).elim
  · exact (show x < c from h).not_gt
  · exact (show c < x from h).not_gt
  · exact (hne rfl).elim

/-- Forget the condition at the latest coordinate. -/
def forgetGap {a : ι → A} {x : A} {s : Option ι → Bool}
    (p : TupleGap (ExtendTuple a x) s) : TupleGap a (s ∘ some) :=
  ⟨p.val, fun i => p.property (some i)⟩

/-- If the latest test holds throughout a gap, it changes nothing. -/
def extendGapAll {a : ι → A} {x : A} {s : Option ι → Bool}
    (h : ∀ q : TupleGap a (s ∘ some), Side (s none) x q.val) :
    TupleGap (ExtendTuple a x) s ≃o TupleGap a (s ∘ some) where
  toFun := forgetGap
  invFun p := ⟨p.val, fun i => match i with | none => h p | some j => p.property j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- If the latest test is false throughout a gap, the new gap is empty. -/
theorem extendGapEmpty {a : ι → A} {x : A} {s : Option ι → Bool}
    (h : ∀ q : TupleGap a (s ∘ some), ¬ Side (s none) x q.val) :
    IsEmpty (TupleGap (ExtendTuple a x) s) :=
  ⟨fun p => h (forgetGap p) (p.property none)⟩

/-- A new upper gap obtained inside the played point's previous gap. -/
def extendGapUpper {a : ι → A} {s : Option ι → Bool}
    (p : TupleGap a (s ∘ some)) (h : s none = true) :
    TupleGap (ExtendTuple a p.val) s ≃o Set.Ioi p where
  toFun q := ⟨forgetGap q, by
    have hn := q.property none
    change Side (s none) p.val q.val at hn
    change p.val < q.val
    simpa [Side, h] using hn⟩
  invFun q := ⟨q.val.val, fun i => match i with
    | none => by
      change Side (s none) p.val q.val.val
      simpa [Side, h] using (show p.val < q.val.val from q.property)
    | some j => q.val.property j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A new lower gap obtained inside the played point's previous gap. -/
def extendGapLower {a : ι → A} {s : Option ι → Bool}
    (p : TupleGap a (s ∘ some)) (h : s none = false) :
    TupleGap (ExtendTuple a p.val) s ≃o Set.Iio p where
  toFun q := ⟨forgetGap q, by
    have hn := q.property none
    change Side (s none) p.val q.val at hn
    change q.val < p.val
    simpa [Side, h] using hn⟩
  invFun q := ⟨q.val.val, fun i => match i with
    | none => by
      change Side (s none) p.val q.val.val
      simpa [Side, h] using (show q.val.val < p.val from q.property)
    | some j => q.val.property j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Transport a gap along equality of the whole sign pattern. -/
def gapPatternCongr {a : ι → A} {s t : ι → Bool} (h : s = t) :
    TupleGap a s ≃o TupleGap a t := by
  subst t
  exact OrderIso.refl _

@[simp]
theorem gapPatternCongr_val {a : ι → A} {s t : ι → Bool} (h : s = t) (x : TupleGap a s) :
    (gapPatternCongr h x).val = x.val := by
  subst t
  rfl

/-- The terminal condition induces the required order isomorphism on the
suborders generated by the played points; its value on every play is fixed. -/
theorem TupleMatch.exists_rangeIso {a : ι → A} {b : ι → B} (h : TupleMatch a b) :
    ∃ e : Set.range a ≃o Set.range b, ∀ i : ι,
      e ⟨a i, Set.mem_range_self i⟩ = ⟨b i, Set.mem_range_self i⟩ := by
  classical
  let pick (x : Set.range a) : ι := Classical.choose x.property
  have hp (x : Set.range a) : a (pick x) = x.val := Classical.choose_spec x.property
  let f : Set.range a → Set.range b := fun x => ⟨b (pick x), Set.mem_range_self _⟩
  have hmono : StrictMono f := by
    intro x y hxy
    apply (h (pick x) (pick y)).2.mp
    rw [hp x, hp y]
    exact hxy
  have hmaps (i : ι) : f ⟨a i, Set.mem_range_self i⟩ = ⟨b i, Set.mem_range_self i⟩ := by
    apply Subtype.ext
    exact (h (pick ⟨a i, Set.mem_range_self i⟩) i).1.mp (hp _)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, ⟨i, rfl⟩⟩
    exact ⟨⟨a i, Set.mem_range_self i⟩, hmaps i⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hmono) hsurj, hmaps⟩

end LinearOrders

end AFPadding

#print axioms AFPadding.TupleMatch.extend
#print axioms AFPadding.TupleMatch.exists_rangeIso
#print axioms AFPadding.extendGapUpper
#print axioms AFPadding.extendGapLower
