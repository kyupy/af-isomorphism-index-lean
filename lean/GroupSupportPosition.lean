import OrderBatch
import TreeSupport

/-!
# Matching tree-group moves using finite order support

The tuple of already played group elements is lifted to the tree group of
the left order-tuple range. Its image on the right is computed via the
current order-range isomorphism. New order coordinates may be played in a
batch without changing any previous group matches.
-/

namespace AFGroupGame

open Ordinal AFPadding AFTreeSupport
open scoped Ordinal BigOperators

universe u

/-- The embedded additive group; the label sequence need not consist of primes
for the relabeling argument. -/
abbrev TreeG (p : ℕ → ℕ) (A : Type u) [LinearOrder A] :=
  ↥(treeGroup (α := A) p)

variable {A B C ι κ : Type u} [LinearOrder A] [LinearOrder B] [LinearOrder C]

private theorem mapGroup_comp (e : A ↪o B) (f : B ↪o C) (p : ℕ → ℕ) (x : TreeG p A) :
    relabelTreeGroup f p (relabelTreeGroup e p x) = relabelTreeGroup (e.trans f) p x :=
  Subtype.ext (relabel_comp e f x.val)

/-- The order embedding of the chosen order-coordinate range. -/
abbrev rangeEmb (a : ι → A) : Set.range a ↪o A :=
  OrderEmbedding.subtype (· ∈ Set.range a)

private def rangeInclusion (a : ι → A) (c : κ → A) (keep : ι → κ)
    (h : ∀ i, c (keep i) = a i) : Set.range a ↪o Set.range c where
  toFun x := ⟨x.val, by
    obtain ⟨i, hi⟩ := x.property
    exact ⟨keep i, (h i).trans hi⟩⟩
  inj' _ _ e := Subtype.ext (congrArg (fun t : Set.range c => t.val) e)
  map_rel_iff' := Iff.rfl

/-- An order isomorphism on the played points that sends each coordinate to its mate. -/
structure RangeMatch (a : ι → A) (b : ι → B) where
  iso : Set.range a ≃o Set.range b
  maps : ∀ i, iso ⟨a i, Set.mem_range_self i⟩ = ⟨b i, Set.mem_range_self i⟩

noncomputable def RangeMatch.ofAtomic {a : ι → A} {b : ι → B}
    (h : TupleMatch a b) : RangeMatch a b :=
  ⟨Classical.choose h.exists_rangeIso, Classical.choose_spec h.exists_rangeIso⟩

def RangeMatch.symm {a : ι → A} {b : ι → B} (m : RangeMatch a b) : RangeMatch b a :=
  ⟨m.iso.symm, fun i => m.iso.symm_apply_eq.mpr (m.maps i).symm⟩

/-- A larger order match is required to agree on all previously played points. -/
private theorem rangeMatch_extension {a : ι → A} {b : ι → B} {c : κ → A} {d : κ → B}
    (keep : ι → κ) (ha : ∀ i, c (keep i) = a i) (hb : ∀ i, d (keep i) = b i)
    (m : RangeMatch a b) (n : RangeMatch c d) :
    (rangeInclusion a c keep ha).trans n.iso.toOrderEmbedding =
      m.iso.toOrderEmbedding.trans (rangeInclusion b d keep hb) := by
  apply RelEmbedding.ext
  intro x
  obtain ⟨i, hi⟩ := x.property
  have hxi : x = ⟨a i, Set.mem_range_self i⟩ := Subtype.ext hi.symm
  have hc : rangeInclusion a c keep ha ⟨a i, Set.mem_range_self i⟩ =
      ⟨c (keep i), Set.mem_range_self (keep i)⟩ := Subtype.ext (ha i).symm
  have hd : rangeInclusion b d keep hb ⟨b i, Set.mem_range_self i⟩ =
      ⟨d (keep i), Set.mem_range_self (keep i)⟩ := Subtype.ext (hb i).symm
  rw [hxi]
  change n.iso (rangeInclusion a c keep ha ⟨a i, Set.mem_range_self i⟩) =
    rangeInclusion b d keep hb (m.iso ⟨a i, Set.mem_range_self i⟩)
  rw [hc, n.maps, m.maps, hd]

/-- The group tuple receives common support coordinates in two matched order ranges. -/
structure SupportPosition (p : ℕ → ℕ) (γ : Ordinal.{u})
    (g : κ → TreeG p A) (h : κ → TreeG p B) where
  I : Type u
  a : I → A
  b : I → B
  orderGame : DynamicEF (ω * γ) I a b
  matched : RangeMatch a b
  liftCoordinates : ∀ k : κ, ∃ x : TreeG p (Set.range a),
    relabelTreeGroup (rangeEmb a) p x = g k ∧
    relabelTreeGroup (matched.iso.toOrderEmbedding.trans (rangeEmb b)) p x = h k

/-- Integer linear relations are the atomic additive-group relations. -/
def GroupMatch {G H : Type u} [AddCommGroup G] [AddCommGroup H] (g : κ → G) (h : κ → H) : Prop :=
  ∀ (s : Finset κ) (m : κ → ℤ),
    (∑ i ∈ s, m i • g i) = 0 ↔ (∑ i ∈ s, m i • h i) = 0

private theorem map_sum_zero_iff {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Injective f)
    (v : κ → G) (s : Finset κ) (m : κ → ℤ) :
    (∑ i ∈ s, m i • f (v i)) = 0 ↔ (∑ i ∈ s, m i • v i) = 0 := by
  have he : (∑ i ∈ s, m i • f (v i)) = f (∑ i ∈ s, m i • v i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => (map_zsmul f (m i) (v i)).symm)
  rw [he, ← map_zero f]
  exact hf.eq_iff

/-- All integer linear relations are preserved and reflected on a supported tuple. -/
theorem SupportPosition.atomic {p : ℕ → ℕ} {γ : Ordinal.{u}}
    {g : κ → TreeG p A} {h : κ → TreeG p B}
    (st : SupportPosition p γ g h) : GroupMatch g h := by
  classical
  choose z hz using st.liftCoordinates
  intro s m
  let fA := relabelTreeGroup (rangeEmb st.a) p
  let fB := relabelTreeGroup (st.matched.iso.toOrderEmbedding.trans (rangeEmb st.b)) p
  have hA : Function.Injective fA := relabelTreeGroup_injective _ _
  have hB : Function.Injective fB := relabelTreeGroup_injective _ _
  have hl (i : κ) : fA (z i) = g i := (hz i).1
  have hr (i : κ) : fB (z i) = h i := (hz i).2
  simpa only [hl, hr] using (map_sum_zero_iff fA hA z s m).trans (map_sum_zero_iff fB hB z s m).symm

/-- Reverse a support position using the inverse isomorphism of the order ranges. -/
noncomputable def SupportPosition.symm {p : ℕ → ℕ} {γ : Ordinal.{u}}
    {g : κ → TreeG p A} {h : κ → TreeG p B}
    (st : SupportPosition p γ g h) : SupportPosition p γ h g where
  I := st.I
  a := st.b
  b := st.a
  orderGame := st.orderGame.symm
  matched := st.matched.symm
  liftCoordinates k := by
    obtain ⟨z, hl, hr⟩ := st.liftCoordinates k
    let e := st.matched.iso
    refine ⟨relabelTreeGroup e.toOrderEmbedding p z, ?_, ?_⟩
    · exact (mapGroup_comp _ _ _ _).trans hr
    · have he : e.toOrderEmbedding.trans (e.symm.toOrderEmbedding.trans (rangeEmb st.a)) =
          rangeEmb st.a := by
        apply RelEmbedding.ext
        intro w
        exact congrArg (rangeEmb st.a) (e.symm_apply_apply w)
      change relabelTreeGroup (e.symm.toOrderEmbedding.trans (rangeEmb st.a)) p
        (relabelTreeGroup e.toOrderEmbedding p z) = g k
      rw [mapGroup_comp, he]
      exact hl

/-- A single left group move can be answered using a finite batch of order moves. -/
theorem SupportPosition.left_move {p : ℕ → ℕ} {β γ : Ordinal.{u}}
    {g : κ → TreeG p A} {h : κ → TreeG p B}
    (st : SupportPosition p γ g h) (hb : β < γ) (x : TreeG p A) :
    ∃ y : TreeG p B,
      Nonempty (SupportPosition p β (ExtendTuple g x) (ExtendTuple h y)) := by
  classical
  obtain ⟨S, xS, hxS, hfull⟩ := exists_finite_lift p x.property
  obtain ⟨w⟩ := st.orderGame.playBatchOmega hb S.toList
  let n := RangeMatch.ofAtomic w.continuation.atomic
  have hcover : ∀ a, a ∈ S → a ∈ Set.range w.l :=
    fun a ha => w.covers a (Finset.mem_toList.mpr ha)
  let embS : ↥S ↪o Set.range w.l := Subtype.orderEmbedding hcover
  let znew := relabelTreeGroup embS p (⟨xS, hxS⟩ : TreeG p ↥S)
  let outB := n.iso.toOrderEmbedding.trans (rangeEmb w.r)
  let y := relabelTreeGroup outB p znew
  let embA := rangeInclusion st.a w.l w.keep w.keepL
  let embB := rangeInclusion st.b w.r w.keep w.keepR
  have comm : embA.trans n.iso.toOrderEmbedding =
      st.matched.iso.toOrderEmbedding.trans embB :=
    rangeMatch_extension w.keep w.keepL w.keepR st.matched n
  have commA : embA.trans (rangeEmb w.l) = rangeEmb st.a := by
    apply RelEmbedding.ext
    intro a
    rfl
  have commB : embA.trans outB = st.matched.iso.toOrderEmbedding.trans (rangeEmb st.b) := by
    apply RelEmbedding.ext
    intro a
    exact congrArg (fun z : Set.range w.r => z.val)
      (congrArg (fun e : Set.range st.a ↪o Set.range w.r => e a) comm)
  have hxnew : relabelTreeGroup (rangeEmb w.l) p znew = x := by
    have hc : embS.trans (rangeEmb w.l) = OrderEmbedding.subtype (· ∈ S) := by
      apply RelEmbedding.ext
      intro a
      rfl
    change relabelTreeGroup (rangeEmb w.l) p (relabelTreeGroup embS p ⟨xS, hxS⟩) = x
    rw [mapGroup_comp, hc]
    exact Subtype.ext hfull
  refine ⟨y, ⟨⟨w.J, w.l, w.r, w.continuation, n, ?_⟩⟩⟩
  intro k
  cases k with
  | none => exact ⟨znew, hxnew, rfl⟩
  | some k =>
    obtain ⟨z, hzA, hzB⟩ := st.liftCoordinates k
    refine ⟨relabelTreeGroup embA p z, ?_, ?_⟩
    · change relabelTreeGroup (rangeEmb w.l) p (relabelTreeGroup embA p z) = g k
      rw [mapGroup_comp, commA]
      exact hzA
    · change relabelTreeGroup outB p (relabelTreeGroup embA p z) = h k
      rw [mapGroup_comp, commB]
      exact hzB

/-- The same finite-support response with the two groups reversed. -/
theorem SupportPosition.right_move {p : ℕ → ℕ} {β γ : Ordinal.{u}}
    {g : κ → TreeG p A} {h : κ → TreeG p B}
    (st : SupportPosition p γ g h) (hb : β < γ) (y : TreeG p B) :
    ∃ x : TreeG p A,
      Nonempty (SupportPosition p β (ExtendTuple g x) (ExtendTuple h y)) := by
  obtain ⟨x, ⟨r⟩⟩ := st.symm.left_move hb y
  exact ⟨x, ⟨r.symm⟩⟩

end AFGroupGame

#print axioms AFGroupGame.SupportPosition.atomic
#print axioms AFGroupGame.SupportPosition.left_move
#print axioms AFGroupGame.SupportPosition.right_move
