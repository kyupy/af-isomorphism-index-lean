import AFHarrisonBlockLength

/-! Exact transfinite removal of the successive order minima. The
recursive rows use only earlier rows and the original strict order, not a
well-foundedness or ordinal-rank oracle. -/
namespace AFHarrisonRemoval

open Set AFHarrisonIntervalCore
open scoped Ordinal

variable {α β : Type} [LinearOrder α]

local instance : WellFoundedLT (wellFoundedPart α) :=
  wellFoundedPart_isWF

/-- Rank measured in the canonical full well-founded initial part. -/
noncomputable def predRank (a : α) (ha : a ∈ wellFoundedPart α) : Ordinal.{0} :=
  Ordinal.typein ((· < ·) : wellFoundedPart α → wellFoundedPart α → Prop) ⟨a,ha⟩

theorem predRank_lt_iff {a b : α} {ha : a ∈ wellFoundedPart α}
    {hb : b ∈ wellFoundedPart α} :
    predRank a ha < predRank b hb ↔ a < b :=
  Ordinal.typein_lt_typein ((· < ·) : wellFoundedPart α → wellFoundedPart α → Prop)

private def predecessorIso (a : α) (ha : a ∈ wellFoundedPart α) :
    ((· < ·) : Iio a → Iio a → Prop) ≃r
      Subrel ((· < ·) : wellFoundedPart α → wellFoundedPart α → Prop)
        (fun b => b < ⟨a,ha⟩) where
  toEquiv := {
    toFun := fun b => ⟨⟨b.val,ha.inv b.property⟩,b.property⟩
    invFun := fun b => ⟨b.val.val,b.property⟩
    left_inv := by rintro ⟨_,_⟩; rfl
    right_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl }
  map_rel_iff' := Iff.rfl

/-- Rank equals the order type of the actual strict predecessor interval
in the original order, including when that original order is ill-founded. -/
theorem predRank_eq_predecessorType (a : α) (ha : a ∈ wellFoundedPart α) :
    let _ : WellFoundedLT (Iio a) := ⟨fun b => InvImage.accessible Subtype.val (ha.inv b.property)⟩
    predRank a ha = typeLT (Iio a) := by
  let _ : WellFoundedLT (Iio a) := ⟨fun b => InvImage.accessible Subtype.val (ha.inv b.property)⟩
  change predRank a ha = typeLT (Iio a)
  unfold predRank
  rw [← Ordinal.type_subrel]
  exact (predecessorIso a ha).ordinalType_congr.symm

private theorem all_pred_rank_lt_iff (a : α) (ha : a ∈ wellFoundedPart α) (δ : Ordinal.{0}) :
    (∀ b : α, ∀ hb : b < a, predRank b (ha.inv hb) < δ) ↔ predRank a ha ≤ δ := by
  constructor
  · intro h
    by_contra hle
    have hlt := lt_of_not_ge hle
    have hfull : δ < typeLT (wellFoundedPart α) :=
      hlt.trans (Ordinal.typein_lt_type ((· < ·) : wellFoundedPart α → wellFoundedPart α → Prop)
        ⟨a,ha⟩)
    obtain ⟨b,hb⟩ := Ordinal.typein_surj
      ((· < ·) : wellFoundedPart α → wellFoundedPart α → Prop) hfull
    change predRank b.val b.property = δ at hb
    have hba : b.val < a := predRank_lt_iff.mp (hb.symm ▸ hlt)
    exact (h b.val hba).ne hb
  · intro h b hb
    exact (predRank_lt_iff.mpr hb).trans_le h

/-- Purely operational: all original strict predecessors have already
been removed, but the point itself has not been removed. -/
def residualMin (D : Set α) : Set α :=
  {a | a ∉ D ∧ ∀ b : α, b < a → b ∈ D}

def rankCut (δ : Ordinal.{0}) : Set α :=
  {a | ∃ ha : a ∈ wellFoundedPart α, predRank a ha < δ}

theorem residualMin_rankCut (δ : Ordinal.{0}) (a : α) :
    a ∈ residualMin (rankCut δ) ↔ ∃ ha : a ∈ wellFoundedPart α, predRank a ha = δ := by
  constructor
  · rintro ⟨hnot,hprev⟩
    let ha : a ∈ wellFoundedPart α :=
      Acc.intro a fun b hb => (hprev b hb).choose
    have hup : predRank a ha ≤ δ := (all_pred_rank_lt_iff a ha δ).mp
      (fun b hb => (hprev b hb).choose_spec)
    have hdown : δ ≤ predRank a ha := le_of_not_gt (fun h => hnot ⟨ha,h⟩)
    exact ⟨ha,le_antisymm hup hdown⟩
  · rintro ⟨ha,h⟩
    refine ⟨fun ⟨_,hlt⟩ => (lt_irrefl δ) (h ▸ hlt),fun b hb => ?_⟩
    exact ⟨ha.inv hb,h ▸ (predRank_lt_iff.mpr hb : predRank b (ha.inv hb) < predRank a ha)⟩

section Rows

variable (s : β → β → Prop) [IsWellOrder β s]

/-- A new row queries only the join of earlier rows along s. The equation
is stated on the actual index type, so accepted computable names of a fixed
well-order can be used directly without a separate ordinal notation type. -/
noncomputable def row (t : β) : Set α :=
  (IsWellOrder.wf (r := s)).fix (C := fun _ => Set α)
    (fun t earlier => residualMin {a | ∃ j : β, ∃ h : s j t, a ∈ earlier j h}) t

def priorRows (t : β) : Set α := {a | ∃ j : β, s j t ∧ a ∈ row s j}

def removed : Set α := {a | ∃ j : β, a ∈ row s j}

theorem row_eq (t : β) : (row s t : Set α) = residualMin (priorRows s t) := by
  unfold row
  rw [WellFounded.fix_eq]
  congr 1
  ext a
  simp only [priorRows,row,mem_ofPred_eq,exists_prop]

/-- No less-than-δ rank fact is assumed to define the rows. It is derived
by induction from the actual transfinite minimum-removal recursion. -/
theorem row_exact (t : β) (a : α) :
    a ∈ row s t ↔ ∃ ha : a ∈ wellFoundedPart α, predRank a ha = Ordinal.typein s t := by
  revert a
  apply (IsWellOrder.wf (r := s)).induction t
  intro t ih a
  have hprior : (priorRows s t : Set α) = rankCut (Ordinal.typein s t) := by
    ext b
    constructor
    · rintro ⟨j,hjt,hbj⟩
      obtain ⟨hb,heq⟩ := (ih j hjt b).mp hbj
      exact ⟨hb,heq.symm ▸ (Ordinal.typein_lt_typein s).mpr hjt⟩
    · rintro ⟨hb,hlt⟩
      obtain ⟨j,hj⟩ := Ordinal.typein_surj s (hlt.trans (Ordinal.typein_lt_type s t))
      have hjt : s j t := (Ordinal.typein_lt_typein s).mp (hj.symm ▸ hlt)
      exact ⟨j,hjt,(ih j hjt b).mpr ⟨hb,hj.symm⟩⟩
  rw [row_eq, hprior, residualMin_rankCut]

theorem priorRows_exact (t : β) :
    (priorRows s t : Set α) = rankCut (Ordinal.typein s t) := by
  ext b
  constructor
  · rintro ⟨j,hjt,hbj⟩
    obtain ⟨hb,heq⟩ := (row_exact s j b).mp hbj
    exact ⟨hb,heq.symm ▸ (Ordinal.typein_lt_typein s).mpr hjt⟩
  · rintro ⟨hb,hlt⟩
    obtain ⟨j,hj⟩ := Ordinal.typein_surj s (hlt.trans (Ordinal.typein_lt_type s t))
    have hjt : s j t := (Ordinal.typein_lt_typein s).mp (hj.symm ▸ hlt)
    exact ⟨j,hjt,(row_exact s j b).mpr ⟨hb,hj.symm⟩⟩

theorem removed_exact : (removed s : Set α) = rankCut (Ordinal.type s) := by
  ext a
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨ha,heq⟩ := (row_exact s j a).mp hj
    exact ⟨ha,heq.symm ▸ Ordinal.typein_lt_type s j⟩
  · rintro ⟨ha,hlt⟩
    obtain ⟨j,hj⟩ := Ordinal.typein_surj s hlt
    exact ⟨j,(row_exact s j a).mpr ⟨ha,hj.symm⟩⟩

theorem removed_downward {a b : α} (ha : a ∈ removed s) (hba : b ≤ a) :
    b ∈ removed s := by
  rw [removed_exact] at ha ⊢
  obtain ⟨haa,h⟩ := ha
  rcases hba.eq_or_lt with e | l
  · exact e ▸ ⟨haa,h⟩
  · exact ⟨haa.inv l,(predRank_lt_iff.mpr l).trans h⟩

/-- The whole order embeds into the stage order exactly when the removal
process exhausts it. This includes empty orders and empty stage orders. -/
theorem removed_all_iff_embeds :
    (∀ a : α, a ∈ removed s) ↔
      Nonempty (((· < ·) : α → α → Prop) ↪r s) := by
  classical
  constructor
  · intro h
    let f : α → β := fun a => (h a).choose
    have hf (a : α) : a ∈ row s (f a) := (h a).choose_spec
    have hr (a : α) : ∃ ha : a ∈ wellFoundedPart α,
        predRank a ha = Ordinal.typein s (f a) := (row_exact s (f a) a).mp (hf a)
    have hm (a b : α) : s (f a) (f b) ↔ a < b := by
      obtain ⟨ha,ea⟩ := hr a
      obtain ⟨hb,eb⟩ := hr b
      rw [← Ordinal.typein_lt_typein s (a := f a) (b := f b),← ea,← eb]
      exact predRank_lt_iff
    refine ⟨{toEmbedding := {toFun := f, inj' := ?_}, map_rel_iff' := fun {a b} => hm a b}⟩
    intro a b h
    rcases lt_trichotomy a b with l | e | l
    · exact (irrefl_of s (f b) (h ▸ (hm a b).mpr l)).elim
    · exact e
    · exact (irrefl_of s (f b) (h ▸ (hm b a).mpr l)).elim
  · rintro ⟨e⟩ a
    let _ : WellFoundedLT α := e.wellFounded'
    rw [removed_exact]
    have ha : a ∈ wellFoundedPart α := WellFounded.apply wellFounded_lt a
    have hh : predRank a ha < typeLT α := by
      have hr : Ordinal.typein ((· < ·) : α → α → Prop) a = predRank a ha := by
        rw [← Ordinal.type_Iio_lt]
        exact (predRank_eq_predecessorType a ha).symm
      exact hr ▸ Ordinal.typein_lt_type ((· < ·) : α → α → Prop) a
    exact ⟨ha,hh.trans_le (Ordinal.type_le_iff'.mpr ⟨e⟩)⟩

/-- Most economical query: if an original order has a greatest point,
that point's removal decides whether the entire order embeds. -/
theorem top_removed_iff_embeds (a : α) (hTop : ∀ x : α, x ≤ a) :
    a ∈ removed s ↔ Nonempty (((· < ·) : α → α → Prop) ↪r s) := by
  rw [← removed_all_iff_embeds s]
  exact ⟨fun h x => removed_downward s h (hTop x),fun h => h a⟩

end Rows

open AFHarrisonBlockLength

/-- Apply the endpoint query to the actual bounded-interval proposition,
with arbitrary computably presentable stage relation. -/
theorem closed_endpoint_removed_iff (s : β → β → Prop) [IsWellOrder β s]
    {a b : α} (h : a ≤ b) :
    (⟨b, h, le_rfl⟩ : Icc a b) ∈ removed s ↔ BoundedInterval a b (Ordinal.type s) := by
  rw [top_removed_iff_embeds (α := Icc a b) s ⟨b,h,le_rfl⟩ (fun x => x.property.2)]
  have heq : Ordinal.type s = typeLT (Ordinal.type s).ToType :=
    (Ordinal.type_toType _).symm
  obtain ⟨e⟩ := Ordinal.type_eq.mp heq
  exact ⟨fun ⟨f⟩ => ⟨f.trans e.toRelEmbedding⟩,
    fun ⟨f⟩ => ⟨f.trans e.symm.toRelEmbedding⟩⟩

/-- Specialize to the ordinary computable code chosen for any fixed
δ below CK; the order argument itself does not require executing it. -/
theorem closed_endpoint_removed_for_computable_bound
    (Q : AFChurchKleene.ComputableWellOrder) (δ : Ordinal.{0})
    (hQ : AFChurchKleene.orderType Q = δ) {a b : α} (h : a ≤ b) :
    (⟨b, h, le_rfl⟩ : Icc a b) ∈ removed (AFChurchKleene.PointLT Q.code) ↔
      BoundedInterval a b δ := by
  rw [← hQ]
  exact closed_endpoint_removed_iff (AFChurchKleene.PointLT Q.code) h

theorem removed_at_ordinal (δ : Ordinal.{0}) (a : α) :
    a ∈ removed ((· < ·) : δ.ToType → δ.ToType → Prop) ↔
      ∃ ha : a ∈ wellFoundedPart α, predRank a ha < δ := by
  rw [removed_exact, Ordinal.type_toType]
  rfl

/-- To test a predecessor rank ≤ δ, take the rows of the successor
ordinal. This is distinct from testing whether the whole order has type ≤ δ. -/
theorem removed_at_successor (δ : Ordinal.{0}) (a : α) :
    a ∈ removed ((· < ·) : (Order.succ δ).ToType → (Order.succ δ).ToType → Prop) ↔
      ∃ ha : a ∈ wellFoundedPart α, predRank a ha ≤ δ := by
  simpa only [Order.lt_succ_iff] using removed_at_ordinal (Order.succ δ) a

theorem removed_eq_wellFoundedPart (s : β → β → Prop) [IsWellOrder β s]
    (h : Ordinal.type s = typeLT (wellFoundedPart α)) :
    (removed s : Set α) = wellFoundedPart α := by
  rw [removed_exact, h]
  ext a
  exact ⟨fun ⟨ha,_⟩ => ha,fun ha => ⟨ha,Ordinal.typein_lt_type
    ((· < ·) : wellFoundedPart α → wellFoundedPart α → Prop) ⟨a,ha⟩⟩⟩

/-- A hypothetically short canonical initial cut can be recognized by
one fixed computable stage order, without any uniform CK notation. -/
theorem exists_computable_stages_for_short_initial_cut
    (h : typeLT (wellFoundedPart α) < AFChurchKleene.omegaCK) :
    ∃ Q : AFChurchKleene.ComputableWellOrder,
      (removed (AFChurchKleene.PointLT Q.code) : Set α) = wellFoundedPart α := by
  obtain ⟨Q,hQ⟩ := (AFChurchKleene.lt_omegaCK_iff _).mp h
  exact ⟨Q,removed_eq_wellFoundedPart _ hQ⟩

end AFHarrisonRemoval

#print axioms AFHarrisonRemoval.predRank_eq_predecessorType
#print axioms AFHarrisonRemoval.row_eq
#print axioms AFHarrisonRemoval.row_exact
#print axioms AFHarrisonRemoval.priorRows_exact
#print axioms AFHarrisonRemoval.removed_exact
#print axioms AFHarrisonRemoval.removed_all_iff_embeds
#print axioms AFHarrisonRemoval.top_removed_iff_embeds
#print axioms AFHarrisonRemoval.closed_endpoint_removed_iff
#print axioms AFHarrisonRemoval.closed_endpoint_removed_for_computable_bound
#print axioms AFHarrisonRemoval.removed_at_ordinal
#print axioms AFHarrisonRemoval.removed_at_successor
#print axioms AFHarrisonRemoval.removed_eq_wellFoundedPart
#print axioms AFHarrisonRemoval.exists_computable_stages_for_short_initial_cut
