import AFHarrisonIntervalCore
import AFChurchKleene

/-! Pure order theory for the long/short part of the Harrison decomposition.
An effective bounded-interval test is an input, not an axiom. A pointwise
bound on local ranks need not be uniform across a nonterminal block. -/
namespace AFHarrisonBlockLength

open Set AFHarrisonIntervalCore
open scoped Ordinal

variable {α : Type} [LinearOrder α]

noncomputable def blockType (m : α) (h : (block m).IsWF) : Ordinal.{0} :=
  letI : WellFoundedLT (block m) := h
  typeLT (block m)

/-- Every well-founded convex block may be named by the same representative
throughout the rank calculation, chosen to be its minimum. -/
theorem exists_block_min (a : α) (h : (block a).IsWF) :
    ∃ m ∈ block a, ∀ x ∈ block a, m ≤ x := by
  let hn : (block a).Nonempty := ⟨a,sameBlock_refl a⟩
  exact ⟨h.min hn, h.min_mem hn, fun _ hx => h.min_le hn hx⟩

theorem block_eq_of_same {a b : α} (h : SameBlock a b) : block a = block b := by
  ext x
  exact ⟨sameBlock_trans (sameBlock_symm h), sameBlock_trans h⟩

/-- An interval is bounded iff it embeds into this specified ordinal,
whether or not the ambient order is well-founded. -/
def BoundedInterval (a b : α) (δ : Ordinal.{0}) : Prop :=
  Nonempty (((· < ·) : Icc a b → Icc a b → Prop) ↪r
    ((· < ·) : δ.ToType → δ.ToType → Prop))

/-- A single closed interval below κ is enough at each individual point;
there is no common smaller rank bound over the entire block. -/
def LocalShort (m : α) (κ : Ordinal.{0}) : Prop :=
  ∀ x ∈ block m, ∃ δ < κ, BoundedInterval m x δ

def Later (m : α) : Set α := {x | m ≤ x ∧ ¬ SameBlock m x}
def TooLong (m : α) (δ : Ordinal.{0}) : Set α := {x | m ≤ x ∧ ¬ BoundedInterval m x δ}

/-- Stating effectiveness as a predicate on sets keeps the pure order
argument separate from the particular ordinary/HYP interpretation. -/
def EffectiveLeast (admissible : Set α → Prop) : Prop :=
  ∀ S, admissible S → S.Nonempty → ∃ a, IsLeast S a

private def predecessors_into_closed (m : α) (hMin : ∀ x ∈ block m, m ≤ x)
    (x : block m) : Iio x ↪o Icc m x.val :=
  OrderEmbedding.ofStrictMono
    (fun a => ⟨a.val.val, hMin a.val.val a.val.property, le_of_lt a.property⟩)
    (fun _ _ hab => hab)

/-- Local closed bounds dominate every internal strict predecessor rank. -/
theorem predecessor_lt (m : α) (h : (block m).IsWF)
    (hMin : ∀ x ∈ block m, m ≤ x) {κ : Ordinal.{0}}
    (hLocal : LocalShort m κ) (x : block m) :
    letI : WellFoundedLT (block m) := h
    typeLT (Iio x) < κ := by
  let _ : WellFoundedLT (block m) := h
  obtain ⟨δ,hδ,⟨e⟩⟩ := hLocal x.val x.property
  have hle := ((predecessors_into_closed m hMin x).ltEmbedding.trans e).ordinal_type_le
  rw [Ordinal.type_toType] at hle
  exact hle.trans_lt hδ

theorem blockType_le_of_local (m : α) (h : (block m).IsWF)
    (hMin : ∀ x ∈ block m, m ≤ x) {κ : Ordinal.{0}}
    (hLocal : LocalShort m κ) :
    blockType m h ≤ κ := by
  let _ : WellFoundedLT (block m) := h
  by_contra hgt
  obtain ⟨x,hx⟩ := Ordinal.typein_surj ((· < ·) : block m → block m → Prop)
    (lt_of_not_ge hgt)
  exact (predecessor_lt m h hMin hLocal x).ne hx

/-- A direct form for a later effective cofinality argument: the upper
local bounds and cofinal ranks determine the exact block type. -/
theorem blockType_eq_of_cofinal (m : α) (h : (block m).IsWF)
    (hMin : ∀ x ∈ block m, m ≤ x) {κ : Ordinal.{0}}
    (hLocal : LocalShort m κ)
    (cofinal : letI : WellFoundedLT (block m) := h
      ∀ δ < κ, ∃ x : block m, δ ≤ typeLT (Iio x)) :
    blockType m h = κ := by
  let _ : WellFoundedLT (block m) := h
  exact AFHarrisonIntervalCore.type_eq_of_predecessor_bounds
    (predecessor_lt m h hMin hLocal) cofinal

private theorem same_of_bounded {m x : α} {δ : Ordinal.{0}} (hmx : m ≤ x)
    (hb : BoundedInterval m x δ) : SameBlock m x := by
  obtain ⟨e⟩ := hb
  change (uIcc m x).IsWF
  rw [uIcc_of_le hmx]
  exact e.wellFounded (wellFounded_lt : WellFounded ((· < ·) : δ.ToType → δ.ToType → Prop))

private def interval_into_block {m x : α} (h : SameBlock m x) :
    ((· < ·) : Icc m x → Icc m x → Prop) ↪r ((· < ·) : block m → block m → Prop) :=
  (OrderEmbedding.ofStrictMono
    (fun c : Icc m x => (⟨c.val,(sameBlock_convex c.property.1 c.property.2 h).1⟩ : block m))
    (fun _ _ h => h)).ltEmbedding

private theorem bounded_of_same {m x : α} (h : (block m).IsWF) {δ : Ordinal.{0}}
    (hδ : blockType m h ≤ δ) (hS : SameBlock m x) : BoundedInterval m x δ := by
  let _ : WellFoundedLT (block m) := h
  have hd : typeLT (block m) ≤ typeLT δ.ToType := by
    rw [Ordinal.type_toType]
    exact hδ
  obtain ⟨e⟩ := (Ordinal.type_le_iff').mp hd
  exact ⟨(interval_into_block hS).trans e⟩

/-- If the block were short, its bounded interval test would pick out
exactly the union of the later blocks. -/
theorem tooLong_eq_later (m : α) (h : (block m).IsWF) {δ : Ordinal.{0}}
    (hδ : blockType m h ≤ δ) : TooLong m δ = Later m := by
  ext x
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun hS => h₂ (bounded_of_same h hδ hS)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun hb => h₂ (same_of_bounded h₁ hb)⟩

theorem later_has_no_least (m : α) (hAll : ∀ a : α, (block a).IsWF) :
    ¬ ∃ x, IsLeast (Later m) x := by
  rintro ⟨x,hx,hleast⟩
  change m ≤ x ∧ ¬ SameBlock m x at hx
  have hmx : m < x := hx.1.lt_of_ne (fun he => hx.2 (he ▸ sameBlock_refl m))
  obtain ⟨y,h₁,h₂,hDifferent,_⟩ := between_blocks hmx hx.2 (hAll m) (hAll x)
  exact (not_lt_of_ge (hleast (show y ∈ Later m from ⟨h₁.le,hDifferent⟩))) h₂

/-- Short blocks cannot be nonterminal. Since every closed lower interval is
pointwise short, a nonterminal block has exactly the common κ type. -/
theorem nonterminal_type_eq (m : α) (hAll : ∀ a : α, (block a).IsWF)
    (hMin : ∀ x ∈ block m, m ≤ x) {κ : Ordinal.{0}} (hLocal : LocalShort m κ)
    (hLater : (Later m).Nonempty) {admissible : Set α → Prop}
    (hasLeast : EffectiveLeast admissible)
    (testEffective : ∀ δ < κ, admissible (TooLong m δ)) :
    blockType m (hAll m) = κ := by
  apply le_antisymm (blockType_le_of_local m (hAll m) hMin hLocal)
  by_contra hh
  have hshort := lt_of_not_ge hh
  have heq := tooLong_eq_later m (hAll m) (δ := blockType m (hAll m)) le_rfl
  have hAdm := testEffective _ hshort
  rw [heq] at hAdm
  exact later_has_no_least m hAll (hasLeast _ hAdm hLater)

/-- A uniform smaller bound can only be attached to a selected family of
local ranks; it cannot bound all predecessors of a full-length block. -/
theorem predecessor_cofinal_of_type (m : α) (h : (block m).IsWF) {κ : Ordinal.{0}}
    (hlen : blockType m h = κ) :
    letI : WellFoundedLT (block m) := h
    ∀ δ < κ, ∃ x : block m, typeLT (Iio x) = δ := by
  let _ : WellFoundedLT (block m) := h
  intro δ hδ
  have hd : δ < typeLT (block m) := by
    change δ < blockType m h
    rwa [hlen]
  obtain ⟨x,hx⟩ := Ordinal.typein_surj ((· < ·) : block m → block m → Prop) hd
  exact ⟨x,hx⟩

/-- A smaller uniform strict bound on the predecessor ranks contradicts
full length. This is the form used for a common bound on a hypothesized
effective family exhausting those ranks. -/
theorem not_all_predecessors_below (m : α) (h : (block m).IsWF) {κ β : Ordinal.{0}}
    (hlen : blockType m h = κ) (hβ : β < κ) :
    letI : WellFoundedLT (block m) := h
    ¬ ∀ x : block m, typeLT (Iio x) < β := by
  let _ : WellFoundedLT (block m) := h
  intro hAll
  obtain ⟨x,hx⟩ := predecessor_cofinal_of_type m h hlen β hβ
  exact (hAll x).ne hx

/-- The terminal block is exactly its upper ray, not a smaller definable
portion of that ray. -/
theorem terminal_block_eq_ray (m : α) (hMin : ∀ x ∈ block m, m ≤ x)
    (hLast : ¬ (Later m).Nonempty) : block m = Ici m := by
  ext x
  constructor
  · exact hMin x
  · intro hx
    exact Classical.byContradiction (fun h => hLast ⟨x,hx,h⟩)

private def subtypeRelIso {s t : Set α} (h : s = t) :
    ((· < ·) : s → s → Prop) ≃r ((· < ·) : t → t → Prop) := by
  subst t
  exact RelIso.refl _

/-- The well-founded cut from the checked interval provider gives the
initial block's ordinal type exactly whenever the ambient order has a
least point. -/
theorem first_block_type (m : α) (hLeast : ∀ x : α, m ≤ x) :
    blockType m (by rw [first_block_eq_wellFoundedPart m hLeast]; exact wellFoundedPart_isWF) =
      (letI : WellFoundedLT (wellFoundedPart α) := wellFoundedPart_isWF
       typeLT (wellFoundedPart α)) := by
  let _ : WellFoundedLT (wellFoundedPart α) := wellFoundedPart_isWF
  let _ : WellFoundedLT (block m) := by
    rw [first_block_eq_wellFoundedPart m hLeast]
    exact wellFoundedPart_isWF
  exact (subtypeRelIso (first_block_eq_wellFoundedPart m hLeast)).ordinalType_congr

/-- Once the computable upper-ray presentation is given, the short terminal
bound follows by transporting its actual well-order type, not by using
Harrison classification. -/
theorem terminal_type_lt_omegaCK_of_ray (m : α) (hBlock : (block m).IsWF)
    (hMin : ∀ x ∈ block m, m ≤ x) (hLast : ¬ (Later m).Nonempty)
    (P : AFChurchKleene.ComputableWellOrder)
    (ray : ((· < ·) : Ici m → Ici m → Prop) ≃r AFChurchKleene.PointLT P.code) :
    blockType m hBlock < AFChurchKleene.omegaCK := by
  let _ : WellFoundedLT (block m) := hBlock
  exact AFChurchKleene.type_lt_omegaCK_of_presentation P
    ((subtypeRelIso (terminal_block_eq_ray m hMin hLast)).trans ray)

section Concrete

open AFReserveJumpHierarchy

/-- Executable natural-name presentation of the ambient strict linear
order, which need not be well-founded. Only its clips have to be. -/
structure Presentation (α : Type) [LinearOrder α] where
  code : OrderCode
  accepts : Computable code.accepts
  before : Computable₂ code.before
  names : ((· < ·) : α → α → Prop) ≃r AFChurchKleene.PointLT code

private theorem before_true (M : Presentation α) (a b : α) :
    M.code.before (M.names a).val (M.names b).val = true ↔ a < b :=
  ⟨fun h => M.names.map_rel_iff.mp ⟨(M.names a).property,(M.names b).property,h⟩,
    fun h => (M.names.map_rel_iff.mpr h).2.2⟩

/-- Filter only the natural domain. The presentation retains the exact
original Boolean comparison program. -/
def restrictCode (M : Presentation α) (test : ℕ → Bool) : OrderCode :=
  ⟨fun n => M.code.accepts n && test n, M.code.before⟩

private theorem restrict_rel (M : Presentation α) (test : ℕ → Bool) (a b : ℕ) :
    (restrictCode M test).Rel a b ↔ M.code.Rel a b ∧ test a = true ∧ test b = true := by
  simp only [restrictCode,OrderCode.Rel,Bool.and_eq_true]
  tauto

private def includeName (M : Presentation α) (test : ℕ → Bool)
    (b : AFChurchKleene.Point (restrictCode M test)) : AFChurchKleene.Point M.code :=
  ⟨b.val,((Bool.and_eq_true _ _).mp b.property).1⟩

/-- Exact syntactic filtering on names matches semantic restriction of
the original linear order. -/
def restrictRelIso (M : Presentation α) (S : Set α) (test : ℕ → Bool)
    (exactTest : ∀ a, test (M.names a).val = true ↔ a ∈ S) :
    ((· < ·) : S → S → Prop) ≃r AFChurchKleene.PointLT (restrictCode M test) where
  toEquiv := {
    toFun a := ⟨(M.names a.val).val,
      (Bool.and_eq_true _ _).mpr ⟨(M.names a.val).property,(exactTest a.val).mpr a.property⟩⟩
    invFun b := ⟨M.names.symm (includeName M test b), by
      apply (exactTest _).mp
      rw [RelIso.apply_symm_apply]
      exact ((Bool.and_eq_true _ _).mp b.property).2⟩
    left_inv a := Subtype.ext (M.names.symm_apply_apply a.val)
    right_inv b := by
      apply Subtype.ext
      change (M.names (M.names.symm (includeName M test b))).val = b.val
      exact congrArg Subtype.val (M.names.apply_symm_apply (includeName M test b)) }
  map_rel_iff' := by
    intro a b
    change (restrictCode M test).Rel (M.names a.val).val (M.names b.val).val ↔ a.val < b.val
    rw [restrict_rel]
    exact ⟨fun h => M.names.map_rel_iff.mp h.1, fun h =>
      ⟨M.names.map_rel_iff.mpr h,(exactTest _).mpr a.property,(exactTest _).mpr b.property⟩⟩

private theorem strict_of_iso {γ : Type} [LinearOrder γ] {P : OrderCode}
    (E : ((· < ·) : γ → γ → Prop) ≃r AFChurchKleene.PointLT P) : P.StrictLinear where
  irrefl a haa :=
    lt_irrefl (E.symm ⟨a,haa.1⟩) (E.symm.map_rel_iff.mpr haa)
  trans {a b c} hab hbc := by
    have hab' : E.symm ⟨a,hab.1⟩ < E.symm ⟨b,hab.2.1⟩ := E.symm.map_rel_iff.mpr hab
    have hbc' : E.symm ⟨b,hab.2.1⟩ < E.symm ⟨c,hbc.2.1⟩ := E.symm.map_rel_iff.mpr hbc
    exact E.symm.map_rel_iff.mp (hab'.trans hbc')
  total {a b} ha hb hne := by
    rcases lt_trichotomy (E.symm ⟨a,ha⟩) (E.symm ⟨b,hb⟩) with h | h | h
    · exact Or.inl (E.symm.map_rel_iff.mp h)
    · exact (hne (congrArg Subtype.val (E.symm.injective h))).elim
    · exact Or.inr (E.symm.map_rel_iff.mp h)

private theorem wf_of_iso {γ : Type} [LinearOrder γ] [WellFoundedLT γ] {P : OrderCode}
    (E : ((· < ·) : γ → γ → Prop) ≃r AFChurchKleene.PointLT P) : WellFounded P.Rel := by
  let D : Set ℕ := {a | P.accepts a = true}
  let raw : ℕ → ℕ → Prop := fun a b => P.before a b = true
  have hD : D.WellFoundedOn raw :=
    (wellFounded_lt.onFun (f := E.symm)).mono fun a b h =>
      E.symm.map_rel_iff.mpr ⟨a.property,b.property,h⟩
  exact (Set.wellFoundedOn_iff.mp hD).mono fun _ _ h => ⟨h.2.2,h.1,h.2.1⟩

/-- Compile any computably decidable restriction that is actually
well-founded as a Church–Kleene presentation. -/
def restrictWellOrder (M : Presentation α) (S : Set α) (test : ℕ → Bool)
    (hC : Computable test) (exactTest : ∀ a, test (M.names a).val = true ↔ a ∈ S)
    (hW : S.IsWF) : AFChurchKleene.ComputableWellOrder :=
  letI : WellFoundedLT S := hW
  ⟨restrictCode M test, (Primrec₂.to_comp Primrec.and).comp M.accepts hC, M.before,
    strict_of_iso (restrictRelIso M S test exactTest), wf_of_iso (restrictRelIso M S test exactTest)⟩

def rayTest (M : Presentation α) (m : α) (n : ℕ) : Bool :=
  !M.code.before n (M.names m).val

theorem rayTest_computable (M : Presentation α) (m : α) : Computable (rayTest M m) := by
  change Computable (fun n => !M.code.before n (M.names m).val)
  exact Computable.comp Primrec.not.to_comp
    (Computable₂.comp M.before Computable.id (Computable.const (M.names m).val))

theorem rayTest_exact (M : Presentation α) (m a : α) :
    rayTest M m (M.names a).val = true ↔ a ∈ Ici m := by
  rw [rayTest, Bool.not_eq_true', Bool.eq_false_iff, Set.mem_Ici]
  exact (not_congr (before_true M a m)).trans not_lt

def closedTest (M : Presentation α) (m x : α) (n : ℕ) : Bool :=
  rayTest M m n && !M.code.before (M.names x).val n

theorem closedTest_computable (M : Presentation α) (m x : α) :
    Computable (closedTest M m x) :=
  (Primrec₂.to_comp Primrec.and).comp (rayTest_computable M m) (Computable.comp Primrec.not.to_comp
    (Computable₂.comp M.before (Computable.const (M.names x).val) Computable.id))

theorem closedTest_exact (M : Presentation α) (m x a : α) :
    closedTest M m x (M.names a).val = true ↔ a ∈ Icc m x := by
  rw [closedTest, Bool.and_eq_true, rayTest_exact, Bool.not_eq_true', Bool.eq_false_iff,
    Set.mem_Icc, Set.mem_Ici]
  exact and_congr_right (fun _ => (not_congr (before_true M x a)).trans not_lt)

/-- Every closed interval inside the block, clipped from the actual
computable order, is itself computably well-ordered and below CK. -/
theorem localShort_omegaCK (M : Presentation α) (m : α) (hMin : ∀ x ∈ block m, m ≤ x) :
    LocalShort m AFChurchKleene.omegaCK := by
  intro x hx
  have hw : (Icc m x).IsWF := by
    rw [← uIcc_of_le (hMin x hx)]
    exact hx
  let _ : WellFoundedLT (Icc m x) := hw
  let P := restrictWellOrder M (Icc m x) (closedTest M m x) (closedTest_computable M m x)
    (closedTest_exact M m x) hw
  refine ⟨AFChurchKleene.orderType P, AFChurchKleene.orderType_lt_omegaCK P, ?_⟩
  let _ : IsWellOrder (AFChurchKleene.Point (restrictCode M (closedTest M m x)))
      (AFChurchKleene.PointLT (restrictCode M (closedTest M m x))) :=
    AFChurchKleene.pointIsWellOrder P
  have heq : typeLT (Icc m x) = AFChurchKleene.orderType P :=
    (restrictRelIso M (Icc m x) (closedTest M m x) (closedTest_exact M m x)).ordinalType_congr
  obtain ⟨E⟩ := (Ordinal.type_eq).mp (heq.trans (Ordinal.type_toType _).symm)
  exact ⟨E.toRelEmbedding⟩

/-- Exact long-block result for the ordinary computable presentation.
Effectivity of the test comparing a possibly ill-founded interval to a
fixed computable ordinal is the only effectiveness assumption here. -/
theorem nonterminal_type_eq_omegaCK (M : Presentation α) (m : α)
    (hAll : ∀ a : α, (block a).IsWF) (hMin : ∀ x ∈ block m, m ≤ x)
    (hLater : (Later m).Nonempty) {admissible : Set α → Prop}
    (hasLeast : EffectiveLeast admissible)
    (testEffective : ∀ δ < AFChurchKleene.omegaCK, admissible (TooLong m δ)) :
    blockType m (hAll m) = AFChurchKleene.omegaCK :=
  nonterminal_type_eq m hAll hMin (localShort_omegaCK M m hMin) hLater hasLeast testEffective

/-- The last block starts at a fixed name, so its entire terminal ray
has a computable domain and the comparison of the ambient presentation. -/
theorem terminal_type_lt_omegaCK (M : Presentation α) (m : α) (hBlock : (block m).IsWF)
    (hMin : ∀ x ∈ block m, m ≤ x) (hLast : ¬ (Later m).Nonempty) :
    blockType m hBlock < AFChurchKleene.omegaCK := by
  have hw : (Ici m).IsWF := by
    rw [← terminal_block_eq_ray m hMin hLast]
    exact hBlock
  let P := restrictWellOrder M (Ici m) (rayTest M m) (rayTest_computable M m)
    (rayTest_exact M m) hw
  exact terminal_type_lt_omegaCK_of_ray m hBlock hMin hLast P
    (restrictRelIso M (Ici m) (rayTest M m) (rayTest_exact M m))

end Concrete

end AFHarrisonBlockLength

#print axioms AFHarrisonBlockLength.blockType_eq_of_cofinal
#print axioms AFHarrisonBlockLength.nonterminal_type_eq
#print axioms AFHarrisonBlockLength.predecessor_cofinal_of_type
#print axioms AFHarrisonBlockLength.first_block_type
#print axioms AFHarrisonBlockLength.terminal_type_lt_omegaCK_of_ray
#print axioms AFHarrisonBlockLength.not_all_predecessors_below
#print axioms AFHarrisonBlockLength.localShort_omegaCK
#print axioms AFHarrisonBlockLength.nonterminal_type_eq_omegaCK
#print axioms AFHarrisonBlockLength.terminal_type_lt_omegaCK
