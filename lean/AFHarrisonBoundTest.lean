import AFHarrisonBlockLength

/-! Exact positive and negative existential-function tests for order
embeddability into a fixed computable ordinal. No effective descriptive
set-theoretic identification is used in the semantic proof. -/
namespace AFHarrisonBoundTest

open AFReserveJumpHierarchy AFChurchKleene
open scoped Ordinal

section Semantic

variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}

def Descending (r : α → α → Prop) : Prop :=
  ∃ d : ℕ → α, ∀ n, r (d (n+1)) (d n)

theorem descending_iff_not_wellFounded : Descending r ↔ ¬ WellFounded r := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · rintro ⟨f,hf⟩ h
    exact h.false ⟨f,hf⟩
  · intro h
    let ⟨⟨f,hf⟩⟩ := not_isEmpty_iff.mp h
    exact ⟨f,hf⟩

/-- Strictly larger when well-founded, or fails well-foundedness. -/
def TooHigh (r : α → α → Prop) (s : β → β → Prop) : Prop :=
  Descending r ∨ ∃ a : α, Nonempty (s ↪r Subrel r (r · a))

theorem tooHigh_iff_not_embeds [Std.Trichotomous r] [IsWellOrder β s] :
    TooHigh r s ↔ ¬ Nonempty (r ↪r s) := by
  classical
  constructor
  · rintro (hd | ⟨a,⟨j⟩⟩) ⟨i⟩
    · exact descending_iff_not_wellFounded.mp hd (i.wellFounded IsWellOrder.wf)
    · let _ : IsWellOrder α r := { wf := i.wellFounded IsWellOrder.wf }
      have hle : Ordinal.type r ≤ Ordinal.type s := Ordinal.type_le_iff'.mpr ⟨i⟩
      have hcut : Ordinal.type s ≤ Ordinal.type (Subrel r (r · a)) :=
        Ordinal.type_le_iff'.mpr ⟨j⟩
      rw [Ordinal.type_subrel] at hcut
      exact (Ordinal.typein_lt_type r a).not_ge (hle.trans hcut)
  · intro h
    by_cases hWF : WellFounded r
    · let _ : IsWellOrder α r := { wf := hWF }
      have hlt : Ordinal.type s < Ordinal.type r :=
        lt_of_not_ge (fun hle => h (Ordinal.type_le_iff'.mp hle))
      obtain ⟨j⟩ := Ordinal.type_lt_iff.mp hlt
      exact Or.inr ⟨j.top,⟨j.subrelIso.symm.toRelEmbedding⟩⟩
    · exact Or.inl (descending_iff_not_wellFounded.mpr hWF)

theorem embeds_ordinal_bound [IsWellOrder α r] [IsWellOrder β s] :
    Nonempty (r ↪r s) ↔ Ordinal.type r ≤ Ordinal.type s :=
  Ordinal.type_le_iff'.symm

/-- A positive instance supplies well-foundedness as well as an
ordinal bound; in particular no ill-founded relation passes. -/
theorem embeds_iff_wellOrder_type_le [Std.Trichotomous r] [IsWellOrder β s] :
    Nonempty (r ↪r s) ↔
      ∃ h : IsWellOrder α r, @Ordinal.type α r h ≤ Ordinal.type s := by
  constructor
  · rintro ⟨i⟩
    let _ : IsWellOrder α r := { wf := i.wellFounded IsWellOrder.wf }
    exact ⟨inferInstance,Ordinal.type_le_iff'.mpr ⟨i⟩⟩
  · rintro ⟨h,hle⟩
    let _ : IsWellOrder α r := h
    exact Ordinal.type_le_iff'.mp hle

end Semantic

/-- The entire arithmetic matrix of the existential embedding
predicate, with a total Nat function on the witness track.
Values on rejected source names are unconstrained. -/
def NameMap (P Q : OrderCode) (f : ℕ → ℕ) : Prop :=
  (∀ a, P.accepts a = true → Q.accepts (f a) = true) ∧
  (∀ a b, P.accepts a = true → P.accepts b = true →
    (f a = f b → a = b) ∧
    (P.before a b = true ↔ Q.before (f a) (f b) = true))

def NamesEmbed (P Q : OrderCode) : Prop := ∃ f : ℕ → ℕ, NameMap P Q f

def NamesDescend (P : OrderCode) : Prop :=
  ∃ f : ℕ → ℕ, ∀ n, P.Rel (f (n+1)) (f n)

/-- The negative witness has a branch bit. Its second disjunct chooses
one accepted upper name and embeds the bound below that name. -/
def NamesTooHigh (P Q : OrderCode) : Prop :=
  NamesDescend P ∨ ∃ a : ℕ, P.accepts a = true ∧ NamesEmbed Q (cutCode P a)

theorem namesEmbed_iff (P Q : OrderCode) :
    NamesEmbed P Q ↔ Nonempty (PointLT P ↪r PointLT Q) := by
  classical
  constructor
  · rintro ⟨f,hdom,hrel⟩
    exact ⟨{
      toEmbedding := {
        toFun := fun a => ⟨f a.val,hdom _ a.property⟩
        inj' := fun a b h => Subtype.ext ((hrel _ _ a.property b.property).1 (congrArg Subtype.val h)) }
      map_rel_iff' := by
        intro a b
        change (Q.accepts (f a.val) = true ∧ Q.accepts (f b.val) = true ∧
          Q.before (f a.val) (f b.val) = true) ↔
          (P.accepts a.val = true ∧ P.accepts b.val = true ∧ P.before a.val b.val = true)
        simp only [a.property,b.property,hdom _ a.property,hdom _ b.property,true_and]
        exact (hrel _ _ a.property b.property).2.symm }⟩
  · rintro ⟨g⟩
    let f : ℕ → ℕ := fun a => if h : P.accepts a = true then (g ⟨a,h⟩).val else 0
    have hf (a : Point P) : f a.val = (g a).val := dite_eq_left a.property
    refine ⟨f,fun a ha => ?_,fun a b ha hb => ?_⟩
    · rw [hf ⟨a,ha⟩]
      exact (g ⟨a,ha⟩).property
    · rw [hf ⟨a,ha⟩,hf ⟨b,hb⟩]
      refine ⟨fun h => congrArg Subtype.val (g.injective (Subtype.ext h)),?_⟩
      exact ⟨fun h => (g.map_rel_iff.mpr (show PointLT P ⟨a,ha⟩ ⟨b,hb⟩ from ⟨ha,hb,h⟩)).2.2,
        fun h => (g.map_rel_iff.mp ⟨(g ⟨a,ha⟩).property,(g ⟨b,hb⟩).property,h⟩).2.2⟩

theorem namesDescend_iff (P : OrderCode) : NamesDescend P ↔ Descending (PointLT P) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun n => ⟨f n,(h n).2.1⟩,h⟩
  · rintro ⟨f,h⟩
    exact ⟨fun n => (f n).val,h⟩

/-- The natural Boolean cut, with no global well-foundedness assumption. -/
def cutPointIso (P : OrderCode) (x : Point P) :
    PointLT (cutCode P x.val) ≃r Subrel (PointLT P) (PointLT P · x) where
  toEquiv := {
    toFun := fun a =>
      let ha := (Bool.and_eq_true _ _).mp a.property
      ⟨⟨a.val,ha.1⟩,⟨ha.1,x.property,ha.2⟩⟩
    invFun := fun a => ⟨a.val.val,(Bool.and_eq_true _ _).mpr ⟨a.val.property,a.property.2.2⟩⟩
    left_inv := by rintro ⟨_,_⟩; rfl
    right_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl }
  map_rel_iff' := by
    intro a b
    have ha := (Bool.and_eq_true _ _).mp a.property
    have hb := (Bool.and_eq_true _ _).mp b.property
    change P.Rel a.val b.val ↔ (cutCode P x.val).Rel a.val b.val
    simp only [OrderCode.Rel,cutCode,ha.1,ha.2,hb.1,hb.2,Bool.and_self,true_and]

theorem namesTooHigh_iff (P Q : OrderCode) :
    NamesTooHigh P Q ↔ TooHigh (PointLT P) (PointLT Q) := by
  unfold NamesTooHigh TooHigh
  rw [namesDescend_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨f⟩ := (namesEmbed_iff Q (cutCode P a)).mp h
    exact ⟨⟨a,ha⟩,⟨f.trans (cutPointIso P ⟨a,ha⟩).toRelEmbedding⟩⟩
  · rintro ⟨a,⟨f⟩⟩
    exact ⟨a.val,a.property,(namesEmbed_iff _ _).mpr
      ⟨f.trans (cutPointIso P a).symm.toRelEmbedding⟩⟩

theorem namesTooHigh_iff_not_namesEmbed (P : OrderCode) (Q : ComputableWellOrder)
    [Std.Trichotomous (PointLT P)] :
    NamesTooHigh P Q.code ↔ ¬ NamesEmbed P Q.code := by
  rw [namesTooHigh_iff, namesEmbed_iff]
  exact tooHigh_iff_not_embeds

/-- Put the tag, cut-point name, and graph on a single Nat-function
witness, so the remaining quantifiers in the negative test are all
first-order over Nat. This form does not invoke a HYP identification. -/
def NegativeMatrix (P Q : OrderCode) (g : ℕ → ℕ) : Prop :=
  (g 0 = 0 ∧ ∀ n, P.Rel (g (n+2)) (g (n+1))) ∨
  (g 0 = 1 ∧ P.accepts (g 1) = true ∧ NameMap Q (cutCode P (g 1)) (fun n => g (n+2)))

theorem namesTooHigh_iff_single_function (P Q : OrderCode) :
    NamesTooHigh P Q ↔ ∃ g : ℕ → ℕ, NegativeMatrix P Q g := by
  constructor
  · rintro (⟨f,hf⟩ | ⟨a,ha,f,hf⟩)
    · refine ⟨fun n => match n with | 0 => 0 | k+1 => f k, Or.inl ⟨rfl,?_⟩⟩
      exact hf
    · refine ⟨fun n => match n with | 0 => 1 | 1 => a | k+2 => f k, Or.inr ⟨rfl,ha,?_⟩⟩
      exact hf
  · rintro ⟨g,(⟨_,h⟩ | ⟨_,ha,h⟩)⟩
    · exact Or.inl ⟨fun n => g (n+1),h⟩
    · exact Or.inr ⟨g 1,ha,fun n => g (n+2),h⟩

section Interval

open AFHarrisonBlockLength
variable {α : Type} [LinearOrder α]

/-- Uniform on both endpoints, this is executable raw restriction,
without deciding whether the ambient order or its interval is WF. -/
def clipCode (P : OrderCode) (m x : ℕ) : OrderCode :=
  ⟨fun n => P.accepts n && (!P.before n m && !P.before x n), P.before⟩

theorem clipCode_domain_computable (P : OrderCode)
    (hD : Computable P.accepts) (hR : Computable₂ P.before) :
    Computable (fun v : (ℕ × ℕ) × ℕ => (clipCode P v.1.1 v.1.2).accepts v.2) := by
  apply (Primrec₂.to_comp Primrec.and).comp (hD.comp Computable.snd)
  apply (Primrec₂.to_comp Primrec.and).comp
  · exact Primrec.not.to_comp.comp
      (hR.comp Computable.snd (Computable.fst.comp Computable.fst))
  · exact Primrec.not.to_comp.comp
      (hR.comp (Computable.snd.comp Computable.fst) Computable.snd)

private def clipIso (M : Presentation α) (m x : α) :
    ((· < ·) : Set.Icc m x → Set.Icc m x → Prop) ≃r
      PointLT (clipCode M.code (M.names m).val (M.names x).val) :=
  restrictRelIso M (Set.Icc m x) (closedTest M m x) (closedTest_exact M m x)

theorem closedPositive_iff_boundedInterval (M : Presentation α) (m x : α)
    (Q : ComputableWellOrder) (δ : Ordinal.{0}) (hQ : orderType Q = δ) :
    NamesEmbed (clipCode M.code (M.names m).val (M.names x).val) Q.code ↔
      BoundedInterval m x δ := by
  obtain ⟨E⟩ := Ordinal.type_eq.mp (hQ.trans (Ordinal.type_toType δ).symm)
  rw [namesEmbed_iff]
  constructor
  · rintro ⟨f⟩
    exact ⟨((clipIso M m x).toRelEmbedding.trans f).trans E.toRelEmbedding⟩
  · rintro ⟨f⟩
    exact ⟨((clipIso M m x).symm.toRelEmbedding.trans f).trans E.symm.toRelEmbedding⟩

theorem closedNegative_iff_not_boundedInterval (M : Presentation α) (m x : α)
    (Q : ComputableWellOrder) (δ : Ordinal.{0}) (hQ : orderType Q = δ) :
    (∃ g : ℕ → ℕ, NegativeMatrix
      (clipCode M.code (M.names m).val (M.names x).val) Q.code g) ↔
      ¬ BoundedInterval m x δ := by
  let E := clipIso M m x
  let _ : Std.Trichotomous (PointLT (clipCode M.code (M.names m).val (M.names x).val)) :=
    ⟨fun a b hab hba =>
      E.symm.injective ((lt_trichotomy (E.symm a) (E.symm b)).resolve_left
        (fun h => hab (E.symm.map_rel_iff.mp h)) |>.resolve_right
        (fun h => hba (E.symm.map_rel_iff.mp h)))⟩
  rw [← namesTooHigh_iff_single_function, namesTooHigh_iff_not_namesEmbed _ Q,
    closedPositive_iff_boundedInterval M m x Q δ hQ]

/-- Exact connection to the earlier long-block admissibility hypothesis.
Each fixed ordinal δ below CK has one ordinary computable bound code. -/
theorem tooLong_test (M : Presentation α) (m : α) (δ : Ordinal.{0})
    (hδ : δ < omegaCK) :
    ∃ Q : ComputableWellOrder, ∀ x : α,
      x ∈ TooLong m δ ↔ m ≤ x ∧ ∃ g : ℕ → ℕ, NegativeMatrix
        (clipCode M.code (M.names m).val (M.names x).val) Q.code g := by
  obtain ⟨Q,hQ⟩ := (lt_omegaCK_iff δ).mp hδ
  exact ⟨Q,fun x => and_congr_right fun _ =>
    (closedNegative_iff_not_boundedInterval M m x Q δ hQ).symm⟩

/-- Both polarities of the exact subset used by the earlier block
lemma. The ray guard is an ordinary computable order comparison. -/
theorem tooLong_both_tests (M : Presentation α) (m : α) (δ : Ordinal.{0})
    (hδ : δ < omegaCK) :
    ∃ Q : ComputableWellOrder, ∀ x : α,
      (x ∈ TooLong m δ ↔ m ≤ x ∧ ∃ g : ℕ → ℕ, NegativeMatrix
        (clipCode M.code (M.names m).val (M.names x).val) Q.code g) ∧
      (x ∉ TooLong m δ ↔ x < m ∨ NamesEmbed
        (clipCode M.code (M.names m).val (M.names x).val) Q.code) := by
  classical
  obtain ⟨Q,hQ⟩ := (lt_omegaCK_iff δ).mp hδ
  refine ⟨Q,fun x => ⟨?_,?_⟩⟩
  · exact and_congr_right fun _ =>
      (closedNegative_iff_not_boundedInterval M m x Q δ hQ).symm
  · change ¬ (m ≤ x ∧ ¬ BoundedInterval m x δ) ↔ _
    rw [not_and_or,not_le,not_not,closedPositive_iff_boundedInterval M m x Q δ hQ]

end Interval

end AFHarrisonBoundTest

#print axioms AFHarrisonBoundTest.tooHigh_iff_not_embeds
#print axioms AFHarrisonBoundTest.namesTooHigh_iff_not_namesEmbed
#print axioms AFHarrisonBoundTest.namesTooHigh_iff_single_function
#print axioms AFHarrisonBoundTest.clipCode_domain_computable
#print axioms AFHarrisonBoundTest.closedPositive_iff_boundedInterval
#print axioms AFHarrisonBoundTest.closedNegative_iff_not_boundedInterval
#print axioms AFHarrisonBoundTest.tooLong_test
#print axioms AFHarrisonBoundTest.embeds_iff_wellOrder_type_le
#print axioms AFHarrisonBoundTest.tooLong_both_tests
