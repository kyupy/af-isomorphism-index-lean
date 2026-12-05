import AFReserveJumpHierarchy
import Mathlib.Computability.Partrec
import Mathlib.SetTheory.Ordinal.Family

/-! The Church–Kleene ordinal as the supremum of the types of all
computable well-orders with decidable domains of natural names. The
syntactic successor transport uses only the existing order-code API,
not a jump hierarchy or a choice of reserved names in the input. -/
namespace AFChurchKleene

open AFReserveJumpHierarchy
open scoped InitialSeg

abbrev Point (P : OrderCode) := {a : ℕ // P.accepts a = true}

def PointLT (P : OrderCode) (a b : Point P) : Prop := P.Rel a.val b.val

/-- Exact ordinary computability of both total Boolean tests. Order laws
and well-foundedness refer only to the accepted names. -/
structure ComputableWellOrder where
  code : OrderCode
  accepts_computable : Computable code.accepts
  before_computable : Computable₂ code.before
  strictLinear : code.StrictLinear
  wf : WellFounded code.Rel

instance pointIsWellOrder (P : ComputableWellOrder) :
    IsWellOrder (Point P.code) (PointLT P.code) where
  wf := P.wf.onFun (f := Subtype.val)
  trichotomous a b hab hba := by
    apply Subtype.ext
    by_contra h
    rcases P.strictLinear.total a.property b.property h with h | h
    · exact hab h
    · exact hba h

noncomputable def orderType (P : ComputableWellOrder) : Ordinal.{0} :=
  Ordinal.type (PointLT P.code)

/-- The standard supremum convention using computable accepted domains;
this is not a supremum over arbitrary Boolean-code well-orders. -/
noncomputable def omegaCK : Ordinal.{0} :=
  ⨆ P : ComputableWellOrder, orderType P

/-- Free the raw name zero even if every natural was originally a name.
The old valid names now occur at their successors. -/
def reserveZero (P : OrderCode) : OrderCode where
  accepts a := if a = 0 then false else P.accepts a.pred
  before a b := P.before a.pred b.pred

@[simp] theorem reserveZero_fresh (P : OrderCode) : (reserveZero P).accepts 0 = false := rfl

@[simp] theorem reserveZero_accepts_succ (P : OrderCode) (a : ℕ) :
    (reserveZero P).accepts a.succ = P.accepts a := by
  simp [reserveZero]

theorem reserveZero_rel (P : OrderCode) (a b : ℕ) :
    (reserveZero P).Rel a b ↔ a ≠ 0 ∧ b ≠ 0 ∧ P.Rel a.pred b.pred := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [OrderCode.Rel, reserveZero, ha, hb]

private theorem reserveZero_strict (P : ComputableWellOrder) :
    (reserveZero P.code).StrictLinear where
  irrefl a h := P.strictLinear.irrefl a.pred ((reserveZero_rel P.code a a).mp h).2.2
  trans hab hbc := by
    obtain ⟨h₁,_,hab⟩ := (reserveZero_rel _ _ _).mp hab
    obtain ⟨_,h₃,hbc⟩ := (reserveZero_rel _ _ _).mp hbc
    exact (reserveZero_rel _ _ _).mpr ⟨h₁,h₃,P.strictLinear.trans hab hbc⟩
  total {a b} ha hb hne := by
    have h₁ : a ≠ 0 := by intro h; subst a; simp at ha
    have h₂ : b ≠ 0 := by intro h; subst b; simp at hb
    have ha' : P.code.accepts a.pred = true := by simpa [reserveZero,h₁] using ha
    have hb' : P.code.accepts b.pred = true := by simpa [reserveZero,h₂] using hb
    have hp : a.pred ≠ b.pred := fun he => hne
      ((Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h₁)).symm.trans <|
        (congrArg Nat.succ he).trans (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h₂)))
    rcases P.strictLinear.total ha' hb' hp with h | h
    · exact Or.inl ((reserveZero_rel _ _ _).mpr ⟨h₁,h₂,h⟩)
    · exact Or.inr ((reserveZero_rel _ _ _).mpr ⟨h₂,h₁,h⟩)

private theorem reserveZero_wf (P : ComputableWellOrder) :
    WellFounded (reserveZero P.code).Rel :=
  (P.wf.onFun (f := Nat.pred)).mono (fun a b hab =>
    ((reserveZero_rel P.code a b).mp hab).2.2)

private theorem zero_computable : Computable (fun a : ℕ => decide (a = 0)) :=
  ((Primrec.eq.comp Primrec.id (Primrec.const 0)).decide).to_comp

/-- Explicit ordinary code for one new last point. It operates on every
computable order on accepted natural names, including the full domain. -/
def extendCode (P : OrderCode) : OrderCode := (reserveZero P).snoc 0

private theorem extend_accepts_computable (P : ComputableWellOrder) :
    Computable (extendCode P.code).accepts := by
  have old : Computable (fun a : ℕ => P.code.accepts a.pred) :=
    Computable.comp P.accepts_computable Computable.pred
  exact (Computable.cond zero_computable (Computable.const true) old).of_eq
    (fun a => by by_cases ha : a = 0 <;> simp [extendCode,OrderCode.snoc,reserveZero,ha])

private theorem extend_before_computable (P : ComputableWellOrder) :
    Computable₂ (extendCode P.code).before := by
  change Computable (fun p : ℕ × ℕ => (extendCode P.code).before p.1 p.2)
  have isLeftZero : Computable (fun p : ℕ × ℕ => decide (p.1 = 0)) :=
    Computable.comp zero_computable Computable.fst
  have isRightZero : Computable (fun p : ℕ × ℕ => decide (p.2 = 0)) :=
    Computable.comp zero_computable Computable.snd
  have oldDom : Computable (fun p : ℕ × ℕ => P.code.accepts p.1.pred) :=
    Computable.comp P.accepts_computable (Computable.comp Computable.pred Computable.fst)
  have oldLt : Computable (fun p : ℕ × ℕ => P.code.before p.1.pred p.2.pred) :=
    Computable₂.comp P.before_computable (Computable.comp Computable.pred Computable.fst)
      (Computable.comp Computable.pred Computable.snd)
  exact (Computable.cond isLeftZero (Computable.const false)
    (Computable.cond isRightZero oldDom oldLt)).of_eq
      (fun p => by
        by_cases ha : p.1 = 0 <;> by_cases hb : p.2 = 0 <;>
          simp [extendCode,OrderCode.snoc,reserveZero,ha,hb])

def extend (P : ComputableWellOrder) : ComputableWellOrder where
  code := extendCode P.code
  accepts_computable := extend_accepts_computable P
  before_computable := extend_before_computable P
  strictLinear := (reserveZero P.code).snoc_strictLinear (reserveZero_fresh _) (reserveZero_strict P)
  wf := (reserveZero P.code).snoc_wellFounded (reserveZero_fresh _) (reserveZero_wf P)

private def includeOld (P : OrderCode) (a : Point P) : Point (extendCode P) :=
  ⟨a.val.succ, by simpa [extendCode,OrderCode.snoc] using a.property⟩

private def topPoint (P : OrderCode) : Point (extendCode P) := ⟨0,rfl⟩

@[simp] theorem extend_rel_succ (P : OrderCode) (a b : ℕ) :
    (extendCode P).Rel a.succ b.succ ↔ P.Rel a b := by
  rw [extendCode, (reserveZero P).snoc_rel_iff (reserveZero_fresh P)]
  simp [reserveZero_rel]

@[simp] theorem extend_rel_top (P : OrderCode) (a : ℕ) :
    (extendCode P).Rel a 0 ↔ a ≠ 0 ∧ P.accepts a.pred = true := by
  rw [extendCode, (reserveZero P).snoc_rel_iff (reserveZero_fresh P)]
  rw [reserveZero_rel]
  by_cases ha : a = 0 <;> simp [reserveZero,ha]

/-- The old presentation is precisely the predecessor segment of the
fresh terminal point, as an isomorphically coded principal segment. -/
def extendSeg (P : OrderCode) : PointLT P ≺i PointLT (extendCode P) where
  toRelEmbedding := {
    toFun := includeOld P
    inj' := fun _ _ h => Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
    map_rel_iff' := fun {a b} => extend_rel_succ P a.val b.val }
  top := topPoint P
  mem_range_iff_rel' b := by
    change (∃ a, includeOld P a = b) ↔ (extendCode P).Rel b.val 0
    rw [extend_rel_top]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨Nat.succ_ne_zero _,a.property⟩
    · rintro ⟨hn,ha⟩
      refine ⟨⟨b.val.pred,ha⟩,Subtype.ext ?_⟩
      exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)

theorem orderType_lt_extend (P : ComputableWellOrder) :
    orderType P < orderType (extend P) := by
  let _ : IsWellOrder (Point (extendCode P.code)) (PointLT (extendCode P.code)) :=
    pointIsWellOrder (extend P)
  exact (extendSeg P.code).ordinal_type_lt

/-- Strictness is witnessed by the explicit computable extension, so it
does not follow merely from the generic supremum inclusion. -/
theorem orderType_lt_omegaCK (P : ComputableWellOrder) : orderType P < omegaCK :=
  (orderType_lt_extend P).trans_le (Ordinal.le_iSup orderType (extend P))

/-- Form usable for an actual accepted-domain KB or another verified
presentation with a supplied name-preserving relation isomorphism. -/
theorem type_lt_omegaCK_of_presentation {α : Type} {r : α → α → Prop} [IsWellOrder α r]
    (P : ComputableWellOrder) (e : r ≃r PointLT P.code) : Ordinal.type r < omegaCK :=
  e.ordinalType_congr.trans_lt (orderType_lt_omegaCK P)

/-- Restrict a coded order to the strict predecessor domain of a named
point. The comparison stays the original comparator. -/
def cutCode (P : OrderCode) (x : ℕ) : OrderCode where
  accepts a := P.accepts a && P.before a x
  before := P.before

private theorem cut_rel (P : OrderCode) (x a b : ℕ) :
    (cutCode P x).Rel a b ↔ P.Rel a b ∧ P.before a x = true ∧ P.before b x = true := by
  simp only [OrderCode.Rel, cutCode, Bool.and_eq_true]
  tauto

def cut (P : ComputableWellOrder) (x : Point P.code) : ComputableWellOrder where
  code := cutCode P.code x.val
  accepts_computable := (Primrec₂.to_comp Primrec.and).comp P.accepts_computable
    (Computable₂.comp P.before_computable Computable.id (Computable.const x.val))
  before_computable := P.before_computable
  strictLinear := {
    irrefl a h := P.strictLinear.irrefl a ((cut_rel _ _ _ _).mp h).1
    trans hab hbc := by
      obtain ⟨hab,ha,_⟩ := (cut_rel _ _ _ _).mp hab
      obtain ⟨hbc,_,hc⟩ := (cut_rel _ _ _ _).mp hbc
      exact (cut_rel _ _ _ _).mpr ⟨P.strictLinear.trans hab hbc,ha,hc⟩
    total ha hb hne := by
      obtain ⟨ha,ha'⟩ := (Bool.and_eq_true _ _).mp ha
      obtain ⟨hb,hb'⟩ := (Bool.and_eq_true _ _).mp hb
      rcases P.strictLinear.total ha hb hne with h | h
      · exact Or.inl ((cut_rel _ _ _ _).mpr ⟨h,ha',hb'⟩)
      · exact Or.inr ((cut_rel _ _ _ _).mpr ⟨h,hb',ha'⟩) }
  wf := P.wf.mono (fun _ _ h => ((cut_rel _ _ _ _).mp h).1)

/-- Boolean cutoff equals the true predecessor subtype on accepted names. -/
def cutIso (P : ComputableWellOrder) (x : Point P.code) :
    PointLT (cut P x).code ≃r Subrel (PointLT P.code) (PointLT P.code · x) where
  toEquiv := {
    toFun := fun a =>
      let ha := (Bool.and_eq_true _ _).mp a.property
      ⟨⟨a.val,ha.1⟩,⟨ha.1,x.property,ha.2⟩⟩
    invFun := fun a => ⟨a.val.val,(Bool.and_eq_true _ _).mpr ⟨a.val.property,a.property.2.2⟩⟩
    left_inv := by rintro ⟨_,_⟩; rfl
    right_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl }
  map_rel_iff' := by
    intro a b
    change P.code.Rel a.val b.val ↔ (cutCode P.code x.val).Rel a.val b.val
    rw [cut_rel]
    exact ⟨fun h => ⟨h,((Bool.and_eq_true _ _).mp a.property).2,
      ((Bool.and_eq_true _ _).mp b.property).2⟩, And.left⟩

theorem cut_type (P : ComputableWellOrder) (x : Point P.code) :
    orderType (cut P x) = Ordinal.typein (PointLT P.code) x :=
  (cutIso P x).ordinalType_congr.trans (Ordinal.type_subrel (PointLT P.code) x)

/-- Equivalently, the computably presented ordinals are exactly the
ordinals below the supremum. In particular the supremum itself has no
computable presentation, so this is also the least-missing convention. -/
theorem lt_omegaCK_iff (o : Ordinal.{0}) :
    o < omegaCK ↔ ∃ P : ComputableWellOrder, orderType P = o := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := (Ordinal.lt_iSup_iff (f := orderType)).mp h
    obtain ⟨x,hx⟩ := Ordinal.typein_surj (PointLT P.code) hP
    exact ⟨cut P x,(cut_type P x).trans hx⟩
  · rintro ⟨P,rfl⟩
    exact orderType_lt_omegaCK P

end AFChurchKleene

#print axioms AFChurchKleene.extendSeg
#print axioms AFChurchKleene.orderType_lt_extend
#print axioms AFChurchKleene.orderType_lt_omegaCK
#print axioms AFChurchKleene.type_lt_omegaCK_of_presentation
#print axioms AFChurchKleene.cutIso
#print axioms AFChurchKleene.lt_omegaCK_iff
