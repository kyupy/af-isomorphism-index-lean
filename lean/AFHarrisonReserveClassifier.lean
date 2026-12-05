import AFHarrisonBlockShape
import AFHarrisonReserveInputs
import AFSyntheticKBOrder

/-! The final adapter consumes the actual reserve-class least and bounded-test
theorems and the selected-chain rank bound. No new recursion or uniform bound
is asserted in this file. -/
namespace AFHarrisonReserveClassifier

open scoped Ordinal
open Set AFReserveJumpHierarchy AFKBQueryComputability AFRelativeJump
open AFReservedHierarchyClosure AFChurchKleene AFHarrisonBlockLength
open AFHarrisonIntervalCore AFReserveLeast AFHarrisonReserveInputs
open AFHarrisonBlockShape AFHarrisonPlateauRanks
open AFKleeneBrouwer

/-- Outstanding analytic input, stated for the selected well-founded
descending chain of intervals, not all intervals of all blocks. -/
def SelectedBounds (L : Type) [LinearOrder L] : Prop :=
  ∀ (b : L) (x : ℕ → L), SelectedChain b x →
    ∀ hwf : ∀ n, (Icc (x n) b).IsWF,
      ∃ β < omegaCK, ∀ n, closedRank (x n) b (hwf n) ≤ β

/-- Actual reserve-class inputs give all the effective order data.
The well-founded class theorem is supplied separately. -/
noncomputable def blockInputOfAllWF {A : Type} {raw : A → A → Prop}
    {L : Type} [lin : LinearOrder L]
    (rawIso : raw ≃r ((· < ·) : L → L → Prop)) (M : Presentation L)
    (hNo : ¬ HasClassDescent M.code)
    (ill : ¬ WellFounded ((· < ·) : L → L → Prop))
    (hWF : ∀ b : L, (block b).IsWF) : PositiveBlockInput raw := by
  have ne : Nonempty L := by
    by_contra h
    exact ill ⟨fun x => (h ⟨x⟩).elim⟩
  let a := (exists_least_point M hNo ne).choose
  have ha := (exists_least_point M hNo ne).choose_spec
  have both := block_effective_inputs M hNo
  have hc : Countable L :=
    (show Function.Injective (fun x : L => (M.names x).val) from
      fun _ _ he => M.names.injective (Subtype.ext he)).countable
  exact {
    L := L
    lin := lin
    countable := hc
    rawIso := rawIso
    presentation := M
    allWF := hWF
    least := a
    least_le := ha
    ill := ill
    admissible := ClassSet M
    effectiveLeast := both.1
    tooLongEffective := both.2 }



/-- Variant using the selected-chain endpoint bound directly. -/
noncomputable def blockInputOfReserve {A : Type} {raw : A → A → Prop}
    {L : Type} [lin : LinearOrder L]
    (rawIso : raw ≃r ((· < ·) : L → L → Prop)) (M : Presentation L)
    (hNo : ¬ HasClassDescent M.code)
    (ill : ¬ WellFounded ((· < ·) : L → L → Prop))
    (bound : SelectedBounds L) : PositiveBlockInput raw :=
  blockInputOfAllWF rawIso M hNo ill (fun b => class_isWF_of_selected_bound M hNo b (bound b))

/-- A fresh carrier avoids inheriting the unrelated natural-number order
of the raw accepted-name subtype. -/
structure KBLine (S : Tree) where
  point : AFSyntheticKBOrder.Point (AFSyntheticKBOrder.codeTree S)

namespace KBLine

variable {S : Tree}

def kbLt (x y : KBLine S) : Prop :=
  AFSyntheticKBOrder.Before (AFSyntheticKBOrder.codeTree S) x.point y.point

instance : DecidableRel (@kbLt S) := fun _ _ => inferInstanceAs (Decidable (_ = (true : Bool)))

instance : IsStrictTotalOrder (KBLine S) kbLt where
  irrefl x := (AFSyntheticKBOrder.codeTree_correct S).irrefl x.point
  trans x y z := (AFSyntheticKBOrder.codeTree_correct S).trans x.point y.point z.point
  trichotomous x y hxy hyx := by
    rcases (AFSyntheticKBOrder.codeTree_correct S).trichotomous x.point y.point with h | h | h
    · exact (hxy h).elim
    · cases x
      cases y
      exact congrArg KBLine.mk h
    · exact (hyx h).elim

instance : LinearOrder (KBLine S) := linearOrderOfSTO kbLt

end KBLine

/-- The literal canonical raw program; no new coding of natural names occurs. -/
def kbCode (S : Tree) : OrderCode :=
  ⟨(AFSyntheticKBOrder.codeTree S).accepts, (AFSyntheticKBOrder.codeTree S).before⟩

theorem kbDomain_primrec (S : Tree) (hS : Primrec S.accepts) : Primrec (kbCode S).accepts := by
  have hD : Primrec AFSyntheticKBOrder.decodeWord := Primrec.decode₂
  have hmem : Primrec₂ (fun (_ : ℕ) (s : List ℕ) => S.accepts s) := hS.comp₂ Primrec₂.right
  apply (Primrec.option_casesOn hD (Primrec.const false) hmem).of_eq
  intro n
  cases h : AFSyntheticKBOrder.decodeWord n <;> simp [kbCode, AFSyntheticKBOrder.codeTree, h]

/-- Canonical accepted-name presentation of the synchronized KB order. -/
def kbPresentation (S : Tree) (ha : Primrec S.accepts)
    (hb : Primrec₂ (AFSyntheticKBOrder.codeTree S).before) : Presentation (KBLine S) where
  code := kbCode S
  accepts := (kbDomain_primrec S ha).to_comp
  before := hb.to_comp
  names := {
    toEquiv := ⟨fun x => x.point, fun n => ⟨n⟩, fun _ => rfl, fun _ => rfl⟩
    map_rel_iff' := by
      intro a b
      change (kbCode S).Rel a.point.val b.point.val ↔ KBLine.kbLt a b
      exact ⟨fun h => h.2.2, fun h => ⟨a.point.property, b.point.property, h⟩⟩ }

def kbRawIso (S : Tree) :
    (fun a b : Node S => Lt a.val b.val) ≃r ((· < ·) : KBLine S → KBLine S → Prop) where
  toEquiv := (AFSyntheticKBOrder.nodeEquiv S).symm.trans
    ⟨KBLine.mk, KBLine.point, fun _ => rfl, fun _ => rfl⟩
  map_rel_iff' := by
    intro a b
    change AFSyntheticKBOrder.Before (AFSyntheticKBOrder.codeTree S)
      (AFSyntheticKBOrder.ofNode S a) (AFSyntheticKBOrder.ofNode S b) ↔ Lt a.val b.val
    simpa only [AFSyntheticKBOrder.to_of] using
      (AFSyntheticKBOrder.before_iff S (AFSyntheticKBOrder.ofNode S a) (AFSyntheticKBOrder.ofNode S b))

theorem kbNoClassDescent (S : Tree)
    (noDesc : ∀ g : ℕ → AFSyntheticKBOrder.Point (AFSyntheticKBOrder.codeTree S),
      (∀ n, AFSyntheticKBOrder.Before (AFSyntheticKBOrder.codeTree S) (g (n+1)) (g n)) →
      ¬ InClass (fun n => (g n).val)) :
    ¬ HasClassDescent (kbCode S) := by
  rintro ⟨g, hg, step⟩
  let pts (n : ℕ) : AFSyntheticKBOrder.Point (AFSyntheticKBOrder.codeTree S) :=
    ⟨g n, (step n).2.1⟩
  exact noDesc pts (fun n => (step n).2.2) hg


theorem kbIllFounded (S : Tree) (branch : HasBranch S) :
    ¬ WellFounded ((· < ·) : KBLine S → KBLine S → Prop) := by
  intro h
  apply (wellFounded_iff_no_branch S).mp _ branch
  exact ((h.onFun (f := kbRawIso S)).mono (fun _ _ hs => (kbRawIso S).map_rel_iff.mpr hs))

/-- Canonical raw classifier from the final all-blocks well-foundedness provider. -/
theorem canonicalRawTailOfAllWF (S : Tree)
    (ha : Primrec S.accepts) (hb : Primrec₂ (AFSyntheticKBOrder.codeTree S).before)
    (branch : HasBranch S)
    (noDesc : ∀ g : ℕ → AFSyntheticKBOrder.Point (AFSyntheticKBOrder.codeTree S),
      (∀ n, AFSyntheticKBOrder.Before (AFSyntheticKBOrder.codeTree S) (g (n+1)) (g n)) →
      ¬ InClass (fun n => (g n).val))
    (hWF : ∀ b : KBLine S, (block b).IsWF) :
    ∃ γ : Ordinal.{0}, γ < omegaCK ∧ Nonempty
      ((fun a b : Node S => Lt a.val b.val) ≃r
        ((· < ·) : (AFHarrisonTail.HarrisonCells omegaCK ℚ ⊕ₗ γ.ToType) → _ → Prop)) :=
  tailFromBlockInput (blockInputOfAllWF (kbRawIso S) (kbPresentation S ha hb)
    (kbNoClassDescent S noDesc) (kbIllFounded S branch) hWF)

/-- Conditional only on the genuine selected-chain bound and the already
verified inputs for the synchronized canonical KB program. Its conclusion
is definitionally the recovered source's `KBHarrisonTail omegaCK S`. -/
theorem canonicalRawTail (S : Tree)
    (ha : Primrec S.accepts) (hb : Primrec₂ (AFSyntheticKBOrder.codeTree S).before)
    (branch : HasBranch S)
    (noDesc : ∀ g : ℕ → AFSyntheticKBOrder.Point (AFSyntheticKBOrder.codeTree S),
      (∀ n, AFSyntheticKBOrder.Before (AFSyntheticKBOrder.codeTree S) (g (n+1)) (g n)) →
      ¬ InClass (fun n => (g n).val))
    (selected : SelectedBounds (KBLine S)) :
    ∃ γ : Ordinal.{0}, γ < omegaCK ∧ Nonempty
      ((fun a b : Node S => Lt a.val b.val) ≃r
        ((· < ·) : (AFHarrisonTail.HarrisonCells omegaCK ℚ ⊕ₗ γ.ToType) → _ → Prop)) := by
  exact tailFromBlockInput (blockInputOfReserve (kbRawIso S) (kbPresentation S ha hb)
    (kbNoClassDescent S noDesc) (kbIllFounded S branch) selected)

end AFHarrisonReserveClassifier

#print axioms AFHarrisonReserveClassifier.canonicalRawTail

#print axioms AFHarrisonReserveClassifier.canonicalRawTailOfAllWF
