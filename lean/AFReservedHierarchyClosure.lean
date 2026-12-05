import AFReserveJumpHierarchy
import AFRelativeJump

/-!
Selected-row reducibility in a computably reserved hierarchy, with the exact
semantic jump of AFRelativeJump. This supplies the lower-completeness and
downward closure used for the KB branch. It does not identify this class
with the full-ℕ presentation or with Δ¹₁, and does not need a computable
universal indexed interpreter.
-/

namespace AFReservedHierarchyClosure

open AFReserveJumpHierarchy AFKBQueryComputability AFKBUniversalDecision

/-- The two Boolean fields of an order have ordinary recursive programs. -/
structure EffectiveOrder (P : OrderCode) : Prop where
  accepts : Computable P.accepts
  before : Computable (fun p : ℕ × ℕ => P.before p.1 p.2)

private theorem test_primrec (t : ℕ) : Primrec (fun a : ℕ => decide (a = t)) :=
  (Primrec.eq.comp Primrec.id (Primrec.const t)).decide

theorem EffectiveOrder.snoc {P : OrderCode} (h : EffectiveOrder P) (t : ℕ) :
    EffectiveOrder (P.snoc t) := by
  let c (a : ℕ) : Bool := decide (a = t)
  have hc : Computable c := (test_primrec t).to_comp
  refine ⟨?_, ?_⟩
  · apply (hc.cond (Computable.const true) h.accepts).of_eq
    intro a
    by_cases ha : a = t <;> simp [OrderCode.snoc, c, ha]
  · have hl : Computable (fun p : ℕ × ℕ => c p.1) := hc.comp Computable.fst
    have hr : Computable (fun p : ℕ × ℕ => c p.2) := hc.comp Computable.snd
    have ha : Computable (fun p : ℕ × ℕ => P.accepts p.1) :=
      h.accepts.comp Computable.fst
    apply (hl.cond (Computable.const false) (hr.cond ha h.before)).of_eq
    intro p
    by_cases h₁ : p.1 = t <;> by_cases h₂ : p.2 = t <;>
      simp [OrderCode.snoc, c, h₁, h₂]

/-- To read one selected row, make exactly one query at its paired column address. -/
theorem column_computable (P : OrderCode) (H : Rows) {a : ℕ}
    (ha : P.accepts a = true) : ComputableIn {asOracle (allJoin P H)} (H a) := by
  change RecursiveIn {asOracle (allJoin P H)} (asOracle (H a))
  apply RecursiveIn.iff_nat.mpr
  have hJoin : Nat.RecursiveIn {asOracle (allJoin P H)} (asOracle (allJoin P H)) :=
    .oracle _ (by simp)
  have hPair : Primrec (fun n => Nat.pair a n) :=
    Primrec₂.natPair.comp (Primrec.const a) Primrec.id
  apply (hJoin.comp ((Primrec.nat_iff.mp hPair).recursiveIn)).of_eq
  intro n
  change (Part.some (Nat.pair a n)).bind (asOracle (allJoin P H)) = Part.some (H a n)
  rw [Part.bind_some]
  exact congrArg Part.some (allJoin_pair P H ha n)

private theorem reducible_trans {D A f : Tape} (hf : ComputableIn {asOracle D} f)
    (hD : ComputableIn {asOracle A} D) : ComputableIn {asOracle A} f := by
  change RecursiveIn {asOracle A} (asOracle f)
  exact hf.recursiveIn.subst (by
    intro g hg
    have hEq := Set.mem_singleton_iff.mp hg
    subst g
    exact hD.recursiveIn)

private theorem computableIn_self (D : Tape) : ComputableIn {asOracle D} D := by
  change RecursiveIn {asOracle D} (asOracle D)
  exact .oracle _ (by simp)

/-- The same query specialization works for any tape reducible to the larger oracle tape. -/
theorem complete_of_reduction {D A U : Tape} (hD : ComputableIn {asOracle A} D)
    (hU : UniversalSigmaOne A U) : UniversalSigmaOne D U where
  reduce f hf := hU.reduce f (hf.subst (by
    intro g hg
    have hEq := Set.mem_singleton_iff.mp hg
    subst g
    exact RecursiveIn.iff_nat.mp hD.recursiveIn))

/-- A precise witness, including ordinary computability of the coding, and an actual
well-founded order and semantic hierarchy. The tape itself need not be computable. -/
structure Witness (D : Tape) where
  order : OrderCode
  reserve : Reserve order
  effective : EffectiveOrder order
  effectiveReserve : Computable reserve.label
  linear : order.StrictLinear
  wellFounded : WellFounded order.Rel
  base : ℕ
  rows : Rows
  hierarchy : Hierarchy order AFRelativeJump.jump base rows
  selected : ℕ
  selected_accepted : order.accepts selected = true
  reads : ComputableIn {asOracle (rows selected)} D

def InClass (D : Tape) : Prop := Nonempty (Witness D)

namespace Witness

variable {D f : Tape}

theorem reads_join (w : Witness D) : ComputableIn {asOracle (allJoin w.order w.rows)} D :=
  reducible_trans w.reads (column_computable w.order w.rows w.selected_accepted)

theorem top_complete (w : Witness D) :
    UniversalSigmaOne D (AFRelativeJump.jump (allJoin w.order w.rows)) :=
  complete_of_reduction w.reads_join (AFRelativeJump.jump_complete _)

/-- An actual witness in the same class, using old raw labels and selecting the fresh top. -/
noncomputable def promote (w : Witness D) :
    Witness (AFRelativeJump.jump (allJoin w.order w.rows)) where
  order := w.order.snoc w.reserve.top
  reserve := w.reserve.next
  effective := w.effective.snoc w.reserve.top
  effectiveReserve := w.effectiveReserve.comp Computable.succ
  linear := w.order.snoc_strictLinear w.reserve.top_fresh w.linear
  wellFounded := w.order.snoc_wellFounded w.reserve.top_fresh w.wellFounded
  base := w.base
  rows := extendedRows w.order AFRelativeJump.jump w.rows w.reserve.top
  hierarchy := hierarchy_snoc w.order _ w.rows w.reserve.top_fresh w.hierarchy
  selected := w.reserve.top
  selected_accepted := by simp [OrderCode.snoc]
  reads := by
    rw [extendedRows, setRow_same]
    exact computableIn_self _

def lower (w : Witness D) (hf : ComputableIn {asOracle D} f) : Witness f where
  order := w.order
  reserve := w.reserve
  effective := w.effective
  effectiveReserve := w.effectiveReserve
  linear := w.linear
  wellFounded := w.wellFounded
  base := w.base
  rows := w.rows
  hierarchy := w.hierarchy
  selected := w.selected
  selected_accepted := w.selected_accepted
  reads := reducible_trans hf w.reads

end Witness

/-- Provides exactly the two closure properties needed by branch extraction. -/
theorem inClass_closed : ClosedClass InClass where
  complete D h := by
    obtain ⟨w⟩ := h
    exact ⟨_, ⟨w.promote⟩, w.top_complete⟩
  down U f h hf := by
    obtain ⟨w⟩ := h
    exact ⟨w.lower hf⟩

theorem branch_in_class (d : AFKleeneBrouwer.Descending)
    (hd : InClass (AFKBBranchGraph.wordName d)) :
    InClass (AFKleeneBrouwer.branch d) :=
  branch_in_closed_class InClass inClass_closed d hd

end AFReservedHierarchyClosure

#print axioms AFReservedHierarchyClosure.column_computable
#print axioms AFReservedHierarchyClosure.inClass_closed
#print axioms AFReservedHierarchyClosure.branch_in_class
