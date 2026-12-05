import AFNumericSkolem

/-!
# Arithmetical consistency of numeric jump-hierarchy rows

A named base index is accompanied by an arithmetical leastness certificate.
For a nonbase in-domain row, zero means no bounded halting certificate at
any budget, and one means some bounded halting certificate. This interface
does not assert that an arbitrary bounded verifier decides the real jump.
-/

namespace AFHierarchyRows

open AFNumericSkolem

structure Presentation where
  inDomain : Nat → Bool
  before : Nat → Nat → Bool
  base : Nat

abbrev Oracle := Nat → Nat
abbrev Verifier := Oracle → Nat → Nat → Bool
abbrev Halting := Oracle → Nat → Prop

/-- An external verifier must satisfy this theorem for the intended halting semantics. -/
def Verifies (verify : Verifier) (halts : Halting) : Prop :=
  ∀ D q, (∃ fuel, verify D q fuel = true) ↔ halts D q

/-- Accept a bounded evaluator's explicit answer, irrespective of its numeric value. -/
def ofBounded (run : Oracle → Nat → Nat → Option Nat) : Verifier :=
  fun D q fuel => (run D q fuel).isSome

theorem verifies_ofBounded (run : Oracle → Nat → Nat → Option Nat) (halts : Halting)
    (h : ∀ D q, (∃ fuel v, run D q fuel = some v) ↔ halts D q) :
    Verifies (ofBounded run) halts := by
  intro D q
  rw [← h D q]
  constructor
  · rintro ⟨fuel, hfuel⟩
    cases hr : run D q fuel with
    | none => simp [ofBounded, hr] at hfuel
    | some v => exact ⟨fuel, v, hr⟩
  · rintro ⟨fuel, v, hv⟩
    exact ⟨fuel, by simp [ofBounded, hv]⟩

/-- H is one oracle encoding pair-indexed rows. -/
def row (H : Oracle) (x q : Nat) : Nat :=
  H (Nat.pair x q)

/-- Strict predecessors keep their own row address in the join; all other entries read zero. -/
def predecessorJoin (P : Presentation) (H : Oracle) (x : Nat) : Oracle :=
  fun i => if P.inDomain i.unpair.1 && P.before i.unpair.1 x then H i else 0

theorem predecessorJoin_pair (P : Presentation) (H : Oracle) (x y q : Nat) :
    predecessorJoin P H x (Nat.pair y q) =
      if P.inDomain y && P.before y x then row H y q else 0 := by
  simp only [predecessorJoin, Nat.unpair_pair, row]

/-- Base validity is not treated as decidable; it includes this numeric universal condition. -/
def BaseCorrect (P : Presentation) : Prop :=
  P.inDomain P.base = true ∧ ∀ x, P.inDomain x = true → P.before x P.base = false

def baseTest (P : Presentation) (x : Nat) : Bool :=
  !P.inDomain x || !P.before x P.base

theorem baseTest_iff (P : Presentation) (x : Nat) :
    baseTest P x = true ↔ (P.inDomain x = true → P.before x P.base = false) := by
  cases hd : P.inDomain x <;> cases hb : P.before x P.base <;> simp [baseTest, hd, hb]

def usesJump (P : Presentation) (x : Nat) : Bool :=
  P.inDomain x && (x != P.base)

/-- Outside-domain and base rows must be zero; active rows are canonical bits. -/
def shape (active : Bool) (v : Nat) : Bool :=
  if active then v == 0 || v == 1 else v == 0

/-- If the active row says zero, this budget must not certify halting. -/
def zeroTest (active : Bool) (v : Nat) (haltAt : Bool) : Bool :=
  !active || v != 0 || !haltAt

/-- If the active row says nonzero, some budget must certify halting. -/
def positiveTest (active : Bool) (v : Nat) (haltAt : Bool) : Bool :=
  !active || v == 0 || haltAt

/-- The three Boolean phases give the exact characteristic-bit conditions. -/
theorem phases_iff (active : Bool) (v : Nat) (b : Nat → Bool) :
    (shape active v = true ∧ (∀ fuel, zeroTest active v (b fuel) = true) ∧
      (∃ fuel, positiveTest active v (b fuel) = true)) ↔
    (if active then
      (v = 0 ∧ ¬ ∃ fuel, b fuel = true) ∨ (v = 1 ∧ ∃ fuel, b fuel = true)
     else v = 0) := by
  cases active with
  | false => simp [shape, zeroTest, positiveTest]
  | true =>
    by_cases hz : v = 0
    · subst v
      simp [shape, zeroTest, positiveTest, not_exists]
    · by_cases hp : v = 1
      · subst v
        simp [shape, zeroTest, positiveTest]
      · simp [shape, zeroTest, positiveTest, hz, hp]

def rowShape (P : Presentation) (H : Oracle) (x q : Nat) : Bool :=
  shape (usesJump P x) (row H x q)

def rowZero (P : Presentation) (verify : Verifier) (H : Oracle) (x q fuel : Nat) : Bool :=
  zeroTest (usesJump P x) (row H x q) (verify (predecessorJoin P H x) q fuel)

def rowPositive (P : Presentation) (verify : Verifier) (H : Oracle) (x q fuel : Nat) : Bool :=
  positiveTest (usesJump P x) (row H x q) (verify (predecessorJoin P H x) q fuel)

def RowCorrect (P : Presentation) (halts : Halting) (H : Oracle) (x q : Nat) : Prop :=
  if usesJump P x then
    (row H x q = 0 ∧ ¬ halts (predecessorJoin P H x) q) ∨
      (row H x q = 1 ∧ halts (predecessorJoin P H x) q)
  else row H x q = 0

def HierarchyCorrect (P : Presentation) (halts : Halting) (H : Oracle) : Prop :=
  BaseCorrect P ∧ ∀ x q, RowCorrect P halts H x q

/-- The semantic characteristic bit, separate from the executable bounded atoms. -/
noncomputable def characteristic (halts : Halting) (D : Oracle) (q : Nat) : Nat := by
  classical
  exact if halts D q then 1 else 0

theorem rowCorrect_iff_characteristic (P : Presentation) (halts : Halting)
    (H : Oracle) (x q : Nat) :
    RowCorrect P halts H x q ↔
      row H x q = if usesJump P x then characteristic halts (predecessorJoin P H x) q else 0 := by
  classical
  by_cases hh : halts (predecessorJoin P H x) q <;>
    cases ha : usesJump P x <;> simp [RowCorrect, characteristic, ha, hh]

theorem hierarchy_outside_zero (P : Presentation) (halts : Halting)
    (H : Oracle) (h : HierarchyCorrect P halts H) (x q : Nat) (hx : P.inDomain x = false) :
    row H x q = 0 := by
  simpa [RowCorrect, usesJump, hx] using h.2 x q

theorem hierarchy_base_zero (P : Presentation) (halts : Halting)
    (H : Oracle) (h : HierarchyCorrect P halts H) (q : Nat) :
    row H P.base q = 0 := by
  simpa [RowCorrect, usesJump] using h.2 P.base q

theorem hierarchy_nonbase_zero_iff (P : Presentation) (halts : Halting)
    (H : Oracle) (h : HierarchyCorrect P halts H) (x q : Nat)
    (hDom : P.inDomain x = true) (hBase : x ≠ P.base) :
    row H x q = 0 ↔ ¬ halts (predecessorJoin P H x) q := by
  have hr := (rowCorrect_iff_characteristic P halts H x q).1 (h.2 x q)
  classical
  rw [hr]
  simp [usesJump, hDom, hBase, characteristic]

theorem rowChecks_iff (P : Presentation) (verify : Verifier) (halts : Halting)
    (hv : Verifies verify halts) (H : Oracle) (x q : Nat) :
    (rowShape P H x q = true ∧ (∀ fuel, rowZero P verify H x q fuel = true) ∧
      (∃ fuel, rowPositive P verify H x q fuel = true)) ↔ RowCorrect P halts H x q := by
  unfold rowShape rowZero rowPositive RowCorrect
  simpa only [hv (predecessorJoin P H x) q] using
    phases_iff (usesJump P x) (row H x q) (verify (predecessorJoin P H x) q)

private def baseFormula (P : Presentation) : NumberFormula :=
  .and (.atom fun _ _ => P.inDomain P.base = true)
    (.all (.atom fun _ xs => baseTest P (xs.getD 0 0) = true))

/-- Actual first-order numeric formula: universally test each row and query;
zero has a universal budget condition; one has an existential certificate budget. -/
def formula (P : Presentation) (verify : Verifier) : NumberFormula :=
  .and (baseFormula P) (.all (.all
    (.and (.atom fun H xs => rowShape P H (xs.getD 1 0) (xs.getD 0 0) = true)
      (.and
        (.all (.atom fun H xs => rowZero P verify H
          (xs.getD 2 0) (xs.getD 1 0) (xs.getD 0 0) = true))
        (.ex (.atom fun H xs => rowPositive P verify H
          (xs.getD 2 0) (xs.getD 1 0) (xs.getD 0 0) = true))))))

/-- No correctness property of the verifier is presumed in the formula itself. -/
theorem formula_eval (P : Presentation) (verify : Verifier) (H : Oracle) :
    (formula P verify).eval H [] ↔
      BaseCorrect P ∧ ∀ x q,
        rowShape P H x q = true ∧
        (∀ fuel, rowZero P verify H x q fuel = true) ∧
        (∃ fuel, rowPositive P verify H x q fuel = true) := by
  have hb : (P.inDomain P.base = true ∧ (∀ x, baseTest P x = true)) ↔ BaseCorrect P := by
    simp only [baseTest_iff, BaseCorrect]
  exact and_congr hb Iff.rfl

theorem formula_iff_hierarchy (P : Presentation) (verify : Verifier) (halts : Halting)
    (hv : Verifies verify halts) (H : Oracle) :
    (formula P verify).eval H [] ↔ HierarchyCorrect P halts H := by
  simp only [formula_eval, HierarchyCorrect, rowChecks_iff P verify halts hv]

/-- The actual row formula can now use the proved numeric Skolem reduction. -/
theorem hierarchy_iff_joined_tests (P : Presentation) (verify : Verifier) (halts : Halting)
    (hv : Verifies verify halts) (H : Oracle) :
    HierarchyCorrect P halts H ↔
      ∃ z : Nat → Nat, track z 0 = H ∧ ∀ q : Nat, (formula P verify).test [] z q :=
  (formula_iff_hierarchy P verify halts hv H).symm.trans
    ((formula P verify).eval_iff_joined_tests H [])

end AFHierarchyRows
