import Mathlib.Data.Nat.Pairing

/-!
A syntactic append operation on Boolean-coded domains. Reserving unused raw names *before*
choosing the hierarchy lets us maintain literal query addresses. A hierarchy of a full-`ℕ`
order has no reserved name; turning one into this format while transporting its row reductions
requires a separate recoding/relative interpreter theorem.
-/

namespace AFReserveJumpHierarchy

structure OrderCode where
  accepts : ℕ → Bool
  before : ℕ → ℕ → Bool

namespace OrderCode

def Rel (P : OrderCode) (a b : ℕ) : Prop :=
  P.accepts a = true ∧ P.accepts b = true ∧ P.before a b = true

def snoc (P : OrderCode) (t : ℕ) : OrderCode where
  accepts a := if a = t then true else P.accepts a
  before a b := if a = t then false else if b = t then P.accepts a else P.before a b

theorem ne_of_accepts_of_fresh {P : OrderCode} {a t : ℕ}
    (ha : P.accepts a = true) (ht : P.accepts t = false) : a ≠ t := by
  intro h
  subst a
  simp [ht] at ha

theorem snoc_rel_iff (P : OrderCode) {t a b : ℕ} (ht : P.accepts t = false) :
    (P.snoc t).Rel a b ↔ P.Rel a b ∨ (P.accepts a = true ∧ b = t) := by
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp [Rel, snoc, ht, ha, hb]

structure StrictLinear (P : OrderCode) : Prop where
  irrefl : ∀ a, ¬ P.Rel a a
  trans : ∀ {a b c}, P.Rel a b → P.Rel b c → P.Rel a c
  total : ∀ {a b}, P.accepts a = true → P.accepts b = true → a ≠ b →
    P.Rel a b ∨ P.Rel b a

theorem snoc_strictLinear (P : OrderCode) {t : ℕ}
    (ht : P.accepts t = false) (hP : P.StrictLinear) : (P.snoc t).StrictLinear := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases (P.snoc_rel_iff ht).1 ha with h | ⟨h, he⟩
    · exact hP.irrefl a h
    · exact ne_of_accepts_of_fresh h ht he
  · intro a b c hab hbc
    apply (P.snoc_rel_iff ht).2
    rcases (P.snoc_rel_iff ht).1 hab with hab' | ⟨_, hbt⟩
    · rcases (P.snoc_rel_iff ht).1 hbc with hbc' | ⟨_, hct⟩
      · exact Or.inl (hP.trans hab' hbc')
      · exact Or.inr ⟨hab'.1, hct⟩
    · have hb : P.accepts b = true := by
        rcases (P.snoc_rel_iff ht).1 hbc with h | ⟨h, _⟩
        · exact h.1
        · exact h
      exact (ne_of_accepts_of_fresh hb ht hbt).elim
  · intro a b ha hb hab
    by_cases ha' : a = t
    · have hb' : b ≠ t := fun h => hab (ha'.trans h.symm)
      have hbold : P.accepts b = true := by simpa [snoc, hb'] using hb
      exact Or.inr ((P.snoc_rel_iff ht).2 (Or.inr ⟨hbold, ha'⟩))
    · have haold : P.accepts a = true := by simpa [snoc, ha'] using ha
      by_cases hb' : b = t
      · exact Or.inl ((P.snoc_rel_iff ht).2 (Or.inr ⟨haold, hb'⟩))
      · have hbold : P.accepts b = true := by simpa [snoc, hb'] using hb
        rcases hP.total haold hbold hab with h | h
        · exact Or.inl ((P.snoc_rel_iff ht).2 (Or.inl h))
        · exact Or.inr ((P.snoc_rel_iff ht).2 (Or.inl h))

theorem snoc_wellFounded (P : OrderCode) {t : ℕ} (ht : P.accepts t = false)
    (hP : WellFounded P.Rel) : WellFounded (P.snoc t).Rel := by
  have oldAcc : ∀ b, b ≠ t → Acc (P.snoc t).Rel b := by
    intro b
    refine hP.induction (C := fun a => a ≠ t → Acc (P.snoc t).Rel a) b ?_
    intro x ih hx
    apply Acc.intro
    intro y hy
    rcases (P.snoc_rel_iff ht).1 hy with h | ⟨_, hxt⟩
    · exact ih y h (ne_of_accepts_of_fresh h.1 ht)
    · exact (hx hxt).elim
  refine ⟨?_⟩
  intro b
  by_cases hb : b = t
  · subst b
    apply Acc.intro
    intro a ha
    have haold : P.accepts a = true := by
      rcases (P.snoc_rel_iff ht).1 ha with h | ⟨h, _⟩
      · exact h.1
      · exact h
    exact oldAcc a (ne_of_accepts_of_fresh haold ht)
  · exact oldAcc b hb

def IsLeast (P : OrderCode) (base : ℕ) : Prop :=
  P.accepts base = true ∧ ∀ a, P.accepts a = true → a ≠ base → P.Rel base a

theorem snoc_isLeast (P : OrderCode) {t base : ℕ} (ht : P.accepts t = false)
    (hbase : P.IsLeast base) : (P.snoc t).IsLeast base := by
  have hbt : base ≠ t := ne_of_accepts_of_fresh hbase.1 ht
  refine ⟨?_, ?_⟩
  · simpa [snoc, hbt] using hbase.1
  · intro a ha hab
    apply (P.snoc_rel_iff ht).2
    by_cases hat : a = t
    · exact Or.inr ⟨hbase.1, hat⟩
    · have haold : P.accepts a = true := by simpa [snoc, hat] using ha
      exact Or.inl (hbase.2 a haold hab)

end OrderCode

structure Reserve (P : OrderCode) where
  label : ℕ → ℕ
  injective : Function.Injective label
  fresh : ∀ n, P.accepts (label n) = false

namespace Reserve

variable {P : OrderCode}

def top (R : Reserve P) : ℕ := R.label 0

theorem top_fresh (R : Reserve P) : P.accepts R.top = false := R.fresh 0

/-- Reuse the unused tail of the very same reserve stream. -/
def next (R : Reserve P) : Reserve (P.snoc R.top) where
  label n := R.label n.succ
  injective := fun _ _ h => Nat.succ.inj (R.injective h)
  fresh n := by
    have hn : R.label n.succ ≠ R.top := fun h => Nat.succ_ne_zero n (R.injective h)
    simpa [OrderCode.snoc, hn] using R.fresh n.succ

end Reserve

abbrev Tape := ℕ → ℕ

abbrev Rows := ℕ → Tape

def priorJoin (P : OrderCode) (H : Rows) (a : ℕ) (q : ℕ) : ℕ :=
  let p := Nat.unpair q
  if P.accepts p.1 = true ∧ P.before p.1 a = true then H p.1 p.2 else 0

def allJoin (P : OrderCode) (H : Rows) (q : ℕ) : ℕ :=
  let p := Nat.unpair q
  if P.accepts p.1 = true then H p.1 p.2 else 0

def setRow (H : Rows) (t : ℕ) (K : Tape) (b : ℕ) : Tape :=
  if b = t then K else H b

theorem setRow_same (H : Rows) (t : ℕ) (K : Tape) : setRow H t K t = K := by
  simp [setRow]

theorem setRow_of_ne (H : Rows) (K : Tape) {a t : ℕ} (ha : a ≠ t) :
    setRow H t K a = H a := by simp [setRow, ha]

/-- Every old join is literally the same tape, with no reindexing of queries. -/
theorem priorJoin_snoc_old (P : OrderCode) (H : Rows) (K : Tape)
    {t a : ℕ} (ht : P.accepts t = false) (ha : a ≠ t) :
    priorJoin (P.snoc t) (setRow H t K) a = priorJoin P H a := by
  funext q
  by_cases hb : (Nat.unpair q).1 = t
  · simp [priorJoin, OrderCode.snoc, hb, ht]
  · simp [priorJoin, OrderCode.snoc, setRow, hb, ha]

/-- The fresh top sees precisely the old full join, independently of its own row. -/
theorem priorJoin_snoc_top (P : OrderCode) (H : Rows) (K : Tape)
    {t : ℕ} (ht : P.accepts t = false) :
    priorJoin (P.snoc t) (setRow H t K) t = allJoin P H := by
  funext q
  by_cases hb : (Nat.unpair q).1 = t
  · simp [priorJoin, allJoin, OrderCode.snoc, hb, ht]
  · by_cases hc : P.accepts (Nat.unpair q).1 = true <;>
      simp [priorJoin, allJoin, OrderCode.snoc, setRow, hb, hc]

theorem allJoin_pair (P : OrderCode) (H : Rows) {a : ℕ}
    (ha : P.accepts a = true) (n : ℕ) : allJoin P H (Nat.pair a n) = H a n := by
  simp [allJoin, Nat.unpair_pair, ha]

/-- A pinned least zero row, with a supplied semantic operator at every other accepted row. -/
structure Hierarchy (P : OrderCode) (J : Tape → Tape) (base : ℕ) (H : Rows) : Prop where
  least : P.IsLeast base
  zero : H base = fun _ => 0
  step : ∀ a, P.accepts a = true → a ≠ base → H a = J (priorJoin P H a)

def extendedRows (P : OrderCode) (J : Tape → Tape) (H : Rows) (t : ℕ) : Rows :=
  setRow H t (J (allJoin P H))

theorem hierarchy_snoc (P : OrderCode) (J : Tape → Tape) (H : Rows)
    {t base : ℕ} (ht : P.accepts t = false) (hH : Hierarchy P J base H) :
    Hierarchy (P.snoc t) J base (extendedRows P J H t) := by
  have hbt : base ≠ t := OrderCode.ne_of_accepts_of_fresh hH.least.1 ht
  refine ⟨P.snoc_isLeast ht hH.least, ?_, ?_⟩
  · rw [extendedRows, setRow_of_ne H _ hbt]
    exact hH.zero
  · intro a ha hab
    rw [extendedRows]
    by_cases hat : a = t
    · subst a
      rw [priorJoin_snoc_top P H _ ht, setRow_same]
    · have haold : P.accepts a = true := by simpa [OrderCode.snoc, hat] using ha
      rw [priorJoin_snoc_old P H _ ht hat, setRow_of_ne H _ hat]
      exact hH.step a haold hab

end AFReserveJumpHierarchy

#print axioms AFReserveJumpHierarchy.OrderCode.snoc_wellFounded
#print axioms AFReserveJumpHierarchy.priorJoin_snoc_old
#print axioms AFReserveJumpHierarchy.priorJoin_snoc_top
#print axioms AFReserveJumpHierarchy.hierarchy_snoc
