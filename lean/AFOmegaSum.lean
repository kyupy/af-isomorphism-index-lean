import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Prod.Lex.Basic

/-! Executable `ω`-sums of strict order programs on decidable natural names.
The acceptance and comparison algorithms do not use the order proofs. -/

namespace AFOmegaSum

/-- The accepted subtype, with its ambient numerical order hidden so that
all order notation in this file uses the supplied Boolean comparator. -/
def Point (accepts : ℕ → Bool) := {n : ℕ // accepts n = true}

def Point.val {accepts : ℕ → Bool} (x : Point accepts) : ℕ :=
  Subtype.val (p := fun n => accepts n = true) x

theorem Point.property {accepts : ℕ → Bool} (x : Point accepts) : accepts x.val = true :=
  Subtype.property (p := fun n => accepts n = true) x

instance {accepts : ℕ → Bool} : DecidableEq (Point accepts) :=
  inferInstanceAs (DecidableEq {n : ℕ // accepts n = true})

def Before (before : ℕ → ℕ → Bool) {accepts : ℕ → Bool}
    (a b : Point accepts) : Prop := before a.val b.val = true

structure Correct (accepts : ℕ → Bool) (before : ℕ → ℕ → Bool) : Prop where
  irrefl (a : Point accepts) : ¬ Before before a a
  trans (a b c : Point accepts) : Before before a b → Before before b c → Before before a c
  trichotomous (a b : Point accepts) : Before before a b ∨ a = b ∨ Before before b a

/-- Accept exactly the codes whose second component is a base-order name. -/
def acceptsOmega (accepts : ℕ → Bool) (n : ℕ) : Bool :=
  accepts (Nat.unpair n).2

/-- Compare block numbers first, then the names within a block.
The result on a rejected name is irrelevant. -/
def beforeOmega (before : ℕ → ℕ → Bool) (a b : ℕ) : Bool :=
  let x := Nat.unpair a
  let y := Nat.unpair b
  decide (x.1 < y.1) || (decide (x.1 = y.1) && before x.2 y.2)

def decode (accepts : ℕ → Bool) (x : Point (acceptsOmega accepts)) :
    ℕ × Point accepts :=
  ((Nat.unpair x.val).1, ⟨(Nat.unpair x.val).2, x.property⟩)

def encode (accepts : ℕ → Bool) (x : ℕ × Point accepts) :
    Point (acceptsOmega accepts) :=
  ⟨Nat.pair x.1 x.2.val, by simpa only [acceptsOmega, Nat.unpair_pair] using x.2.property⟩

@[simp] theorem encode_decode (accepts : ℕ → Bool) (x : Point (acceptsOmega accepts)) :
    encode accepts (decode accepts x) = x :=
  Subtype.ext (Nat.pair_unpair x.val)

@[simp] theorem decode_encode (accepts : ℕ → Bool) (x : ℕ × Point accepts) :
    decode accepts (encode accepts x) = x := by
  apply Prod.ext
  · change (Nat.unpair (Nat.pair x.1 x.2.val)).1 = x.1
    rw [Nat.unpair_pair]
  · apply Subtype.ext
    change (Nat.unpair (Nat.pair x.1 x.2.val)).2 = x.2.val
    rw [Nat.unpair_pair]

/-- Accepted codes are in computable bijection with block/base pairs. -/
def equiv (accepts : ℕ → Bool) : Point (acceptsOmega accepts) ≃ ℕ × Point accepts where
  toFun := decode accepts
  invFun := encode accepts
  left_inv := encode_decode accepts
  right_inv := decode_encode accepts

/-- The Boolean comparison realizes the exact lexicographic relation, even
before assuming that the supplied base comparator defines a linear order. -/
theorem beforeOmega_iff (accepts : ℕ → Bool) (before : ℕ → ℕ → Bool)
    (a b : Point (acceptsOmega accepts)) :
    Before (beforeOmega before) a b ↔
      Prod.Lex (· < ·) (Before before) (decode accepts a) (decode accepts b) := by
  rw [Prod.lex_def]
  simp [Before, beforeOmega, decode]
  rfl

/-- Well-foundedness of the Boolean program is precisely that of its base.
The reverse implication from the sum to the base uses just block zero. -/
theorem wellFounded_iff (accepts : ℕ → Bool) (before : ℕ → ℕ → Bool) :
    WellFounded (@Before (beforeOmega before) (acceptsOmega accepts)) ↔
      WellFounded (@Before before accepts) := by
  constructor
  · intro h
    refine (h.onFun (f := fun x => encode accepts (0, x))).mono ?_
    intro a b hab
    change Before (beforeOmega before) (encode accepts (0, a)) (encode accepts (0, b))
    apply (beforeOmega_iff accepts before _ _).mpr
    simpa only [decode_encode] using
      (Prod.Lex.right (ra := (· < ·)) (0 : ℕ) hab)
  · intro h
    exact ((Nat.lt_wfRel.wf.prod_lex h).onFun (f := decode accepts)).mono
      (fun a b hab => (beforeOmega_iff accepts before a b).mp hab)

/-- Package a correct raw program as a decidable linear order on accepted
names. No instance is installed globally. -/
@[instance_reducible] def linearOrder {accepts : ℕ → Bool} {before : ℕ → ℕ → Bool}
    (h : Correct accepts before) : LinearOrder (Point accepts) where
  le a b := a = b ∨ Before before a b
  lt := Before before
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (h.trans a b c hab hbc)
  le_antisymm a b hab hba := by
    rcases hab with hEq | hab
    · exact hEq
    rcases hba with hEq | hba
    · exact hEq.symm
    exact (h.irrefl a (h.trans a b a hab hba)).elim
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (hEq | hba)
      · subst b
        exact h.irrefl a hab
      · exact h.irrefl a (h.trans a b a hab hba)
    · rintro ⟨(hEq | hab), hn⟩
      · exact (hn (Or.inl hEq.symm)).elim
      · exact hab
  le_total a b := by
    rcases h.trichotomous a b with hab | hEq | hba
    · exact Or.inl (Or.inr hab)
    · exact Or.inl (Or.inl hEq)
    · exact Or.inr (Or.inr hba)
  toDecidableLE a b := inferInstanceAs (Decidable (a = b ∨ before a.val b.val = true))
  toDecidableLT a b := inferInstanceAs (Decidable (before a.val b.val = true))
  toDecidableEq := inferInstance
  min a b := if a = b ∨ before a.val b.val = true then a else b
  max a b := if a = b ∨ before a.val b.val = true then b else a
  compare a b := @compareOfLessAndEq (Point accepts) a b ⟨Before before⟩
    (inferInstanceAs (Decidable (before a.val b.val = true))) inferInstance
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare_eq_compareOfLessAndEq _ _ := rfl

/-- Strict comparison after decoding into Mathlib's lexicographic type. -/
theorem beforeOmega_iff_lt {accepts : ℕ → Bool} {before : ℕ → ℕ → Bool}
    (h : Correct accepts before) (a b : Point (acceptsOmega accepts)) :
    letI := linearOrder h
    Before (beforeOmega before) a b ↔
      toLex (decode accepts a) < toLex (decode accepts b) := by
  let _ := linearOrder h
  trans Prod.Lex (· < ·) (Before before) (decode accepts a) (decode accepts b)
  · exact beforeOmega_iff accepts before a b
  · rw [Prod.lex_def, Prod.Lex.toLex_lt_toLex]
    rfl

theorem correctOmega {accepts : ℕ → Bool} {before : ℕ → ℕ → Bool}
    (h : Correct accepts before) : Correct (acceptsOmega accepts) (beforeOmega before) := by
  let _ := linearOrder h
  constructor
  · intro a haa
    exact lt_irrefl _ ((beforeOmega_iff_lt h a a).mp haa)
  · intro a b c hab hbc
    exact (beforeOmega_iff_lt h a c).mpr
      (lt_trans ((beforeOmega_iff_lt h a b).mp hab) ((beforeOmega_iff_lt h b c).mp hbc))
  · intro a b
    rcases lt_trichotomy (toLex (decode accepts a)) (toLex (decode accepts b)) with hlt | heq | hlt
    · exact Or.inl ((beforeOmega_iff_lt h a b).mpr hlt)
    · exact Or.inr (Or.inl ((equiv accepts).injective (toLex.injective heq)))
    · exact Or.inr (Or.inr ((beforeOmega_iff_lt h b a).mpr hlt))

/-- Order isomorphism from the actual accepted natural names, ordered by the
Boolean `ω`-sum comparator, to copies of the base order indexed by ℕ. -/
def orderIso {accepts : ℕ → Bool} {before : ℕ → ℕ → Bool}
    (h : Correct accepts before) :
    letI := linearOrder h
    letI := linearOrder (correctOmega h)
    Point (acceptsOmega accepts) ≃o (ℕ ×ₗ Point accepts) := by
  letI := linearOrder h
  letI := linearOrder (correctOmega h)
  exact OrderIso.ofRelIsoLT
    { toEquiv := (equiv accepts).trans toLex
      map_rel_iff' := fun {a b} => (beforeOmega_iff_lt h a b).symm }

-- Kernel-reduced sanity checks for rejecting names, comparing within a
-- block, and comparing distinct blocks (overriding the base comparator).
private def evenNames (n : ℕ) : Bool := decide (n % 2 = 0)
private def naturalBefore (a b : ℕ) : Bool := decide (a < b)
#guard acceptsOmega evenNames (Nat.pair 3 8)
#guard !(acceptsOmega evenNames (Nat.pair 3 7))
#guard beforeOmega naturalBefore (Nat.pair 3 4) (Nat.pair 3 8)
#guard !(beforeOmega naturalBefore (Nat.pair 3 8) (Nat.pair 3 4))
#guard beforeOmega naturalBefore (Nat.pair 2 8) (Nat.pair 3 4)
#guard !(beforeOmega naturalBefore (Nat.pair 3 4) (Nat.pair 2 8))

end AFOmegaSum

#print axioms AFOmegaSum.equiv
#print axioms AFOmegaSum.beforeOmega_iff
#print axioms AFOmegaSum.wellFounded_iff
#print axioms AFOmegaSum.correctOmega
#print axioms AFOmegaSum.orderIso
