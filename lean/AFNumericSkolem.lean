import Mathlib.Data.Nat.Pairing

/-!
# Numeric Skolem witnesses in one oracle

Interpret a finite prenex string of numeric quantifiers without conflating
its existential number choices with the external existential oracle.
Each Skolem value can depend only on preceding universal number values.
The final universal variable is one natural-number code for their tuple.
-/

namespace AFNumericSkolem

inductive Quantifier where
  | all | ex

def Holds : List Quantifier → (List Nat → Prop) → Prop
  | [], M => M []
  | .all :: qs, M => ∀ n, Holds qs (fun xs => M (n :: xs))
  | .ex :: qs, M => ∃ n, Holds qs (fun xs => M (n :: xs))

def dual : List Quantifier → List Quantifier
  | [] => []
  | .all :: qs => .ex :: dual qs
  | .ex :: qs => .all :: dual qs

/-- Negation switches each numeric quantifier and negates only the matrix. -/
theorem not_holds_iff (qs : List Quantifier) (M : List Nat → Prop) :
    ¬ Holds qs M ↔ Holds (dual qs) (fun xs => ¬ M xs) := by
  induction qs generalizing M with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | all => simp only [Holds, dual, not_forall, ih]
    | ex => simp only [Holds, dual, not_exists, ih]

/-- The matrix is inspected only at assignments of the appropriate length. -/
theorem holds_congr (qs : List Quantifier) {M N : List Nat → Prop}
    (h : ∀ xs, xs.length = qs.length → (M xs ↔ N xs)) :
    Holds qs M ↔ Holds qs N := by
  induction qs generalizing M N with
  | nil => exact h [] rfl
  | cons q qs ih =>
    have hi (n : Nat) : Holds qs (fun xs => M (n :: xs)) ↔
        Holds qs (fun xs => N (n :: xs)) :=
      ih (fun xs hx => h (n :: xs) (congrArg Nat.succ hx))
    cases q with
    | all => simpa only [Holds] using forall_congr' hi
    | ex => simpa only [Holds] using exists_congr hi

theorem holds_append (ps qs : List Quantifier) (M : List Nat → Prop) :
    Holds (ps ++ qs) M ↔
      Holds ps (fun xs => Holds qs (fun ys => M (xs ++ ys))) := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | all => simp only [List.cons_append, Holds, ih]
    | ex => simp only [List.cons_append, Holds, ih]

private theorem holds_and_right (qs : List Quantifier) (M : List Nat → Prop) (Q : Prop) :
    Holds qs (fun xs => M xs ∧ Q) ↔ Holds qs M ∧ Q := by
  induction qs generalizing M with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | all => simp only [Holds, ih, forall_and_right]
    | ex => simp only [Holds, ih, exists_and_right]

private theorem exists_or_const (M : Nat → Prop) (Q : Prop) :
    (∃ n, M n ∨ Q) ↔ (∃ n, M n) ∨ Q := by
  constructor
  · rintro ⟨n, hn | hq⟩
    · exact Or.inl ⟨n, hn⟩
    · exact Or.inr hq
  · rintro (⟨n, hn⟩ | hq)
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hq⟩

private theorem holds_or_right (qs : List Quantifier) (M : List Nat → Prop) (Q : Prop) :
    Holds qs (fun xs => M xs ∨ Q) ↔ Holds qs M ∨ Q := by
  induction qs generalizing M with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | all => simp only [Holds, ih, forall_or_right]
    | ex => simp only [Holds, ih, exists_or_const]

private theorem holds_append_split (op : Prop → Prop → Prop) (ps qs : List Quantifier)
    (M N : List Nat → Prop) :
    Holds (ps ++ qs) (fun zs => op (M (zs.take ps.length)) (N (zs.drop ps.length))) ↔
      Holds ps (fun xs => Holds qs (fun ys => op (M xs) (N ys))) := by
  rw [holds_append]
  apply holds_congr ps
  intro xs hx
  apply holds_congr qs
  intro ys _
  rw [← hx, List.take_append_length, List.drop_append_length]

/-- Export the binders of two independent prenex subformulas across conjunction. -/
theorem and_holds_iff (ps qs : List Quantifier) (M N : List Nat → Prop) :
    (Holds ps M ∧ Holds qs N) ↔
      Holds (ps ++ qs) (fun zs => M (zs.take ps.length) ∧ N (zs.drop ps.length)) := by
  have hl (xs : List Nat) :
      Holds qs (fun ys => M xs ∧ N ys) ↔ M xs ∧ Holds qs N :=
    (holds_congr qs (fun _ _ => and_comm)).trans ((holds_and_right qs N (M xs)).trans and_comm)
  rw [holds_append_split]
  exact (holds_and_right ps M (Holds qs N)).symm.trans
    (holds_congr ps (fun xs _ => (hl xs).symm))

/-- Export the binders of two independent prenex subformulas across disjunction. -/
theorem or_holds_iff (ps qs : List Quantifier) (M N : List Nat → Prop) :
    (Holds ps M ∨ Holds qs N) ↔
      Holds (ps ++ qs) (fun zs => M (zs.take ps.length) ∨ N (zs.drop ps.length)) := by
  have hl (xs : List Nat) :
      Holds qs (fun ys => M xs ∨ N ys) ↔ M xs ∨ Holds qs N :=
    (holds_congr qs (fun _ _ => or_comm)).trans ((holds_or_right qs N (M xs)).trans or_comm)
  rw [holds_append_split]
  exact (holds_or_right ps M (Holds qs N)).symm.trans
    (holds_congr ps (fun xs _ => (hl xs).symm))

def universalCount : List Quantifier → Nat
  | [] => 0
  | .all :: qs => (universalCount qs).succ
  | .ex :: qs => universalCount qs

/-- Prefix position and previously encountered universal numbers index a witness. -/
abbrev Strategy := Nat → List Nat → Nat

private def shiftAll (w : Strategy) (n : Nat) : Strategy :=
  fun i xs => w i.succ (n :: xs)

private def shiftEx (w : Strategy) : Strategy :=
  fun i xs => w i.succ xs

private def consAll (w : Nat → Strategy) : Strategy
  | 0, _ => 0
  | _ + 1, [] => 0
  | i + 1, n :: xs => w n i xs

private def consEx (n : Nat) (w : Strategy) : Strategy
  | 0, _ => n
  | i + 1, xs => w i xs

/-- Restore the full assignment from the universally chosen values and a strategy. -/
def realize : List Quantifier → Strategy → List Nat → List Nat
  | [], _, _ => []
  | .all :: qs, w, us =>
      let n := us.headD 0
      n :: realize qs (shiftAll w n) us.tail
  | .ex :: qs, w, us => w 0 [] :: realize qs (shiftEx w) us

/-- Only earlier universal choices are available to an existential number witness. -/
theorem holds_iff_strategy (qs : List Quantifier) (M : List Nat → Prop) :
    Holds qs M ↔
      ∃ w : Strategy, ∀ us : List Nat, us.length = universalCount qs → M (realize qs w us) := by
  induction qs generalizing M with
  | nil =>
    constructor
    · intro h
      exact ⟨fun _ _ => 0, fun _ _ => h⟩
    · rintro ⟨w, hw⟩
      exact hw [] rfl
  | cons q qs ih =>
    cases q with
    | all =>
      constructor
      · intro h
        have hEach (n : Nat) :=
          (ih (fun xs => M (n :: xs))).1 (h n)
        let w (n : Nat) : Strategy := Classical.choose (hEach n)
        refine ⟨consAll w, ?_⟩
        intro us hus
        cases us with
        | nil => exact (Nat.noConfusion hus)
        | cons n us => exact Classical.choose_spec (hEach n) us (Nat.succ.inj hus)
      · rintro ⟨w, hw⟩ n
        apply (ih (fun xs => M (n :: xs))).2
        refine ⟨shiftAll w n, fun us hus => ?_⟩
        exact hw (n :: us) (congrArg Nat.succ hus)
    | ex =>
      constructor
      · rintro ⟨n, hn⟩
        obtain ⟨w, hw⟩ := (ih (fun xs => M (n :: xs))).1 hn
        exact ⟨consEx n w, fun us hus => hw us hus⟩
      · rintro ⟨w, hw⟩
        refine ⟨w 0 [], (ih (fun xs => M (w 0 [] :: xs))).2 ?_⟩
        exact ⟨shiftEx w, fun us hus => hw us hus⟩

/-- This is the same tuple-packing convention as the oracle arithmetic circuit. -/
def pack : List Nat → Nat
  | [] => 0
  | n :: ns => Nat.pair n (pack ns)

/-- Read exactly the prescribed number of coordinates, ignoring any extra tail. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, c => c.unpair.1 :: unpack n c.unpair.2

@[simp] theorem length_unpack (n c : Nat) : (unpack n c).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [unpack, List.length_cons, ih]

@[simp] theorem unpack_pack (us : List Nat) : unpack us.length (pack us) = us := by
  induction us with
  | nil => rfl
  | cons n us ih => simp only [List.length_cons, unpack, pack, Nat.unpair_pair, ih]

/-- Retain the history length, since it is not determined by a tuple code alone. -/
def witnessIndex (d : Nat) (xs : List Nat) : Nat :=
  Nat.pair d (Nat.pair xs.length (pack xs))

def strategyOf (w : Nat → Nat) : Strategy := fun d xs => w (witnessIndex d xs)

def oracleOf (s : Strategy) : Nat → Nat :=
  fun k => s k.unpair.1 (unpack k.unpair.2.unpair.1 k.unpair.2.unpair.2)

@[simp] theorem strategyOf_oracleOf (s : Strategy) : strategyOf (oracleOf s) = s := by
  funext d xs
  simp only [strategyOf, oracleOf, witnessIndex, Nat.unpair_pair, unpack_pack]

/-- A prenex arithmetic predicate is an existential oracle followed by numeric tests. -/
theorem holds_iff_number_tests (qs : List Quantifier) (M : List Nat → Prop) :
    Holds qs M ↔
      ∃ w : Nat → Nat, ∀ q : Nat,
        M (realize qs (strategyOf w) (unpack (universalCount qs) q)) := by
  rw [holds_iff_strategy]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨oracleOf s, fun q => ?_⟩
    simpa only [strategyOf_oracleOf] using
      hs (unpack (universalCount qs) q) (length_unpack _ _)
  · rintro ⟨w, hw⟩
    refine ⟨strategyOf w, fun us hus => ?_⟩
    simpa only [← hus, unpack_pack] using hw (pack us)

theorem not_holds_iff_number_tests (qs : List Quantifier) (M : List Nat → Prop) :
    ¬ Holds qs M ↔
      ∃ w : Nat → Nat, ∀ q : Nat,
        ¬ M (realize (dual qs) (strategyOf w) (unpack (universalCount (dual qs)) q)) :=
  (not_holds_iff qs M).trans (holds_iff_number_tests (dual qs) (fun xs => ¬ M xs))

/-- An oracle supplies two distinct tracks, one for a fixed input and one for witnesses. -/
def track (z : Nat → Nat) (which : Nat) : Nat → Nat :=
  fun n => z (Nat.pair which n)

def join (f w : Nat → Nat) : Nat → Nat :=
  fun i => if i.unpair.1 = 0 then f i.unpair.2 else w i.unpair.2

@[simp] theorem track_join_zero (f w : Nat → Nat) : track (join f w) 0 = f := by
  funext n
  simp only [track, join, Nat.unpair_pair, ite_true]

@[simp] theorem track_join_one (f w : Nat → Nat) : track (join f w) 1 = w := by
  funext n
  simp only [track, join, Nat.unpair_pair, Nat.one_ne_zero, ite_false]

/-- The fixed oracle is preserved on track zero; only track one is chosen as a witness. -/
theorem holds_iff_joined_tests (qs : List Quantifier)
    (M : (Nat → Nat) → List Nat → Prop) (f : Nat → Nat) :
    Holds qs (M f) ↔
      ∃ z : Nat → Nat, track z 0 = f ∧ ∀ q : Nat,
        M (track z 0) (realize qs (strategyOf (track z 1)) (unpack (universalCount qs) q)) := by
  rw [holds_iff_number_tests]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨join f w, track_join_zero _ _, fun q => ?_⟩
    simpa only [track_join_zero, track_join_one] using hw q
  · rintro ⟨z, hz, h⟩
    exact ⟨track z 1, fun q => hz ▸ h q⟩

/-- Genuine existential functions can be bundled countably, not replaced by numbers. -/
theorem forall_exists_oracle_iff (P : Nat → (Nat → Nat) → Prop) :
    (∀ k : Nat, ∃ f : Nat → Nat, P k f) ↔
      ∃ z : Nat → Nat, ∀ k : Nat, P k (track z k) := by
  constructor
  · intro h
    let z : Nat → Nat := fun i => (Classical.choose (h i.unpair.1)) i.unpair.2
    refine ⟨z, fun k => ?_⟩
    have hz : track z k = Classical.choose (h k) := by
      funext n
      exact congrArg (fun p : Nat × Nat => (Classical.choose (h p.1)) p.2)
        (Nat.unpair_pair k n)
    rw [hz]
    exact Classical.choose_spec (h k)
  · rintro ⟨z, hz⟩ k
    exact ⟨track z k, hz k⟩

/-- Uniform finite first-order formulas. Atoms may read the fixed oracle and the
numeric environment; quantifier constructors have one syntax tree, not a family
of syntax trees selected by bound values. -/
inductive NumberFormula where
  | atom : ((Nat → Nat) → List Nat → Prop) → NumberFormula
  | not : NumberFormula → NumberFormula
  | and : NumberFormula → NumberFormula → NumberFormula
  | or : NumberFormula → NumberFormula → NumberFormula
  | all : NumberFormula → NumberFormula
  | ex : NumberFormula → NumberFormula

namespace NumberFormula

def eval (f : Nat → Nat) (env : List Nat) : NumberFormula → Prop
  | .atom A => A f env
  | .not p => ¬ eval f env p
  | .and p q => eval f env p ∧ eval f env q
  | .or p q => eval f env p ∨ eval f env q
  | .all p => ∀ n, eval f (n :: env) p
  | .ex p => ∃ n, eval f (n :: env) p

/-- The matrix takes the fixed oracle, the free environment, then the new binders' values. -/
structure Prenex where
  quantifiers : List Quantifier
  matrix : (Nat → Nat) → List Nat → List Nat → Prop

def prenex : NumberFormula → Prenex
  | .atom A => ⟨[], fun f env _ => A f env⟩
  | .not p =>
      let a := prenex p
      ⟨dual a.quantifiers, fun f env xs => ¬ a.matrix f env xs⟩
  | .and p q =>
      let a := prenex p
      let b := prenex q
      ⟨a.quantifiers ++ b.quantifiers, fun f env xs =>
        a.matrix f env (xs.take a.quantifiers.length) ∧ b.matrix f env (xs.drop a.quantifiers.length)⟩
  | .or p q =>
      let a := prenex p
      let b := prenex q
      ⟨a.quantifiers ++ b.quantifiers, fun f env xs =>
        a.matrix f env (xs.take a.quantifiers.length) ∨ b.matrix f env (xs.drop a.quantifiers.length)⟩
  | .all p =>
      let a := prenex p
      ⟨.all :: a.quantifiers, fun f env xs => a.matrix f (xs.headD 0 :: env) xs.tail⟩
  | .ex p =>
      let a := prenex p
      ⟨.ex :: a.quantifiers, fun f env xs => a.matrix f (xs.headD 0 :: env) xs.tail⟩

/-- Normalization preserves truth with an arbitrary fixed oracle and free environment. -/
theorem eval_prenex (p : NumberFormula) (f : Nat → Nat) (env : List Nat) :
    p.eval f env ↔ Holds p.prenex.quantifiers (p.prenex.matrix f env) := by
  induction p generalizing env with
  | atom A => rfl
  | not p ih => exact (not_congr (ih env)).trans (not_holds_iff _ _)
  | and p q ihp ihq => exact (and_congr (ihp env) (ihq env)).trans (and_holds_iff _ _ _ _)
  | or p q ihp ihq => exact (or_congr (ihp env) (ihq env)).trans (or_holds_iff _ _ _ _)
  | all p ih => exact forall_congr' (fun n => ih (n :: env))
  | ex p ih => exact exists_congr (fun n => ih (n :: env))

/-- The fully normalized matrix test reads the indicated independent tracks of one oracle. -/
def test (p : NumberFormula) (env : List Nat) (z : Nat → Nat) (q : Nat) : Prop :=
  p.prenex.matrix (track z 0) env
    (realize p.prenex.quantifiers (strategyOf (track z 1)) (unpack (universalCount p.prenex.quantifiers) q))

theorem eval_iff_joined_tests (p : NumberFormula) (f : Nat → Nat) (env : List Nat) :
    p.eval f env ↔ ∃ z : Nat → Nat, track z 0 = f ∧ ∀ q : Nat, p.test env z q :=
  (eval_prenex p f env).trans
    (holds_iff_joined_tests p.prenex.quantifiers (fun g xs => p.prenex.matrix g env xs) f)

end NumberFormula

end AFNumericSkolem
