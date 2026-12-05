import AFReserveDescriptionFormula
import AFOracleTracePacketAccess

/-!
# Concrete arithmetic formula sites for relative traces

The supplied trace answer list is a natural witness. Every requested
answer is checked at a separate numeric position, with just the relevant
one-row read (or ordinary program output certificates for masking).
-/

namespace AFReserveTraceFormula

open AFNumericSkolem AFReserveJumpHierarchy AFReservedHierarchyIndexed AFReserveDescriptionFormula
open AFOracleTracePacketAccess AFOracleTraceAggregate

inductive Site where
  | predecessor | selected

noncomputable def siteTape (s : Site) (w : Tape) (i a : Nat) : Tape :=
  match s with
  | .predecessor => priorJoin (orderOf (reserveIndex i)) (rowsOf (track w 1)) a
  | .selected => rowsOf (track w 1) (reserveIndex i).selected

def lift (n : Nat) (a : Arg) : Arg := fun xs => a (xs.drop n)

theorem lift_prim (n : Nat) {a : Arg} (ha : Primrec a) : Primrec (lift n a) :=
  ha.comp (Primrec.list_drop.comp (Primrec.const n) Primrec.id)

def liftO (n : Nat) (a : OArg) : OArg := fun f => lift n (a f)

def sourceArg (a : Arg) : OArg := fun f xs => track f 0 (a xs)

def tapeEq (s : Site) (i a address value : Arg) : NumberFormula :=
  match s with
  | .predecessor =>
      let row : Arg := fun xs => (address xs).unpair.1
      let gate : NumberFormula := .and (dom i row) (before i row a)
      .or (.and gate (.atom fun f xs => hierarchyTape f (address xs) = value xs))
        (.and (.not gate) (eq (fun _ => 0) value))
  | .selected =>
      .atom fun f xs => rowsOf (hierarchyTape f) (reserveIndex (i xs)).selected (address xs) = value xs

private theorem eval_tapeEq (s : Site) (f w : Tape) (xs : List Nat) (i a address value : Arg) :
    (tapeEq s i a address value).eval (join f w) xs ↔
      siteTape s w (i xs) (a xs) (address xs) = value xs := by
  cases s with
  | selected => simp only [tapeEq, NumberFormula.eval, hierarchyTape, track_join_one, siteTape]
  | predecessor =>
    simp only [tapeEq, NumberFormula.eval, eval_dom, eval_before, hierarchyTape, track_join_one,
      eq, siteTape, priorJoin, rowsOf, Nat.pair_unpair]
    by_cases h : (orderOf (reserveIndex (i xs))).accepts (address xs).unpair.1 = true ∧
        (orderOf (reserveIndex (i xs))).before (address xs).unpair.1 (a xs) = true <;>
      simp [h]

def answerLength (p n : Arg) : NumberFormula :=
  .atom fun _ xs => answerLengthEq (p xs, n xs) = true

def answerAt (p pos value : Arg) : NumberFormula :=
  .atom fun _ xs => answerAtEq (p xs, pos xs, value xs) = true

def requestNo (n z pos : Arg) : NumberFormula :=
  .atom fun _ xs => requestNone (n xs, z xs, pos xs) = true

def requestAt (n z pos address : Arg) : NumberFormula :=
  .atom fun _ xs => requestSome (n xs, z xs, pos xs, address xs) = true

def below (pos n : Arg) : NumberFormula := .atom fun _ xs => pos xs < n xs

/-- Argument `p` is the code of the proposed finite answer list. The
address and value are each a numerical witness, not an oracle quantifier. -/
def answersFormula (s : Site) (i a n z p : Arg) : NumberFormula :=
  let noRequest : NumberFormula := .and (requestNo (lift 1 n) (lift 1 z) (var 0))
    (answerAt (lift 1 p) (var 0) (fun _ => 0))
  let hasRequest : NumberFormula := .ex (.ex
    (.and (requestAt (lift 3 n) (lift 3 z) (var 2) (var 1))
      (.and (answerAt (lift 3 p) (var 2) (var 0))
        (tapeEq s (lift 3 i) (lift 3 a) (var 1) (var 0)))))
  .and (answerLength p n) (.all (implies (below (var 0) (lift 1 n)) (.or noRequest hasRequest)))

theorem eval_answersFormula (s : Site) (f w : Tape) (xs : List Nat) (i a n z p : Arg) :
    (answersFormula s i a n z p).eval (join f w) xs ↔
      AnswersMatch (siteTape s w (i xs) (a xs)) (n xs) (z xs) (p xs) := by
  simp only [answersFormula, NumberFormula.eval, eval_implies, eval_tapeEq, answerLength,
    answerAt, requestNo, requestAt, below, lift, var, List.getD_cons_zero, List.getD_cons_succ,
    List.drop_succ_cons, List.drop_zero, AnswersMatch]

def aggregateAtom (q : OArg) (n : Arg) (v : OArg) (z p : Arg) : NumberFormula :=
  .atom fun f xs => encodedCheck (q f xs, n xs, v f xs, z xs, p xs) = true

/-- An existentially supplied finite list authenticates every transition input
before the ordinary primitive-recursive aggregate checker uses it. -/
def traceFormula (s : Site) (i a : Arg) (q : OArg) (n : Arg) (v : OArg) (z : Arg) :
    NumberFormula :=
  .ex (.and (answersFormula s (lift 1 i) (lift 1 a) (lift 1 n) (lift 1 z) (var 0))
    (aggregateAtom (liftO 1 q) (lift 1 n) (liftO 1 v) (lift 1 z) (var 0)))

theorem eval_traceFormula (s : Site) (f w : Tape) (xs : List Nat)
    (i a : Arg) (q : OArg) (n : Arg) (v : OArg) (z : Arg) :
    (traceFormula s i a q n v z).eval (join f w) xs ↔
      AFOracleTraceMachine.numericQueryCheck (siteTape s w (i xs) (a xs))
        (q (join f w) xs) (n xs) (v (join f w) xs) (z xs) = true := by
  simp only [traceFormula, NumberFormula.eval, eval_answersFormula, aggregateAtom, lift, liftO, var,
    List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
  exact (numericQueryCheck_iff_authenticated _ _ _ _ _).symm

/-- At this site the outer formula passes `[code, value, steps, q, row, index]`. -/
def predecessorFormula : NumberFormula :=
  traceFormula .predecessor (var 5) (var 4) (fun _ => var 3) (var 2) (fun _ => var 1) (var 0)

/-- At this site the outer formula passes `[code, steps, input, index]`. -/
def selectedFormula : NumberFormula :=
  traceFormula .selected (var 3) (fun _ => 0)
    (fun _ => pairArg (field Index.reader (var 3)) (var 2))
    (var 1) (sourceArg (var 2)) (var 0)

theorem eval_predecessorFormula (f w : Tape) (i a q steps value code : Nat) :
    predecessorFormula.eval (join f w) [code, value, steps, q, a, i] ↔
      AFOracleTraceMachine.numericQueryCheck
        (priorJoin (orderOf (reserveIndex i)) (rowsOf (track w 1)) a) q steps value code = true := by
  simp only [predecessorFormula, eval_traceFormula, siteTape, var,
    List.getD_cons_succ, List.getD_cons_zero]

theorem eval_selectedFormula (f w : Tape) (i k steps code : Nat) :
    selectedFormula.eval (join f w) [code, steps, k, i] ↔
      AFOracleTraceMachine.numericQueryCheck
        (rowsOf (track w 1) (reserveIndex i).selected) (Nat.pair (reserveIndex i).reader k)
          steps (f k) code = true := by
  simp only [selectedFormula, eval_traceFormula, siteTape, sourceArg, track_join_zero,
    pairArg, field, var, List.getD_cons_succ, List.getD_cons_zero]

def realization : TraceRealization where
  predecessor := predecessorFormula
  reader := selectedFormula
  predecessor_eval f w i a q steps value code _ := eval_predecessorFormula f w i a q steps value code
  reader_eval f w i k steps code _ := eval_selectedFormula f w i k steps code

def concreteDescription : NumberFormula := reserveDescription realization

/-- No trace-realization premise remains at the first-order formula layer. -/
theorem inClass_iff_concrete (f : Tape) :
    AFReservedHierarchyClosure.InClass f ↔
      ∃ i : Nat, ∀ w : Tape, concreteDescription.eval (join f w) [i] :=
  inClass_iff_description realization f

end AFReserveTraceFormula
