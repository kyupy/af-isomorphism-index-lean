import AFReservedHierarchyIndexed
import AFNumericSkolem
import AFOracleTraceCompleteness

/-!
# Arithmetic reserve-code descriptions

The ordinary pieces use the actual pinned bounded evaluator, not an
external decision-table oracle. The two relative trace sites are separate
realization holes. All introduced quantifiers are over natural numbers.
-/

namespace AFReserveDescriptionFormula

open AFNumericSkolem AFReservedHierarchyIndexed AFReserveJumpHierarchy

abbrev reserveIndex := AFReservedHierarchyIndexed.unpack

abbrev Arg := List Nat → Nat

def var (n : Nat) : Arg := fun xs => xs.getD n 0
def pairArg (a b : Arg) : Arg := fun xs => Nat.pair (a xs) (b xs)
def field (p : Index → Nat) (a : Arg) : Arg := fun xs => p (reserveIndex (a xs))

def eq (a b : Arg) : NumberFormula :=
  .atom fun _ xs => a xs = b xs

def implies (p q : NumberFormula) : NumberFormula := .or (.not p) q

@[simp] theorem eval_implies (f : Tape) (xs : List Nat) (p q : NumberFormula) :
    (implies p q).eval f xs ↔ (p.eval f xs → q.eval f xs) := by
  classical
  change (¬ p.eval f xs ∨ q.eval f xs) ↔ _
  by_cases h : p.eval f xs <;> simp [h]

def bounded (p input value fuel : Nat) : Bool :=
  decide (AFDecisionTableAuth.run p input fuel = some value)

theorem bounded_prim :
    Primrec (fun x : Nat × Nat × Nat × Nat => bounded x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let Arg := Nat × Nat × Nat × Nat
  have hp : Primrec (fun x : Arg => AFDecisionTableAuth.decode x.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst
  have hi : Primrec (fun x : Arg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun x : Arg => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec (fun x : Arg => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.eq.comp (Nat.Partrec.Code.primrec_evaln.comp ((hf.pair hp).pair hi))
    (Primrec.option_some.comp hv)).decide

theorem var_prim (n : Nat) : Primrec (var n) :=
  (Primrec.list_getD 0).comp Primrec.id (Primrec.const n)

theorem pairArg_prim {a b : Arg} (ha : Primrec a) (hb : Primrec b) :
    Primrec (pairArg a b) := Primrec₂.natPair.comp ha hb

private theorem nextField_prim : Primrec (fun n : Nat => n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

private theorem firstField_prim : Primrec (fun n : Nat => n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

set_option maxHeartbeats 900000 in
theorem unpackFields_prim :
    Primrec (fun n => (reserveIndex n).domain) ∧ Primrec (fun n => (reserveIndex n).before) ∧
    Primrec (fun n => (reserveIndex n).reserve) ∧ Primrec (fun n => (reserveIndex n).base) ∧
    Primrec (fun n => (reserveIndex n).selected) ∧ Primrec (fun n => (reserveIndex n).reader) := by
  let h := firstField_prim
  let t := nextField_prim
  exact ⟨h, h.comp t, h.comp (t.comp t), h.comp (t.comp (t.comp t)),
    h.comp (t.comp (t.comp (t.comp t))), t.comp (t.comp (t.comp (t.comp t)))⟩

set_option maxHeartbeats 500000 in
theorem bounded_comp_prim {α : Type*} [Primcodable α]
    {p a v k : α → Nat} (hp : Primrec p) (ha : Primrec a) (hv : Primrec v) (hk : Primrec k) :
    Primrec (fun x => bounded (p x) (a x) (v x) (k x)) := by
  have h : Primrec (fun x => (p x, a x, v x, k x)) :=
    hp.pair (ha.pair (hv.pair hk))
  exact bounded_prim.comp h

def runs (p a v : Arg) : NumberFormula :=
  .ex (.atom fun _ xs => bounded (p xs.tail) (a xs.tail) (v xs.tail) (xs.getD 0 0) = true)

@[simp] theorem eval_runs (f : Tape) (xs : List Nat) (p a v : Arg) :
    (runs p a v).eval f xs ↔ v xs ∈ AFDecisionTableAuth.semantics (p xs) (a xs) := by
  change (∃ fuel, bounded (p xs) (a xs) (v xs) fuel = true) ↔ _
  exact (exists_congr fun _ => decide_eq_true_iff).trans
    (AFDecisionTableAuth.bounded_iff_semantics _ _ _)

private theorem output_one_iff (p a : Nat) :
    (AFReservedHierarchyIndexed.output p a == 1) = true ↔
      1 ∈ AFDecisionTableAuth.semantics p a := by
  rw [beq_iff_eq]
  constructor
  · intro h
    classical
    by_cases hd : (AFDecisionTableAuth.semantics p a).Dom
    · have hm : output p a ∈ AFDecisionTableAuth.semantics p a := by
        unfold AFReservedHierarchyIndexed.output
        rw [dite_eq_left hd]
        exact Part.get_mem hd
      rwa [h] at hm
    · simp [AFReservedHierarchyIndexed.output, hd] at h
  · exact output_eq_of_mem

def dom (i a : Arg) : NumberFormula :=
  runs (field Index.domain i) a (fun _ => 1)

def before (i a b : Arg) : NumberFormula :=
  runs (field Index.before i) (pairArg a b) (fun _ => 1)

def rel (i a b : Arg) : NumberFormula :=
  .and (dom i a) (.and (dom i b) (before i a b))

@[simp] theorem eval_dom (f : Tape) (xs : List Nat) (i a : Arg) :
    (dom i a).eval f xs ↔ (orderOf (reserveIndex (i xs))).accepts (a xs) = true :=
  (eval_runs f xs _ _ _).trans (output_one_iff _ _).symm

@[simp] theorem eval_before (f : Tape) (xs : List Nat) (i a b : Arg) :
    (before i a b).eval f xs ↔ (orderOf (reserveIndex (i xs))).before (a xs) (b xs) = true :=
  (eval_runs f xs _ _ _).trans (output_one_iff _ _).symm

@[simp] theorem eval_rel (f : Tape) (xs : List Nat) (i a b : Arg) :
    (rel i a b).eval f xs ↔ (orderOf (reserveIndex (i xs))).Rel (a xs) (b xs) := by
  change ((dom i a).eval f xs ∧ (dom i b).eval f xs ∧ (before i a b).eval f xs) ↔ _
  simp only [eval_dom, eval_before, OrderCode.Rel]

def bitArg (v : Arg) : NumberFormula :=
  .or (eq v (fun _ => 0)) (eq v (fun _ => 1))

def domainTotal : NumberFormula :=
  .all (.ex (.and (bitArg (var 0)) (runs (field Index.domain (var 2)) (var 1) (var 0))))

def beforeTotal : NumberFormula :=
  .all (.all (.ex (.and (bitArg (var 0))
    (runs (field Index.before (var 3)) (pairArg (var 2) (var 1)) (var 0)))))

def reserveTotal : NumberFormula :=
  .all (.ex (runs (field Index.reserve (var 2)) (var 1) (var 0)))

def reserveInjective : NumberFormula :=
  .all (.all (.all (implies
    (.and (runs (field Index.reserve (var 3)) (var 2) (var 0))
      (runs (field Index.reserve (var 3)) (var 1) (var 0)))
    (eq (var 2) (var 1)))))

def reserveFresh : NumberFormula :=
  .all (.all (implies (runs (field Index.reserve (var 2)) (var 1) (var 0))
    (.not (dom (var 2) (var 0)))))

def irrefl : NumberFormula := .all (.not (rel (var 1) (var 0) (var 0)))

def transitive : NumberFormula :=
  .all (.all (.all (implies
    (.and (rel (var 3) (var 2) (var 1)) (rel (var 3) (var 1) (var 0)))
    (rel (var 3) (var 2) (var 0)))))

def linearTotal : NumberFormula :=
  .all (.all (implies (.and (dom (var 2) (var 1)) (.and (dom (var 2) (var 0))
    (.not (eq (var 1) (var 0)))))
    (.or (rel (var 2) (var 1) (var 0)) (rel (var 2) (var 0) (var 1)))))

def least : NumberFormula :=
  .and (dom (var 0) (field Index.base (var 0)))
    (.all (implies (.and (dom (var 1) (var 0)) (.not (eq (var 0) (field Index.base (var 1)))))
      (rel (var 1) (field Index.base (var 1)) (var 0))))

private def conjoin : List NumberFormula → NumberFormula
  | [] => .atom fun _ _ => True
  | p :: ps => .and p (conjoin ps)

def goodFormula : NumberFormula :=
  conjoin [domainTotal, beforeTotal, reserveTotal, reserveInjective, reserveFresh,
    irrefl, transitive, linearTotal, least, dom (var 0) (field Index.selected (var 0))]

private theorem bit_exists_iff (p a : Nat) :
    (∃ v : Nat, (v = 0 ∨ v = 1) ∧ v ∈ AFDecisionTableAuth.semantics p a) ↔
    ∃ b : Bool, bit b ∈ AFDecisionTableAuth.semantics p a := by
  constructor
  · rintro ⟨v, hv, hm⟩
    rcases hv with rfl | rfl
    · exact ⟨false, hm⟩
    · exact ⟨true, hm⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact ⟨0, Or.inl rfl, hb⟩
    · exact ⟨1, Or.inr rfl, hb⟩

theorem eval_domainTotal (f : Tape) (n : Nat) :
    domainTotal.eval f [n] ↔ ∀ a, ∃ b : Bool, bit b ∈
      AFDecisionTableAuth.semantics (reserveIndex n).domain a := by
  unfold domainTotal
  simp only [NumberFormula.eval, eval_runs, bitArg, eq, var, field, List.getD_cons_zero,
    List.getD_cons_succ]
  exact forall_congr' (fun a => bit_exists_iff _ a)

theorem eval_beforeTotal (f : Tape) (n : Nat) :
    beforeTotal.eval f [n] ↔ ∀ a b, ∃ t : Bool, bit t ∈
      AFDecisionTableAuth.semantics (reserveIndex n).before (Nat.pair a b) := by
  unfold beforeTotal
  simp only [NumberFormula.eval, eval_runs, bitArg, eq, var, field, pairArg,
    List.getD_cons_zero, List.getD_cons_succ]
  exact forall_congr' (fun a => forall_congr' (fun b => bit_exists_iff _ (Nat.pair a b)))

theorem eval_reserveTotal (f : Tape) (n : Nat) :
    reserveTotal.eval f [n] ↔ ∀ a, ∃ v, v ∈ AFDecisionTableAuth.semantics (reserveIndex n).reserve a := by
  simp only [reserveTotal, NumberFormula.eval, eval_runs, var, field,
    List.getD_cons_zero, List.getD_cons_succ]

private theorem eval_reserveInjective (f : Tape) (n : Nat) :
    reserveInjective.eval f [n] ↔ ∀ a b v,
      (v ∈ AFDecisionTableAuth.semantics (reserveIndex n).reserve a ∧
        v ∈ AFDecisionTableAuth.semantics (reserveIndex n).reserve b) → a = b := by
  simp only [reserveInjective, NumberFormula.eval, eval_implies, eval_runs, eq, var, field,
    List.getD_cons_zero, List.getD_cons_succ]

private theorem eval_reserveFresh (f : Tape) (n : Nat) :
    reserveFresh.eval f [n] ↔ ∀ a v,
      v ∈ AFDecisionTableAuth.semantics (reserveIndex n).reserve a →
        ¬ (orderOf (reserveIndex n)).accepts v = true := by
  simp only [reserveFresh, NumberFormula.eval, eval_implies, eval_runs, eval_dom, var, field,
    List.getD_cons_zero, List.getD_cons_succ]

private theorem eval_irrefl (f : Tape) (n : Nat) :
    irrefl.eval f [n] ↔ ∀ a, ¬ (orderOf (reserveIndex n)).Rel a a := by
  simp only [irrefl, NumberFormula.eval, eval_rel, var, List.getD_cons_zero, List.getD_cons_succ]

private theorem eval_transitive (f : Tape) (n : Nat) :
    transitive.eval f [n] ↔ ∀ a b c,
      ((orderOf (reserveIndex n)).Rel a b ∧ (orderOf (reserveIndex n)).Rel b c) →
        (orderOf (reserveIndex n)).Rel a c := by
  simp only [transitive, NumberFormula.eval, eval_implies, eval_rel, var,
    List.getD_cons_zero, List.getD_cons_succ]

private theorem eval_linearTotal (f : Tape) (n : Nat) :
    linearTotal.eval f [n] ↔ ∀ a b,
      ((orderOf (reserveIndex n)).accepts a = true ∧ (orderOf (reserveIndex n)).accepts b = true ∧ a ≠ b) →
        (orderOf (reserveIndex n)).Rel a b ∨ (orderOf (reserveIndex n)).Rel b a := by
  simp only [linearTotal, NumberFormula.eval, eval_implies, eval_rel, eval_dom, eq, var,
    List.getD_cons_zero, List.getD_cons_succ, ne_eq]

private theorem eval_least (f : Tape) (n : Nat) :
    least.eval f [n] ↔ (orderOf (reserveIndex n)).IsLeast (reserveIndex n).base := by
  simp only [least, NumberFormula.eval, eval_implies, eval_rel, eval_dom, eq, var, field,
    List.getD_cons_zero, List.getD_cons_succ, OrderCode.IsLeast, and_imp, ne_eq]

private theorem certified_output {p a : Nat}
    (h : ∃ v, v ∈ AFDecisionTableAuth.semantics p a) :
    output p a ∈ AFDecisionTableAuth.semantics p a := by
  obtain ⟨v, hv⟩ := h
  rwa [output_eq_of_mem hv]

/-- An explicit first-order formula implements the concrete ordinary part of the reserve code. -/
theorem eval_goodFormula (f : Tape) (n : Nat) :
    goodFormula.eval f [n] ↔ Good (reserveIndex n) := by
  simp only [goodFormula, conjoin, NumberFormula.eval, eval_domainTotal, eval_beforeTotal, eval_reserveTotal,
    eval_reserveInjective, eval_reserveFresh, eval_irrefl, eval_transitive, eval_linearTotal,
    eval_least, eval_dom, var, field, List.getD_cons_zero, and_true]
  constructor
  · rintro ⟨hd, hb, hr, hi, hf, hir, ht, htot, hl, hs⟩
    refine ⟨hd, hb, hr, ?_, ?_, ⟨hir, fun hab hbc => ht _ _ _ ⟨hab, hbc⟩,
      fun ha hb' hne => htot _ _ ⟨ha, hb', hne⟩⟩, hl, hs⟩
    · intro a b h
      refine hi a b _ ⟨certified_output (hr a), ?_⟩
      rw [h]
      exact certified_output (hr b)
    · intro a
      exact Bool.eq_false_iff.2 (hf a _ (certified_output (hr a)))
  · intro h
    refine ⟨h.domain_total, h.before_total, h.reserve_total, ?_, ?_, h.linear.irrefl,
      fun _ _ _ hp => h.linear.trans hp.1 hp.2, fun _ _ hp => h.linear.total hp.1 hp.2.1 hp.2.2,
      h.least, h.selected⟩
    · intro a b v hp
      exact h.reserve_injective ((output_eq_of_mem hp.1).trans (output_eq_of_mem hp.2).symm)
    · intro a v hv
      rw [← output_eq_of_mem hv, h.reserve_fresh a]
      decide

abbrev OArg := Tape → Arg

def oracleRuns (p : Arg) (a v : OArg) : NumberFormula :=
  .ex (.atom fun f xs => bounded (p xs.tail) (a f xs.tail) (v f xs.tail) (xs.getD 0 0) = true)

@[simp] theorem eval_oracleRuns (f : Tape) (xs : List Nat) (p : Arg) (a v : OArg) :
    (oracleRuns p a v).eval f xs ↔ v f xs ∈ AFDecisionTableAuth.semantics (p xs) (a f xs) := by
  exact eval_runs f xs p (a f) (v f)

def descendingTape (f : Tape) : Tape := track (track f 1) 0

def hierarchyTape (f : Tape) : Tape := track (track f 1) 1

def descFormula : NumberFormula :=
  let a : OArg := fun f xs => descendingTape f (var 0 xs).succ
  let b : OArg := fun f xs => descendingTape f (var 0 xs)
  let one : OArg := fun _ _ => 1
  .all (.and (oracleRuns (field Index.domain (var 1)) a one)
    (.and (oracleRuns (field Index.domain (var 1)) b one)
      (oracleRuns (field Index.before (var 1)) (fun f xs => Nat.pair (a f xs) (b f xs)) one)))

theorem eval_descFormula (f w : Tape) (i : Nat) :
    descFormula.eval (join f w) [i] ↔ Descends (reserveIndex i) (track w 0) := by
  unfold descFormula Descends descendingTape
  simp only [NumberFormula.eval, eval_oracleRuns, var, field, List.getD_cons_zero,
    List.getD_cons_succ, track_join_one]
  exact forall_congr' fun k =>
    (and_congr (output_one_iff _ _).symm
      (and_congr (output_one_iff _ _).symm (output_one_iff _ _).symm))

/-- The trace must return the specified value, not merely halt. -/
theorem output_iff_numericQuery (D : Tape) (q v : Nat) :
    v ∈ AFRelativeJump.interpret (AFKBQueryComputability.asOracle D) q ↔
      ∃ n z, AFOracleTraceMachine.numericQueryCheck D q n v z = true := by
  unfold AFRelativeJump.interpret AFOracleTraceMachine.numericQueryCheck
  cases hp : AFRelativeJump.decode q.unpair.1 with
  | none => simp
  | some p =>
    rw [AFOracleTraceMachine.eval_iff_trace]
    exact exists_congr fun n => (AFOracleTraceMachine.exists_numeric_iff D n _ _).symm

/-- Exactly two trace sites need an arithmetic realization. The
predecessor site sees the masked join below an accepted row; the reader
site sees one selected row and must output the prescribed source value.
The environment lists record the bound numerical arguments explicitly. -/
structure TraceRealization where
  predecessor : NumberFormula
  reader : NumberFormula
  predecessor_eval : ∀ (f w : Tape) (i a q steps value code : Nat), Good (reserveIndex i) →
    (predecessor.eval (join f w) [code, value, steps, q, a, i] ↔
      AFOracleTraceMachine.numericQueryCheck
        (priorJoin (orderOf (reserveIndex i)) (rowsOf (track w 1)) a) q steps value code = true)
  reader_eval : ∀ (f w : Tape) (i k steps code : Nat), Good (reserveIndex i) →
    (reader.eval (join f w) [code, steps, k, i] ↔
      AFOracleTraceMachine.numericQueryCheck
        (rowsOf (track w 1) (reserveIndex i).selected) (Nat.pair (reserveIndex i).reader k) steps (f k) code = true)

def predecessorHit (T : TraceRealization) : NumberFormula := .ex (.ex (.ex T.predecessor))

def predecessorHalts (i : Index) (H : Tape) (a q : Nat) : Prop :=
  (AFRelativeJump.interpret
    (AFKBQueryComputability.asOracle (priorJoin (orderOf i) (rowsOf H) a)) q).Dom

theorem eval_predecessorHit (T : TraceRealization) (f w : Tape) (i a q : Nat)
    (hg : Good (reserveIndex i)) :
    (predecessorHit T).eval (join f w) [q, a, i] ↔ predecessorHalts (reserveIndex i) (track w 1) a q := by
  unfold predecessorHit predecessorHalts
  exact (exists_congr fun steps => exists_congr fun value => exists_congr fun code =>
    T.predecessor_eval f w i a q steps value code hg).trans
      (AFOracleTraceMachine.interpret_dom_iff_numericQuery _ _).symm

def readerFormula (T : TraceRealization) : NumberFormula := .all (.ex (.ex T.reader))

theorem eval_readerFormula (T : TraceRealization) (f w : Tape) (i : Nat)
    (hg : Good (reserveIndex i)) :
    (readerFormula T).eval (join f w) [i] ↔ Reads (reserveIndex i) (track w 1) f := by
  unfold readerFormula Reads
  exact forall_congr' fun k => (exists_congr fun steps => exists_congr fun code =>
    T.reader_eval f w i k steps code hg).trans (output_iff_numericQuery _ _ _).symm

def rowEq (a q value : Arg) : NumberFormula :=
  .atom fun f xs => rowsOf (hierarchyTape f) (a xs) (q xs) = value xs

theorem eval_rowEq (f w : Tape) (xs : List Nat) (a q value : Arg) :
    (rowEq a q value).eval (join f w) xs ↔
      rowsOf (track w 1) (a xs) (q xs) = value xs := by
  change rowsOf (hierarchyTape (join f w)) (a xs) (q xs) = value xs ↔ _
  simp only [hierarchyTape, track_join_one]

/-- Unused rows are unconstrained here, matching exactly the reserve hierarchy.
Only the pinned base and the other accepted rows have prescribed behavior. -/
def hierarchyFormula (T : TraceRealization) : NumberFormula :=
  .and (.all (rowEq (field Index.base (var 1)) (var 0) (fun _ => 0)))
    (.all (.all (implies
      (.and (dom (var 2) (var 1)) (.not (eq (var 1) (field Index.base (var 2)))))
      (.or (.and (rowEq (var 1) (var 0) (fun _ => 0)) (.not (predecessorHit T)))
        (.and (rowEq (var 1) (var 0) (fun _ => 1)) (predecessorHit T))))))

theorem eval_hierarchyFormula (T : TraceRealization) (f w : Tape) (i : Nat)
    (hg : Good (reserveIndex i)) :
    (hierarchyFormula T).eval (join f w) [i] ↔ ValidHierarchy (reserveIndex i) (track w 1) := by
  simp only [hierarchyFormula, NumberFormula.eval, eval_rowEq, eval_implies, eval_dom, eq, field, var,
    List.getD_cons_zero, List.getD_cons_succ, eval_predecessorHit T f w i _ _ hg]
  constructor
  · rintro ⟨hb, hs⟩
    refine ⟨hg.least, funext hb, fun a ha hn => funext fun q => ?_⟩
    rcases hs a q ⟨ha, hn⟩ with ⟨h0, hnd⟩ | ⟨h1, hd⟩
    · unfold predecessorHalts at hnd
      simpa only [AFRelativeJump.jump, ite_eq_right hnd] using h0
    · unfold predecessorHalts at hd
      simpa only [AFRelativeJump.jump, ite_eq_left hd] using h1
  · intro h
    refine ⟨congrFun h.zero, ?_⟩
    intro a q ha
    have hJump := congrFun (h.step a ha.1 ha.2) q
    by_cases hh : predecessorHalts (reserveIndex i) (track w 1) a q
    · refine Or.inr ⟨?_, hh⟩
      unfold predecessorHalts at hh
      simpa only [AFRelativeJump.jump, ite_eq_left hh] using hJump
    · refine Or.inl ⟨?_, hh⟩
      unfold predecessorHalts at hh
      simpa only [AFRelativeJump.jump, ite_eq_right hh] using hJump

def reserveDescription (T : TraceRealization) : NumberFormula :=
  .and goodFormula (.and (.not descFormula) (implies (hierarchyFormula T) (readerFormula T)))

/-- Exact coanalytic-matrix implementation, conditional only on the two
explicit arithmetic relative-trace sites. -/
theorem eval_reserveDescription (T : TraceRealization) (f w : Tape) (i : Nat) :
    (reserveDescription T).eval (join f w) [i] ↔
      Good (reserveIndex i) ∧ ¬ Descends (reserveIndex i) (track w 0) ∧
        (ValidHierarchy (reserveIndex i) (track w 1) → Reads (reserveIndex i) (track w 1) f) := by
  simp only [reserveDescription, NumberFormula.eval, eval_goodFormula, eval_descFormula, eval_implies]
  constructor
  · rintro ⟨hg, hd, hr⟩
    exact ⟨hg, hd, fun h =>
      (eval_readerFormula T f w i hg).1 (hr ((eval_hierarchyFormula T f w i hg).2 h))⟩
  · rintro ⟨hg, hd, hr⟩
    exact ⟨hg, hd, fun h =>
      (eval_readerFormula T f w i hg).2 (hr ((eval_hierarchyFormula T f w i hg).1 h))⟩

/-- The first-order matrix is now placed under exactly one numeric
description index and one genuinely universal function witness. -/
theorem inClass_iff_description (T : TraceRealization) (f : Tape) :
    AFReservedHierarchyClosure.InClass f ↔
      ∃ i : Nat, ∀ w : Tape, (reserveDescription T).eval (join f w) [i] := by
  rw [inClass_iff_reserve]
  refine exists_congr fun i => ?_
  constructor
  · rintro ⟨hg, hd, hh⟩ w
    exact (eval_reserveDescription T f w i).2 ⟨hg, hd _, hh _⟩
  · intro h
    have hs (w : Tape) := (eval_reserveDescription T f w i).1 (h w)
    refine ⟨(hs (fun _ => 0)).1, ?_, ?_⟩
    · intro d
      simpa only [track_join_zero] using (hs (join d (fun _ => 0))).2.1
    · intro H
      simpa only [track_join_one] using (hs (join (fun _ => 0) H)).2.2

end AFReserveDescriptionFormula
