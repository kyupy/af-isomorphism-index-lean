import AFOracleDialogue
import Mathlib.Computability.Partrec

/-!
# First-order programs for total oracle checks

A program is a finite list of triples of natural numbers. A gate reads
earlier registers and pushes one value. Its oracle query gate may read an
index computed by earlier gates. There are no jumps or unbounded loops.
The input index starts as the only register; missing registers read as zero.
-/

namespace AFOracleCircuit

open AFOracleDialogue

abbrev Gate := Nat × Nat × Nat
abbrev Program := List Gate
abbrev State := List Nat

def read (s : State) (i : Nat) : Nat := s.getD i 0

/-- Numeric gate tags, other than oracle tag 1:
constant (0), register copy (2), addition (3), multiplication (4),
truncated subtraction (5), equality bit (6), strict-order bit (7),
pair (8), unpair left (9), unpair right (10). Unknown tags denote zero. -/
def pureValue (s : State) (g : Gate) : Nat :=
  let a := read s g.2.1
  let b := read s g.2.2
  if g.1 = 0 then g.2.1 else
  if g.1 = 2 then a else
  if g.1 = 3 then a + b else
  if g.1 = 4 then a * b else
  if g.1 = 5 then a - b else
  if g.1 = 6 then (if a = b then 1 else 0) else
  if g.1 = 7 then (if a < b then 1 else 0) else
  if g.1 = 8 then Nat.pair a b else
  if g.1 = 9 then (Nat.unpair a).1 else
  if g.1 = 10 then (Nat.unpair a).2 else 0

/-- Compile to the well-founded dialogue semantics. -/
def compile : Program → State → Dialogue Nat
  | [], s => .answer (s.headI != 0)
  | g :: p, s =>
      if g.1 = 1 then
        .query (read s g.2.1) fun x => compile p (x :: s)
      else compile p (pureValue s g :: s)

/-- One finite state step. Missing oracle entries suspend the run. -/
def step (xs : List Nat) (os : Option State) (g : Gate) : Option State :=
  os.bind fun s =>
    if g.1 = 1 then xs[read s g.2.1]?.map (· :: s)
    else some (pureValue s g :: s)

/-- A universal terminating finite-prefix interpreter. -/
def runPrefix (p : Program) (xs : List Nat) (s : State) : Option Bool :=
  (p.foldl (step xs) (some s)).map fun t => t.headI != 0

private theorem fold_none (p : Program) (xs : List Nat) :
    p.foldl (step xs) none = none := by
  induction p with
  | nil => rfl
  | cons g p ih => simpa only [List.foldl_cons, step, Option.bind] using ih

theorem runPrefix_cons (g : Gate) (p : Program) (xs : List Nat) (s : State) :
    runPrefix (g :: p) xs s =
      if g.1 = 1 then xs[read s g.2.1]?.bind (fun x => runPrefix p xs (x :: s))
      else runPrefix p xs (pureValue s g :: s) := by
  by_cases hg : g.1 = 1
  · unfold runPrefix
    simp only [List.foldl_cons, step, Option.bind, ite_eq_left hg]
    cases xs[read s g.2.1]? with
    | none => simp [fold_none]
    | some x => simp
  · simp [runPrefix, step, hg]

/-- The first-order interpreter and its compiled dialogue have identical finite results,
provided the dialogue receives at least one unit of fuel per gate and one for its answer. -/
theorem evalBounded_compile (p : Program) (xs : List Nat) (s : State) (fuel : Nat)
    (hf : p.length < fuel) :
    Dialogue.evalBounded fuel xs (compile p s) = runPrefix p xs s := by
  induction p generalizing fuel s with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel => rfl
  | cons g p ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hp : p.length < fuel := Nat.lt_of_succ_lt_succ hf
      by_cases hg : g.1 = 1
      · simp only [compile, runPrefix_cons, ite_eq_left hg, Dialogue.evalBounded]
        cases h : xs[read s g.2.1]? with
        | none => rfl
        | some x => exact ih (x :: s) fuel hp
      · simp only [compile, runPrefix_cons, ite_eq_right hg]
        exact ih (pureValue s g :: s) fuel.succ (Nat.lt_trans hp (Nat.lt_succ_self _))

/-- The total mathematical check indexed by an ordinary input numeral. -/
def check (p : Program) (f : Nat → Nat) (q : Nat) : Bool :=
  (compile p [q]).eval f

/-- Failure is positive only when the finite interpreter returns explicit false. -/
def reject (p : Program) (_fuel : Nat) (xs : List Nat) (q : Nat) : Bool :=
  decide (runPrefix p xs [q] = some false)

theorem reject_sound (p : Program) (f : Nat → Nat) (fuel q : Nat)
    (h : reject p fuel (AFAnalyticPrefix.initial f fuel) q = true) :
    check p f q = false := by
  have hr : runPrefix p (AFAnalyticPrefix.initial f fuel) [q] = some false :=
    of_decide_eq_true h
  rw [← evalBounded_compile p _ [q] p.length.succ (Nat.lt_succ_self _)] at hr
  exact Dialogue.evalBounded_sound f _ _ _ hr

theorem reject_detect (p : Program) (f : Nat → Nat) (q : Nat) (h : check p f q = false) :
    ∃ k, q < k ∧ reject p k (AFAnalyticPrefix.initial f k) q = true := by
  let t := compile p [q]
  let k := max q.succ (t.bound f)
  let fuel := max p.length.succ (t.bound f)
  have hLength : t.bound f ≤ k := Nat.le_max_right _ _
  have hFuel : t.bound f ≤ fuel := Nat.le_max_right _ _
  have hp : p.length < fuel := Nat.lt_of_succ_le (Nat.le_max_left _ _)
  refine ⟨k, Nat.lt_of_succ_le (Nat.le_max_left _ _), decide_eq_true ?_⟩
  have hr := Dialogue.evalBounded_complete f t fuel k hFuel hLength
  change Dialogue.evalBounded fuel (AFAnalyticPrefix.initial f k) (compile p [q]) =
    some (check p f q) at hr
  rwa [evalBounded_compile p _ [q] fuel hp, h] at hr

theorem branch_iff_check (p : Program) (f : Nat → Nat) :
    AFAnalyticPrefix.Branch (reject p) f ↔ ∀ q, check p f q = true :=
  AFAnalyticPrefix.branch_iff_total (reject p) (check p) f
    (fun k q _ => reject_sound p f k q) (reject_detect p f)

private theorem pureValue_prim : Primrec₂ pureValue := by
  change Primrec (fun x : State × Gate => pureValue x.1 x.2)
  let tag : State × Gate → Nat := fun x => x.2.1
  let left : State × Gate → Nat := fun x => x.2.2.1
  let right : State × Gate → Nat := fun x => x.2.2.2
  have ht : Primrec tag := Primrec.fst.comp Primrec.snd
  have hl : Primrec left := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec right := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec (fun x => read x.1 (left x)) := (Primrec.list_getD 0).comp Primrec.fst hl
  have hb : Primrec (fun x => read x.1 (right x)) := (Primrec.list_getD 0).comp Primrec.fst hr
  have hit (i : Nat) : PrimrecPred (fun x => tag x = i) :=
    Primrec.eq.comp ht (Primrec.const i)
  unfold pureValue
  refine Primrec.ite (hit 0) hl (Primrec.ite (hit 2) ha ?_)
  refine Primrec.ite (hit 3) (Primrec.nat_add.comp ha hb) ?_
  refine Primrec.ite (hit 4) (Primrec.nat_mul.comp ha hb) ?_
  refine Primrec.ite (hit 5) (Primrec.nat_sub.comp ha hb) ?_
  refine Primrec.ite (hit 6) (Primrec.ite (Primrec.eq.comp ha hb) (Primrec.const 1)
    (Primrec.const 0)) ?_
  refine Primrec.ite (hit 7) (Primrec.ite (Primrec.nat_lt.comp ha hb) (Primrec.const 1)
    (Primrec.const 0)) ?_
  exact Primrec.ite (hit 8) (Primrec₂.natPair.comp ha hb)
    (Primrec.ite (hit 9) (Primrec.fst.comp (Primrec.unpair.comp ha))
      (Primrec.ite (hit 10) (Primrec.snd.comp (Primrec.unpair.comp ha)) (Primrec.const 0)))

private theorem step_prim :
    Primrec₂ (fun xs (x : Option State × Gate) => step xs x.1 x.2) := by
  change Primrec (fun x : List Nat × (Option State × Gate) => step x.1 x.2.1 x.2.2)
  unfold step
  refine Primrec.option_bind (Primrec.fst.comp Primrec.snd) ?_
  change Primrec (fun y : (List Nat × (Option State × Gate)) × State =>
    if y.1.2.2.1 = 1 then y.1.1[read y.2 y.1.2.2.2.1]?.map (· :: y.2)
    else some (pureValue y.2 y.1.2.2 :: y.2))
  let gate : (List Nat × (Option State × Gate)) × State → Gate := fun y => y.1.2.2
  have hg : Primrec gate := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ht := Primrec.fst.comp hg
  have hn := Primrec.fst.comp (Primrec.snd.comp hg)
  have hs : Primrec (fun y : (List Nat × (Option State × Gate)) × State => y.2) := Primrec.snd
  have hidx : Primrec (fun y => read y.2 (gate y).2.1) := (Primrec.list_getD 0).comp hs hn
  refine Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) ?_ ?_
  · refine Primrec.option_map (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) hidx) ?_
    exact (Primrec.list_cons.comp Primrec.snd (hs.comp Primrec.fst))
  · exact Primrec.option_some.comp (Primrec.list_cons.comp (pureValue_prim.comp hs hg) hs)

private theorem output_prim : Primrec (fun s : State => s.headI != 0) :=
  Primrec.not.comp (Primrec.beq.comp Primrec.list_headI (Primrec.const 0))

/-- The universal interpreter is primitive recursive jointly in program, finite oracle and registers. -/
theorem runPrefix_prim :
    Primrec (fun x : Program × List Nat × State => runPrefix x.1 x.2.1 x.2.2) := by
  unfold runPrefix
  refine Primrec.option_map ?_ (output_prim.comp Primrec.snd)
  have hProg : Primrec (fun x : Program × List Nat × State => x.1) := Primrec.fst
  have hInit : Primrec (fun x : Program × List Nat × State => some x.2.2) :=
    Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)
  have hStep : Primrec₂ (fun (x : Program × List Nat × State) (y : Option State × Gate) =>
      step x.2.1 y.1 y.2) := by
    change Primrec (fun z : (Program × List Nat × State) × (Option State × Gate) =>
      step z.1.2.1 z.2.1 z.2.2)
    exact step_prim.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_foldl hProg hInit hStep

/-- A natural-number-indexed version of the universal bounded interpreter.
An invalid program code is unresolved. -/
def runIndex (i : Nat) (xs : List Nat) (q : Nat) : Option Bool :=
  (Encodable.decode (α := Program) i).bind fun p => runPrefix p xs [q]

theorem runIndex_encode (p : Program) (xs : List Nat) (q : Nat) :
    runIndex (Encodable.encode p) xs q = runPrefix p xs [q] := by
  simp [runIndex]

theorem runIndex_prim :
    Primrec (fun x : Nat × List Nat × Nat => runIndex x.1 x.2.1 x.2.2) := by
  unfold runIndex
  refine Primrec.option_bind (Primrec.decode.comp Primrec.fst) ?_
  change Primrec (fun y : (Nat × List Nat × Nat) × Program =>
    runPrefix y.2 y.1.2.1 [y.1.2.2])
  have hxs : Primrec (fun y : (Nat × List Nat × Nat) × Program => y.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun y : (Nat × List Nat × Nat) × Program => y.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun y : (Nat × List Nat × Nat) × Program => [y.1.2.2]) :=
    Primrec.list_cons.comp hq (Primrec.const [])
  exact runPrefix_prim.comp (Primrec.snd.pair (hxs.pair hs))

theorem runIndex_computable :
    Computable (fun x : Nat × List Nat × Nat => runIndex x.1 x.2.1 x.2.2) :=
  runIndex_prim.to_comp

theorem reject_prim (p : Program) :
    Primrec₂ (fun xs q => reject p 0 xs q) := by
  change Primrec (fun x : List Nat × Nat => decide (runPrefix p x.1 [x.2] = some false))
  have hs : Primrec (fun x : List Nat × Nat => [x.2]) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.const [])
  exact (Primrec.eq.comp (runPrefix_prim.comp ((Primrec.const p).pair
    (Primrec.fst.pair hs))) (Primrec.const (some false))).decide

private theorem accept_at_prim (p : Program) :
    Primrec₂ (fun (xs : List Nat) (k : Nat) => (List.range k).all
      fun q => !reject p k (xs.take k) q) := by
  change Primrec (fun x : List Nat × Nat => (List.range x.2).all
    fun q => !reject p x.2 (x.1.take x.2) q)
  refine Primrec.list_all (Primrec.list_range.comp Primrec.snd) ?_
  change Primrec (fun y : (List Nat × Nat) × Nat =>
    !reject p y.1.2 (y.1.1.take y.1.2) y.2)
  have ht : Primrec (fun y : (List Nat × Nat) × Nat => y.1.1.take y.1.2) :=
    Primrec.list_take.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)
  exact Primrec.not.comp ((reject_prim p).comp ht Primrec.snd)

/-- A fixed first-order verifier produces a genuinely computable tree predicate. -/
theorem accept_prim (p : Program) : Primrec (AFAnalyticPrefix.accept (reject p)) := by
  unfold AFAnalyticPrefix.accept
  exact Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
    (accept_at_prim p)

theorem accept_computable (p : Program) : Computable (AFAnalyticPrefix.accept (reject p)) :=
  (accept_prim p).to_comp

end AFOracleCircuit
