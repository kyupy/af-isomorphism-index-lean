import AFOracleCircuit

/-!
# Arithmetic matrices with oracle calls as first-order check circuits

The machine input is the natural number parameter of the universal test.
A formula inside a test is quantifier-free; a universal quantifier is
realized by asking the tree to pass the same circuit at every input.
-/

namespace AFOracleArithmetic

open AFOracleCircuit

private def push (f : Nat → Nat) (s : State) (g : Gate) : State :=
  if g.1 = 1 then f (read s g.2.1) :: s else pureValue s g :: s

private def run (f : Nat → Nat) (p : Program) (s : State) : State :=
  p.foldl (push f) s

private theorem run_append (f : Nat → Nat) (p r : Program) (s : State) :
    run f (p ++ r) s = run f r (run f p s) := by
  simp only [run, List.foldl_append]

private theorem run_singleton (f : Nat → Nat) (g : Gate) (s : State) :
    run f [g] s = push f s g := rfl

private theorem eval_compile (f : Nat → Nat) (p : Program) (s : State) :
    (compile p s).eval f = ((run f p s).headI != 0) := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    by_cases hg : g.1 = 1
    · simpa only [compile, ite_eq_left hg, AFOracleDialogue.Dialogue.eval, run,
        List.foldl_cons, push] using ih (f (read s g.2.1) :: s)
    · simpa only [compile, ite_eq_right hg, run, List.foldl_cons, push] using
        ih (pureValue s g :: s)

private theorem read_append (r s : State) (i : Nat) :
    read (r ++ s) (r.length + i) = read s i := by
  induction r with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons a r ih =>
    have h : (a :: r).length + i = (r.length + i).succ := by
      simpa only [List.length_cons] using Nat.succ_add r.length i
    rw [h]
    exact ih

/-- Operations needing one value, including one adaptive oracle query. -/
inductive Unary where
  | oracle | left | right

def Unary.tag : Unary → Nat
  | .oracle => 1
  | .left => 9
  | .right => 10

def Unary.eval (f : Nat → Nat) : Unary → Nat → Nat
  | .oracle, n => f n
  | .left, n => (Nat.unpair n).1
  | .right, n => (Nat.unpair n).2

private theorem push_unary (f : Nat → Nat) (op : Unary) (a : Nat) (s : State) :
    push f (a :: s) (op.tag, 0, 0) = op.eval f a :: a :: s := by
  cases op <;> rfl

/-- Operations on two values; equality and less-than take values in `{0,1}`. -/
inductive Binary where
  | add | mul | sub | equal | less | pair

def Binary.tag : Binary → Nat
  | .add => 3
  | .mul => 4
  | .sub => 5
  | .equal => 6
  | .less => 7
  | .pair => 8

def Binary.eval : Binary → Nat → Nat → Nat
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .sub, a, b => a - b
  | .equal, a, b => if a = b then 1 else 0
  | .less, a, b => if a < b then 1 else 0
  | .pair, a, b => Nat.pair a b

private theorem push_binary (f : Nat → Nat) (op : Binary) (s : State) (i j : Nat) :
    push f s (op.tag, i, j) = op.eval (read s i) (read s j) :: s := by
  cases op <;> rfl

/-- Natural-number arithmetic terms, with one input that can encode a tuple. -/
inductive Term where
  | number : Nat → Term
  | input : Term
  | unary : Unary → Term → Term
  | binary : Binary → Term → Term → Term

namespace Term

def eval (f : Nat → Nat) (q : Nat) : Term → Nat
  | .number n => n
  | .input => q
  | .unary op t => op.eval f (eval f q t)
  | .binary op a b => op.eval (eval f q a) (eval f q b)

/-- The number of registers pushed by one compiled term. -/
def cost : Term → Nat
  | .number _ => 1
  | .input => 1
  | .unary _ t => t.cost + 1
  | .binary _ a b => a.cost + b.cost + 1

/-- A term pushes its value. The incoming input lies `offset` registers below the top. -/
def code : Term → Nat → Program
  | .number n, _ => [(0, n, 0)]
  | .input, offset => [(2, offset, 0)]
  | .unary op t, offset => t.code offset ++ [(op.tag, 0, 0)]
  | .binary op a b, offset =>
      a.code offset ++ (b.code (a.cost + offset) ++ [(op.tag, b.cost, 0)])

/-- Executing the circuit preserves the old registers and puts the correct value first. -/
private theorem run_code (f : Nat → Nat) (q : Nat) (t : Term) (offset : Nat) (s : State)
    (hs : read s offset = q) :
    ∃ tail : State, tail.length + 1 = t.cost ∧
      run f (t.code offset) s = (t.eval f q :: tail) ++ s := by
  induction t generalizing offset s with
  | number n =>
    exact ⟨[], rfl, rfl⟩
  | input =>
    refine ⟨[], rfl, ?_⟩
    exact congrArg (fun v => v :: s) hs
  | unary op t ih =>
    obtain ⟨r, hr, hRun⟩ := ih offset s hs
    refine ⟨t.eval f q :: r, ?_, ?_⟩
    · simp only [List.length_cons, cost, hr]
    · simp only [code, run_append, hRun, run_singleton, List.cons_append, push_unary, eval]
  | binary op a b iha ihb =>
    obtain ⟨ra, ha, hRunA⟩ := iha offset s hs
    let sa := (a.eval f q :: ra) ++ s
    have hInputA : read sa (a.cost + offset) = q := by
      change read ((a.eval f q :: ra) ++ s) (a.cost + offset) = q
      have hLength : (a.eval f q :: ra).length = a.cost := ha
      rw [← hLength]
      exact (read_append (a.eval f q :: ra) s offset).trans hs
    obtain ⟨rb, hb, hRunB⟩ := ihb (a.cost + offset) sa hInputA
    refine ⟨(b.eval f q :: rb) ++ (a.eval f q :: ra), ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, ha, hb, cost, Nat.add_comm b.cost a.cost]
    · have hReadA : read ((b.eval f q :: rb) ++ sa) b.cost = a.eval f q := by
        have hLength : (b.eval f q :: rb).length = b.cost := hb
        rw [← hLength]
        have hTop : read sa 0 = a.eval f q := rfl
        simpa only [Nat.add_zero] using (read_append (b.eval f q :: rb) sa 0).trans hTop
      have hReadB : read ((b.eval f q :: rb) ++ sa) 0 = b.eval f q := rfl
      rw [code, run_append, run_append, hRunA]
      change run f [(op.tag, b.cost, 0)] (run f (b.code (a.cost + offset)) sa) = _
      rw [hRunB, run_singleton, push_binary, hReadA, hReadB]
      simp only [eval, sa, List.cons_append, List.append_assoc]

/-- Running a term as a circuit reads its value as a zero/nonzero test. -/
theorem check_code (f : Nat → Nat) (q : Nat) (t : Term) :
    check (t.code 0) f q = (t.eval f q != 0) := by
  obtain ⟨r, _, hr⟩ := run_code f q t 0 [q] rfl
  simp only [check, eval_compile, hr, List.cons_append, List.headI_cons]

end Term

/-- Pack an arbitrary finite sequence of natural inputs into one test index. -/
def pack : List Nat → Nat
  | [] => 0
  | n :: ns => Nat.pair n (pack ns)

private theorem unpair_pack (xs : List Nat) :
    Nat.unpair (pack xs) = (xs.getD 0 0, pack xs.tail) := by
  cases xs with
  | nil => rfl
  | cons n ns => exact Nat.unpair_pair n (pack ns)

/-- Read a coordinate from a tuple encoded in a term; absent coordinates are zero. -/
def Term.coordinate (t : Term) : Nat → Term
  | 0 => .unary .left t
  | i + 1 => (Term.unary .right t).coordinate i

theorem Term.eval_coordinate (f : Nat → Nat) (q i : Nat) (xs : List Nat) (t : Term)
    (ht : t.eval f q = pack xs) :
    (t.coordinate i).eval f q = xs.getD i 0 := by
  induction i generalizing xs t with
  | zero =>
    change (Nat.unpair (t.eval f q)).1 = xs.getD 0 0
    rw [ht, unpair_pack]
  | succ i ih =>
    have hnext : (Term.unary .right t).eval f q = pack xs.tail := by
      change (Nat.unpair (t.eval f q)).2 = pack xs.tail
      rw [ht, unpair_pack]
    have h := ih xs.tail (.unary .right t) hnext
    cases xs <;> exact h

theorem eval_input_coordinate (f : Nat → Nat) (xs : List Nat) (i : Nat) :
    (Term.input.coordinate i).eval f (pack xs) = xs.getD i 0 :=
  Term.eval_coordinate f (pack xs) i xs .input rfl

/-- Quantifier-free formulas of arithmetic with an additional oracle. -/
inductive Formula where
  | truth : Bool → Formula
  | equal : Term → Term → Formula
  | less : Term → Term → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula

namespace Formula

def eval (f : Nat → Nat) (q : Nat) : Formula → Bool
  | .truth b => b
  | .equal a b => decide (a.eval f q = b.eval f q)
  | .less a b => decide (a.eval f q < b.eval f q)
  | .not p => !eval f q p
  | .and p r => eval f q p && eval f q r
  | .or p r => eval f q p || eval f q r

/-- Lower a Boolean matrix to a natural expression taking only the values zero and one. -/
def lower : Formula → Term
  | .truth b => .number (if b then 1 else 0)
  | .equal a b => .binary .equal a b
  | .less a b => .binary .less a b
  | .not p => .binary .sub (.number 1) p.lower
  | .and p r => .binary .mul p.lower r.lower
  | .or p r => .binary .less (.number 0) (.binary .add p.lower r.lower)

private def bit (b : Bool) : Nat := if b then 1 else 0

private theorem bit_not (a : Bool) : 1 - bit a = bit (!a) := by
  cases a <;> rfl

private theorem bit_and (a b : Bool) : bit a * bit b = bit (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bit_or (a b : Bool) : (if 0 < bit a + bit b then 1 else 0) = bit (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bit_nonzero (a : Bool) : (bit a != 0) = a := by
  cases a <;> rfl

theorem eval_lower (f : Nat → Nat) (q : Nat) (p : Formula) :
    p.lower.eval f q = if p.eval f q then 1 else 0 := by
  induction p with
  | truth b => rfl
  | equal a b =>
    by_cases h : a.eval f q = b.eval f q <;> simp [lower, Term.eval, Binary.eval, eval, h]
  | less a b =>
    by_cases h : a.eval f q < b.eval f q <;> simp [lower, Term.eval, Binary.eval, eval, h]
  | not p ih =>
    simp only [lower, Term.eval, Binary.eval, ih, eval]
    exact bit_not _
  | and p r ihp ihr =>
    simp only [lower, Term.eval, Binary.eval, ihp, ihr, eval]
    exact bit_and _ _
  | or p r ihp ihr =>
    simp only [lower, Term.eval, Binary.eval, ihp, ihr, eval]
    exact bit_or _ _

def code (p : Formula) : Program := p.lower.code 0

/-- The output of the compiled circuit is exactly the formula's Boolean truth value. -/
theorem check_code (p : Formula) (f : Nat → Nat) (q : Nat) :
    check p.code f q = p.eval f q := by
  rw [code, Term.check_code, eval_lower]
  exact bit_nonzero _

/-- A single universal quantifier is implemented by the indexed family of finite tests. -/
theorem branch_iff_forall (p : Formula) (f : Nat → Nat) :
    AFAnalyticPrefix.Branch (reject p.code) f ↔ ∀ q, p.eval f q = true := by
  simp only [branch_iff_check, check_code]

theorem accept_computable (p : Formula) :
    Computable (AFAnalyticPrefix.accept (reject p.code)) :=
  AFOracleCircuit.accept_computable p.code

end Formula

end AFOracleArithmetic
