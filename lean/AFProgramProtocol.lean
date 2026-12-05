import Mathlib.Data.Nat.Pairing

/-! A numerical query protocol for the executable AF presentation.
The protocol, invalid-tag branch, and source-index specialization have
recursion-theoretic proofs. The AF implementation on supported tags is a
separate predicate, not a field disguised as computability of the protocol. -/

namespace AFProgramIndex

/-- Fixed order of supported queries: add, multiply, adjoint, Gaussian
rational scaling, equality, norm brackets, trace, zero, and one. -/
def tagCount : ℕ := 9

def mkQuery (tag a b : ℕ) : ℕ := Nat.pair tag (Nat.pair a b)

def tag (q : ℕ) : ℕ := q.unpair.1
def argA (q : ℕ) : ℕ := q.unpair.2.unpair.1
def argB (q : ℕ) : ℕ := q.unpair.2.unpair.2

def input (source q : ℕ) : ℕ := Nat.pair source q

def sourceOf (n : ℕ) : ℕ := n.unpair.1
def queryOf (n : ℕ) : ℕ := n.unpair.2

def Supported (q : ℕ) : Prop := tag q < tagCount

instance (q : ℕ) : Decidable (Supported q) :=
  inferInstanceAs (Decidable (tag q < tagCount))

@[simp] theorem tag_mkQuery (t a b : ℕ) : tag (mkQuery t a b) = t := by
  simp [tag, mkQuery]

@[simp] theorem argA_mkQuery (t a b : ℕ) : argA (mkQuery t a b) = a := by
  simp [argA, mkQuery]

@[simp] theorem argB_mkQuery (t a b : ℕ) : argB (mkQuery t a b) = b := by
  simp [argB, mkQuery]

@[simp] theorem source_input (e q : ℕ) : sourceOf (input e q) = e := by
  simp [sourceOf, input]

@[simp] theorem query_input (e q : ℕ) : queryOf (input e q) = q := by
  simp [queryOf, input]

/-- Nonzero replies encode success, including valid payload zero. Zero is
ordinary termination with a malformed result, not program divergence. -/
def replyCode : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

def replyDecode : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

@[simp] theorem replyDecode_code (r : Option ℕ) : replyDecode (replyCode r) = r := by
  cases r <;> rfl

@[simp] theorem replyCode_decode (n : ℕ) : replyCode (replyDecode n) = n := by
  cases n <;> rfl

/-- The semantic values are numerical encodings of names, Booleans, or
rational data. The scalar payload is a code of a Gaussian rational. -/
structure Operations where
  add : ℕ → ℕ → Option ℕ
  mul : ℕ → ℕ → Option ℕ
  adjoint : ℕ → Option ℕ
  scale : ℕ → ℕ → Option ℕ
  equal : ℕ → ℕ → Option ℕ
  norm : ℕ → ℕ → Option ℕ
  trace : ℕ → Option ℕ
  zero : ℕ
  one : ℕ

def Operations.response (P : Operations) (q : ℕ) : Option ℕ :=
  let a := argA q
  let b := argB q
  match tag q with
  | 0 => P.add a b
  | 1 => P.mul a b
  | 2 => P.adjoint a
  | 3 => P.scale a b
  | 4 => P.equal a b
  | 5 => P.norm a b
  | 6 => P.trace a
  | 7 => some P.zero
  | 8 => some P.one
  | _ => none

theorem response_unsupported (P : Operations) (q : ℕ) (h : ¬ Supported q) :
    P.response q = none := by
  have hge : 9 ≤ tag q := by
    exact Nat.le_of_not_gt h
  unfold Operations.response
  split <;> first | rfl | omega

/-- This total mathematical function specifies the single paired
interpreter. Its definition does not assert occurrence of machine code. -/
def semanticEval (family : ℕ → Operations) (n : ℕ) : ℕ :=
  replyCode ((family (sourceOf n)).response (queryOf n))

theorem semanticEval_input (family : ℕ → Operations) (e q : ℕ) :
    semanticEval family (input e q) = replyCode ((family e).response q) := by
  simp [semanticEval]

end AFProgramIndex
