import AFHierarchyRows
import AFOracleArithmetic

/-!
# Effective atoms of hierarchy-row checks

One oracle stores a domain decision table, a strict-comparison decision
table, hierarchy rows, and the designated base index. This module gives
literal arithmetic/circuit implementations for finite accesses and Boolean
row checks. It does not certify the decision tables against raw program
indices, or implement the bounded relative halting-certificate atom.
-/

namespace AFHierarchyEasyAtoms

open AFOracleArithmetic
open AFHierarchyRows

/-- Tracks 0, 1, 2 are the domain table, comparison table and rows. Track 3,
at position 0, is a named base row, independently subject to leastness tests. -/
def access (z : Oracle) (tag address : Nat) : Nat := z (Nat.pair tag address)

def isSet (n : Nat) : Bool := !decide (n = 0)

def presentation (z : Oracle) : Presentation where
  inDomain x := isSet (access z 0 x)
  before x y := isSet (access z 1 (Nat.pair x y))
  base := access z 3 0

def history (z : Oracle) : Oracle := access z 2

def accessTerm (tag : Nat) (address : Term) : Term :=
  .unary .oracle (.binary .pair (.number tag) address)

def domainTerm (x : Term) : Term := accessTerm 0 x

def beforeTerm (x y : Term) : Term := accessTerm 1 (.binary .pair x y)

def rowTerm (x q : Term) : Term := accessTerm 2 (.binary .pair x q)

def baseTerm : Term := accessTerm 3 (.number 0)

def nonzero (x : Term) : Formula := .not (.equal x (.number 0))

def domainAtom (x : Term) : Formula := nonzero (domainTerm x)

def beforeAtom (x y : Term) : Formula := nonzero (beforeTerm x y)

def baseMemberAtom : Formula := domainAtom baseTerm

def leastAtom (x : Term) : Formula :=
  .not (.and (domainAtom x) (beforeAtom x baseTerm))

def activeAtom (x : Term) : Formula :=
  .and (domainAtom x) (.not (.equal x baseTerm))

def zeroBitAtom (x q : Term) : Formula := .equal (rowTerm x q) (.number 0)

def oneBitAtom (x q : Term) : Formula := .equal (rowTerm x q) (.number 1)

def shapeAtom (x q : Term) : Formula :=
  .or (zeroBitAtom x q) (.and (activeAtom x) (oneBitAtom x q))

/-- The verifier event remains a formula argument, with no correctness
presumption about a relative program's actual computation. -/
def zeroPhase (x q : Term) (certificate : Formula) : Formula :=
  .or (.not (activeAtom x)) (.or (.not (zeroBitAtom x q)) (.not certificate))

def positivePhase (x q : Term) (certificate : Formula) : Formula :=
  .or (.not (activeAtom x)) (.or (zeroBitAtom x q) certificate)

theorem domainAtom_eval (z : Oracle) (u : Nat) (x : Term) :
    (domainAtom x).eval z u = (presentation z).inDomain (x.eval z u) := rfl

theorem beforeAtom_eval (z : Oracle) (u : Nat) (x y : Term) :
    (beforeAtom x y).eval z u = (presentation z).before (x.eval z u) (y.eval z u) := rfl

theorem rowTerm_eval (z : Oracle) (u : Nat) (x q : Term) :
    (rowTerm x q).eval z u = row (history z) (x.eval z u) (q.eval z u) := rfl

theorem baseTerm_eval (z : Oracle) (u : Nat) :
    baseTerm.eval z u = (presentation z).base := rfl

theorem baseMemberAtom_eval (z : Oracle) (u : Nat) :
    baseMemberAtom.eval z u = (presentation z).inDomain (presentation z).base := rfl

theorem leastAtom_eval (z : Oracle) (u : Nat) (x : Term) :
    (leastAtom x).eval z u = baseTest (presentation z) (x.eval z u) := by
  change Bool.not ((domainAtom x).eval z u && (beforeAtom x baseTerm).eval z u) = _
  rw [domainAtom_eval, beforeAtom_eval, baseTerm_eval]
  cases hd : (presentation z).inDomain (x.eval z u) <;> simp [baseTest, hd]

theorem activeAtom_eval (z : Oracle) (u : Nat) (x : Term) :
    (activeAtom x).eval z u = usesJump (presentation z) (x.eval z u) := by
  change ((domainAtom x).eval z u && !decide (x.eval z u = baseTerm.eval z u)) = _
  rw [domainAtom_eval, baseTerm_eval]
  by_cases h : x.eval z u = (presentation z).base <;> simp [usesJump, h]

theorem shapeAtom_eval (z : Oracle) (u : Nat) (x q : Term) :
    (shapeAtom x q).eval z u = rowShape (presentation z) (history z) (x.eval z u) (q.eval z u) := by
  change (decide ((rowTerm x q).eval z u = 0) ||
    ((activeAtom x).eval z u && decide ((rowTerm x q).eval z u = 1))) = _
  simp only [rowTerm_eval, activeAtom_eval]
  unfold rowShape shape
  cases ha : usesJump (presentation z) (x.eval z u) <;>
    by_cases h0 : row (history z) (x.eval z u) (q.eval z u) = 0 <;>
    by_cases h1 : row (history z) (x.eval z u) (q.eval z u) = 1 <;>
    simp [h0, h1]

theorem zeroPhase_eval (z : Oracle) (u : Nat) (x q : Term) (certificate : Formula) :
    (zeroPhase x q certificate).eval z u =
      zeroTest (usesJump (presentation z) (x.eval z u))
        (row (history z) (x.eval z u) (q.eval z u)) (certificate.eval z u) := by
  change Bool.or (Bool.not ((activeAtom x).eval z u))
    (Bool.or (Bool.not (decide ((rowTerm x q).eval z u = 0))) (Bool.not (certificate.eval z u))) = _
  simp only [activeAtom_eval, rowTerm_eval]
  by_cases h : row (history z) (x.eval z u) (q.eval z u) = 0 <;> simp [zeroTest, h]

theorem positivePhase_eval (z : Oracle) (u : Nat) (x q : Term) (certificate : Formula) :
    (positivePhase x q certificate).eval z u =
      positiveTest (usesJump (presentation z) (x.eval z u))
        (row (history z) (x.eval z u) (q.eval z u)) (certificate.eval z u) := by
  change Bool.or (Bool.not ((activeAtom x).eval z u))
    (Bool.or (decide ((rowTerm x q).eval z u = 0)) (certificate.eval z u)) = _
  simp only [activeAtom_eval, rowTerm_eval]
  by_cases h : row (history z) (x.eval z u) (q.eval z u) = 0
  · simp [positiveTest, h]
  · simp [positiveTest, h, beq_eq_false_iff_ne.mpr h]

private def bit (x : Term) : Term := .binary .less (.number 0) x

private theorem bit_eval (z : Oracle) (u : Nat) (x : Term) :
    (bit x).eval z u = (if x.eval z u = 0 then 0 else 1) := by
  change (if 0 < x.eval z u then 1 else 0) = _
  simp only [Nat.pos_iff_ne_zero]
  by_cases h : x.eval z u = 0 <;> simp [h]

/-- A predecessor-join oracle lookup is itself a finite arithmetic term. -/
def predecessorTerm (x address : Term) : Term :=
  let y := Term.unary .left address
  .binary .mul (.binary .mul (bit (domainTerm y)) (bit (beforeTerm y x))) (accessTerm 2 address)

theorem predecessorTerm_eval (z : Oracle) (u : Nat) (x address : Term) :
    (predecessorTerm x address).eval z u =
      predecessorJoin (presentation z) (history z) (x.eval z u) (address.eval z u) := by
  change ((bit (domainTerm (.unary .left address))).eval z u *
    (bit (beforeTerm (.unary .left address) x)).eval z u) * (accessTerm 2 address).eval z u = _
  simp only [bit_eval]
  let a := access z 0 (address.eval z u).unpair.1
  let b := access z 1 (Nat.pair (address.eval z u).unpair.1 (x.eval z u))
  let c := access z 2 (address.eval z u)
  change (if a = 0 then 0 else 1) * (if b = 0 then 0 else 1) * c =
    if isSet a && isSet b then c else 0
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [isSet, ha, hb]

/-- Raw domain and order table entries can separately be required to encode canonical bits. -/
def binaryBitAtom (x : Term) : Formula := .or (.equal x (.number 0)) (.equal x (.number 1))

theorem binaryBitAtom_eval (z : Oracle) (u : Nat) (x : Term) :
    (binaryBitAtom x).eval z u = true ↔ x.eval z u = 0 ∨ x.eval z u = 1 := by
  change (decide (x.eval z u = 0) || decide (x.eval z u = 1)) = true ↔ _
  rw [Bool.or_eq_true]
  exact or_congr decide_eq_true_iff decide_eq_true_iff

/-- One fixed arithmetic matrix, with the row/query pair packed in its input. -/
def easyTest : Formula :=
  let x := Term.input.coordinate 0
  let q := Term.input.coordinate 1
  .and baseMemberAtom (.and (leastAtom x) (shapeAtom x q))

def EasyCorrect (z : Oracle) : Prop :=
  BaseCorrect (presentation z) ∧ ∀ x q, rowShape (presentation z) (history z) x q = true

private theorem easyTest_eval (z : Oracle) (u : Nat) :
    easyTest.eval z u = true ↔
      (presentation z).inDomain (presentation z).base = true ∧
      baseTest (presentation z) ((Term.input.coordinate 0).eval z u) = true ∧
      rowShape (presentation z) (history z)
        ((Term.input.coordinate 0).eval z u) ((Term.input.coordinate 1).eval z u) = true := by
  change (baseMemberAtom.eval z u && ((leastAtom (Term.input.coordinate 0)).eval z u &&
    (shapeAtom (Term.input.coordinate 0) (Term.input.coordinate 1)).eval z u)) = true ↔ _
  simp only [Bool.and_eq_true, baseMemberAtom_eval, leastAtom_eval, shapeAtom_eval]

theorem easyCorrect_iff_tests (z : Oracle) :
    EasyCorrect z ↔ ∀ u : Nat, easyTest.eval z u = true := by
  constructor
  · rintro ⟨⟨hBase, hLeast⟩, hShape⟩ u
    exact (easyTest_eval z u).2
      ⟨hBase, (baseTest_iff _ _).2 (hLeast _), hShape _ _⟩
  · intro h
    have hPair (x q : Nat) : (presentation z).inDomain (presentation z).base = true ∧
        baseTest (presentation z) x = true ∧ rowShape (presentation z) (history z) x q = true := by
      have hx := eval_input_coordinate z [x, q] 0
      have hq := eval_input_coordinate z [x, q] 1
      have hu := (easyTest_eval z (pack [x, q])).1 (h (pack [x, q]))
      rw [hx, hq] at hu
      exact hu
    exact ⟨⟨(hPair 0 0).1, fun x => (baseTest_iff _ _).1 (hPair x 0).2.1⟩,
      fun x q => (hPair x q).2.2⟩

/-- The actual fixed circuit tree has precisely the easily checkable hierarchy constraints. -/
theorem easyCorrect_iff_branch (z : Oracle) :
    EasyCorrect z ↔ AFAnalyticPrefix.Branch (AFOracleCircuit.reject easyTest.code) z :=
  (easyCorrect_iff_tests z).trans (Formula.branch_iff_forall easyTest z).symm

theorem easyTree_computable :
    Computable (AFAnalyticPrefix.accept (AFOracleCircuit.reject easyTest.code)) :=
  Formula.accept_computable easyTest

end AFHierarchyEasyAtoms
