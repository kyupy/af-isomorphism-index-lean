import EffectiveTree
import StrictTraceKernel
import Mathlib.GroupTheory.FreeGroup.Basic

/-! A computable signed-word presentation of the strict trace-ordered group. -/
namespace AFEffectiveScaled

open AFTraceKernel

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α]

abbrev Model (p : ℕ → ℕ) := AFTraceKernel.Group (AFTreeSupport.treeGroup (α := α) p)
abbrev RatCode := ℤ × ℕ
abbrev Raw := RatCode × ℕ

def q (x : RatCode) : ℚ := (x.1 : ℚ) / (3 : ℚ)^x.2

def third (x : RatCode) : AFTraceKernel.thirds :=
  ⟨q x, x.2, x.1, by
    exact div_mul_cancel₀ _ (pow_ne_zero _ (by decide))⟩

theorem third_surjective : Function.Surjective third := by
  intro x
  obtain ⟨n,z,h⟩ := x.property
  refine ⟨(z,n), Subtype.ext ?_⟩
  exact (div_eq_iff (pow_ne_zero _ (by decide))).mpr h.symm

def rawZero : Raw := ((0,0), AFEffectiveTree.indexZero α)
def rawUnit : Raw := ((1,0), AFEffectiveTree.indexZero α)

def rawAdd (x y : Raw) : Raw :=
  ((x.1.1 * (3 : ℤ)^y.1.2 + y.1.1 * (3 : ℤ)^x.1.2, x.1.2+y.1.2),
    AFEffectiveTree.indexAdd α x.2 y.2)

def rawNeg (x : Raw) : Raw :=
  ((-x.1.1, x.1.2), AFEffectiveTree.indexNegate α x.2)

def decode (n : ℕ) : Raw := (Encodable.decode n).getD (rawZero α)

theorem decode_encode (x : Raw) : decode α (Encodable.encode x) = x := by
  rw [decode, Encodable.encodek]
  rfl

def zeroCode : ℕ := Encodable.encode (rawZero α)
def unitCode : ℕ := Encodable.encode (rawUnit α)
def addCode (x y : ℕ) : ℕ := Encodable.encode (rawAdd α (decode α x) (decode α y))
def negCode (x : ℕ) : ℕ := Encodable.encode (rawNeg α (decode α x))
def traceCode (x : ℕ) : ℚ := q (decode α x).1

noncomputable def rawValue (p : ℕ → ℕ) (x : Raw) : Model α p :=
  (third x.1, AFEffectiveTree.indexValue p x.2)

noncomputable def value (p : ℕ → ℕ) (x : ℕ) : Model α p :=
  rawValue α p (decode α x)

theorem value_surjective (p : ℕ → ℕ) : Function.Surjective (value α p) := by
  rintro ⟨r, h⟩
  obtain ⟨x, hx⟩ := third_surjective r
  obtain ⟨y, hy⟩ := AFEffectiveTree.indexValue_surjective p h
  refine ⟨Encodable.encode (x,y), ?_⟩
  rw [value, decode_encode]
  exact Prod.ext hx hy

theorem zero_correct (p : ℕ → ℕ) : value α p (zeroCode α) = 0 := by
  rw [value, zeroCode, decode_encode]
  apply Prod.ext
  · apply Subtype.ext
    norm_num [rawValue, rawZero, third, q]
  · exact AFEffectiveTree.indexZero_correct p

theorem unit_correct (p : ℕ → ℕ) : value α p (unitCode α) = AFTraceKernel.unit := by
  rw [value, unitCode, decode_encode]
  apply Prod.ext
  · apply Subtype.ext
    change (1 : ℚ) / (3 : ℚ)^0 = 1
    norm_num
  · exact AFEffectiveTree.indexZero_correct p

theorem add_correct (p : ℕ → ℕ) (x y : ℕ) :
    value α p (addCode α x y) = value α p x + value α p y := by
  rw [addCode, value, decode_encode]
  apply Prod.ext
  · apply Subtype.ext
    let a := (decode α x).1
    let b := (decode α y).1
    change (((a.1 * (3 : ℤ)^b.2 + b.1 * (3 : ℤ)^a.2 : ℤ) : ℚ) /
      (3 : ℚ)^(a.2+b.2)) = q a + q b
    dsimp only [q]
    push_cast
    rw [pow_add]
    have ha : (3 : ℚ)^a.2 ≠ 0 := pow_ne_zero _ (by decide)
    have hb : (3 : ℚ)^b.2 ≠ 0 := pow_ne_zero _ (by decide)
    field_simp [ha, hb]
  · exact AFEffectiveTree.indexAdd_correct p _ _

theorem neg_correct (p : ℕ → ℕ) (x : ℕ) :
    value α p (negCode α x) = - value α p x := by
  rw [negCode, value, decode_encode]
  apply Prod.ext
  · apply Subtype.ext
    change (((-(decode α x).1.1 : ℤ) : ℚ) / (3 : ℚ)^(decode α x).1.2) =
      -q (decode α x).1
    simp [q, neg_div]
  · exact AFEffectiveTree.indexNegate_correct p _

theorem trace_correct (p : ℕ → ℕ) (x : ℕ) : traceCode α x = traceQ (value α p x) := rfl

def eqCode [DecidableEq α] (p : ℕ → ℕ) (x y : ℕ) : Bool :=
  decide (traceCode α x = traceCode α y) &&
    AFEffectiveTree.equalIndices (α := α) p (decode α x).2 (decode α y).2

def leCode [DecidableEq α] (p : ℕ → ℕ) (x y : ℕ) : Bool :=
  eqCode α p x y || decide (traceCode α x < traceCode α y)

def isZero [DecidableEq α] (p : ℕ → ℕ) (x : ℕ) : Bool :=
  eqCode α p x (zeroCode α)

def isPositive [DecidableEq α] (p : ℕ → ℕ) (x : ℕ) : Bool :=
  leCode α p (zeroCode α) x

theorem eq_correct [DecidableEq α] (p : ℕ → ℕ) (x y : ℕ) :
    eqCode α p x y = true ↔ value α p x = value α p y := by
  simp only [eqCode, Bool.and_eq_true, decide_eq_true_eq, AFEffectiveTree.index_kernel_decision]
  refine ⟨fun h ↦ Prod.ext (Subtype.ext h.1) h.2, fun h ↦ ⟨?_, congrArg Prod.snd h⟩⟩
  exact congrArg traceQ h

theorem le_correct [DecidableEq α] (p : ℕ → ℕ) (x y : ℕ) :
    leCode α p x y = true ↔ Le (value α p x) (value α p y) := by
  rw [leCode, Bool.or_eq_true, eq_correct]
  exact or_congr Iff.rfl (by rw [decide_eq_true_eq]; rfl)

theorem isZero_correct [DecidableEq α] (p : ℕ → ℕ) (x : ℕ) :
    isZero α p x = true ↔ value α p x = 0 := by
  rw [isZero, eq_correct, zero_correct]

theorem isPositive_correct [DecidableEq α] (p : ℕ → ℕ) (x : ℕ) :
    isPositive α p x = true ↔ Pos (value α p x) := by
  rw [isPositive, le_correct, zero_correct, Pos]

/-- The model's unperforation applies to the coded group since its tree group is
a subgroup of a rational coordinate space. -/
theorem value_unperforated (p : ℕ → ℕ) (n : ℕ) (hn : 0 < n) (x : ℕ) :
    Pos (n • value α p x) → Pos (value α p x) :=
  unperforated (fun m hm h hh ↦ by
    have hz : m • h.val = 0 := congrArg Subtype.val hh
    apply Subtype.ext
    ext v
    have hv : (m : ℚ) * h.val v = 0 := by
      simpa only [Finsupp.nsmul_apply, Finsupp.zero_apply, nsmul_eq_mul] using
        congrArg (fun f : AFTreeSupport.Coords α ↦ f v) hz
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    exact (mul_eq_zero.mp hv).resolve_left hmQ) n hn _

/-- All scaled codes may be used as names of free generators. This choice
makes surjectivity immediate, and no reduction of an input word is needed. -/
abbrev SignedWord := List (ℕ × Bool)

def signedCode (t : ℕ × Bool) : ℕ := if t.2 then t.1 else negCode α t.1

def wordCode : SignedWord → ℕ
  | [] => zeroCode α
  | t :: w => addCode α (signedCode α t) (wordCode w)

noncomputable def presentation (p : ℕ → ℕ) :
    FreeGroup ℕ →* Multiplicative (Model α p) :=
  FreeGroup.lift (fun x ↦ Multiplicative.ofAdd (value α p x))

theorem presentation_surjective (p : ℕ → ℕ) : Function.Surjective (presentation α p) := by
  intro x
  obtain ⟨n, hn⟩ := value_surjective α p x.toAdd
  exact ⟨FreeGroup.of n, by simp [presentation, hn]⟩

theorem word_correct (p : ℕ → ℕ) (w : SignedWord) :
    value α p (wordCode α w) = (presentation α p (FreeGroup.mk w)).toAdd := by
  rw [presentation, FreeGroup.lift_mk]
  induction w with
  | nil => exact zero_correct α p
  | cons t w ih =>
    rw [wordCode, add_correct, ih]
    change value α p (signedCode α t) + _ =
      (cond t.2 (Multiplicative.ofAdd (value α p t.1))
        (Multiplicative.ofAdd (value α p t.1))⁻¹).toAdd + _
    congr 1
    cases ht : t.2 <;> simp [signedCode, ht, neg_correct]

/-- These are the two word predicates of EGM §§3.1 and 5.3.1 (decidable here). -/
def wordKernel [DecidableEq α] (p : ℕ → ℕ) (w : SignedWord) : Bool :=
  isZero α p (wordCode α w)

def wordCone [DecidableEq α] (p : ℕ → ℕ) (w : SignedWord) : Bool :=
  isPositive α p (wordCode α w)

theorem wordKernel_correct [DecidableEq α] (p : ℕ → ℕ) (w : SignedWord) :
    wordKernel α p w = true ↔ FreeGroup.mk w ∈ (presentation α p).ker := by
  rw [wordKernel, isZero_correct, word_correct, MonoidHom.mem_ker]
  rfl

theorem wordCone_correct [DecidableEq α] (p : ℕ → ℕ) (w : SignedWord) :
    wordCone α p w = true ↔ Pos (presentation α p (FreeGroup.mk w)).toAdd := by
  rw [wordCone, isPositive_correct, word_correct]

def orderUnitWord : SignedWord := [(unitCode α, true)]

theorem orderUnitWord_correct (p : ℕ → ℕ) :
    (presentation α p (FreeGroup.mk (orderUnitWord α))).toAdd = AFTraceKernel.unit := by
  rw [← word_correct, orderUnitWord, wordCode, add_correct, wordCode, zero_correct]
  simpa [signedCode] using unit_correct α p


private def testPrime := AFEffectiveTree.primeLabels
private def testInfinitesimal : ℕ :=
  Encodable.encode (((0,0),
    Encodable.encode ([(1, .inl (AFEffectiveTree.root, 0))] : AFEffectiveTree.Word ℕ)) : Raw)
private def testThird : ℕ := Encodable.encode (((1,1), AFEffectiveTree.indexZero ℕ) : Raw)

#guard eqCode ℕ testPrime (addCode ℕ testThird (addCode ℕ testThird testThird)) (unitCode ℕ)
#guard !(isPositive ℕ testPrime testInfinitesimal)
#guard !(leCode ℕ testPrime testInfinitesimal (zeroCode ℕ))
#guard isPositive ℕ testPrime (addCode ℕ testInfinitesimal testThird)
#guard wordKernel ℕ testPrime [(testInfinitesimal,true), (testInfinitesimal,false)]
#guard wordCone ℕ testPrime (orderUnitWord ℕ)
#guard !(wordCone ℕ testPrime [(unitCode ℕ,false)])
#guard wordCone ℕ testPrime []

#print axioms value_surjective
#print axioms zero_correct
#print axioms unit_correct
#print axioms add_correct
#print axioms neg_correct
#print axioms trace_correct
#print axioms eq_correct
#print axioms le_correct
#print axioms isZero_correct
#print axioms isPositive_correct
#print axioms value_unperforated
#print axioms presentation_surjective
#print axioms word_correct
#print axioms wordKernel_correct
#print axioms wordCone_correct
#print axioms orderUnitWord_correct

end AFEffectiveScaled
