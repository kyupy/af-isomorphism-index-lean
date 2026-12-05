import EffectiveScaled
import Mathlib.Computability.Partrec

/-! Source-independent integer and trace arithmetic in the actual
scaled-group numerals. The tree-word field is not interpreted here. -/
namespace AFScaledScalarCore

open AFEffectiveScaled Encodable Denumerable

abbrev Signed := ℕ × ℕ

def splitInt (n : ℕ) : Signed :=
  bif n.bodd then (0,n.div2+1) else (n.div2,0)

theorem splitInt_primrec : Primrec splitInt :=
  Primrec.cond Primrec.nat_bodd
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.nat_div2))
    (Primrec.pair Primrec.nat_div2 (Primrec.const 0))

def realize (s : Signed) : ℤ := (s.1 : ℤ) - s.2

def packInt (s : Signed) : ℕ :=
  if s.2 ≤ s.1 then 2 * (s.1 - s.2) else 2 * (s.2 - s.1 - 1) + 1

theorem packInt_primrec : Primrec packInt := by
  have h₂ {f : Signed → ℕ} (h : Primrec f) : Primrec (fun p => 2 * f p) :=
    Primrec.nat_mul.comp (Primrec.const 2) h
  have ha : Primrec (fun p : Signed => p.1) := Primrec.fst
  have hb : Primrec (fun p : Signed => p.2) := Primrec.snd
  exact Primrec.ite (Primrec.nat_le.comp hb ha)
    (h₂ (Primrec.nat_sub.comp ha hb))
    (Primrec.succ.comp (h₂ (Primrec.nat_sub.comp (Primrec.nat_sub.comp hb ha) (Primrec.const 1))))

theorem packInt_exact (s : Signed) : packInt s = encode (realize s) := by
  obtain ⟨a,b⟩ := s
  by_cases h : b ≤ a
  · have hx : (a : ℤ) - b = Int.ofNat (a-b) := (Int.natCast_sub h).symm
    simp only [realize, packInt, ite_true, h, hx]
    rfl
  · have hx : (a : ℤ) - b = Int.negSucc (b-a-1) := by omega
    simp only [realize, packInt, ite_false, h, hx]
    rfl

theorem splitInt_exact (n : ℕ) : realize (splitInt n) = ofNat ℤ n := by
  suffices h : packInt (splitInt n) = n by
    apply encode_injective
    rw [← packInt_exact, h, encode_ofNat]
  have hn := Nat.bit_bodd_div2 n
  cases h : n.bodd
  · simpa [splitInt,packInt,Nat.bit,h] using hn
  · have hp : ¬ n.div2+1 ≤ 0 := by omega
    simpa [splitInt,packInt,Nat.bit,h,hp] using hn

def sadd (a b : Signed) : Signed := (a.1 + b.1, a.2 + b.2)
def smul (a b : Signed) : Signed :=
  (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)
def sneg (a : Signed) : Signed := (a.2,a.1)

theorem sadd_primrec : Primrec₂ sadd := by
  exact (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

theorem smul_primrec : Primrec₂ smul := by
  have aa : Primrec (fun p : Signed × Signed => p.1.1) := Primrec.fst.comp Primrec.fst
  have ab : Primrec (fun p : Signed × Signed => p.1.2) := Primrec.snd.comp Primrec.fst
  have ba : Primrec (fun p : Signed × Signed => p.2.1) := Primrec.fst.comp Primrec.snd
  have bb : Primrec (fun p : Signed × Signed => p.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp aa ba) (Primrec.nat_mul.comp ab bb))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp aa bb) (Primrec.nat_mul.comp ab ba))).to₂

theorem sneg_primrec : Primrec sneg := Primrec.pair Primrec.snd Primrec.fst

theorem realize_sadd (a b : Signed) : realize (sadd a b) = realize a + realize b := by
  simp only [realize,sadd,Nat.cast_add]
  ring

theorem realize_smul (a b : Signed) : realize (smul a b) = realize a * realize b := by
  simp only [realize,smul,Nat.cast_add,Nat.cast_mul]
  ring

theorem realize_sneg (a : Signed) : realize (sneg a) = -realize a := by simp [realize,sneg]

theorem intAdd_primrec : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.ofNat_iff.mpr
  apply Primrec₂.encode_iff.mp
  refine (packInt_primrec.comp
    (sadd_primrec.comp (splitInt_primrec.comp Primrec.fst)
      (splitInt_primrec.comp Primrec.snd))).to₂.of_eq ?_
  intro a b
  rw [packInt_exact, realize_sadd, splitInt_exact, splitInt_exact]

theorem intMul_primrec : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.ofNat_iff.mpr
  apply Primrec₂.encode_iff.mp
  refine (packInt_primrec.comp
    (smul_primrec.comp (splitInt_primrec.comp Primrec.fst)
      (splitInt_primrec.comp Primrec.snd))).to₂.of_eq ?_
  intro a b
  rw [packInt_exact, realize_smul, splitInt_exact, splitInt_exact]

theorem intNeg_primrec : Primrec ((-·) : ℤ → ℤ) := by
  apply Primrec.ofNat_iff.mpr
  apply Primrec.encode_iff.mp
  exact (packInt_primrec.comp (sneg_primrec.comp splitInt_primrec)).of_eq
    fun a => by rw [packInt_exact, realize_sneg, splitInt_exact]

theorem intOfNat_primrec : Primrec Int.ofNat := by
  apply Primrec.encode_iff.mp
  exact Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

theorem natPow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem pow3_primrec : Primrec (fun n : ℕ => (3 : ℤ)^n) := by
  refine (intOfNat_primrec.comp (natPow_primrec.comp (Primrec.const 3) Primrec.id)).of_eq ?_
  intro n
  norm_cast

def sumQ (a b : RatCode) : RatCode :=
  (a.1 * (3:ℤ)^b.2 + b.1 * (3:ℤ)^a.2, a.2+b.2)

theorem sumQ_primrec : Primrec₂ sumQ := by
  have an : Primrec (fun p : RatCode × RatCode => p.1.1) := Primrec.fst.comp Primrec.fst
  have ae : Primrec (fun p : RatCode × RatCode => p.1.2) := Primrec.snd.comp Primrec.fst
  have bn : Primrec (fun p : RatCode × RatCode => p.2.1) := Primrec.fst.comp Primrec.snd
  have be : Primrec (fun p : RatCode × RatCode => p.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.pair
    (intAdd_primrec.comp (intMul_primrec.comp an (pow3_primrec.comp be))
      (intMul_primrec.comp bn (pow3_primrec.comp ae)))
    (Primrec.nat_add.comp ae be)).to₂

def negQ (a : RatCode) : RatCode := (-a.1, a.2)

theorem negQ_primrec : Primrec negQ :=
  Primrec.pair (intNeg_primrec.comp Primrec.fst) Primrec.snd

def eqQ (a b : RatCode) : Bool := decide (a.1 * (3:ℤ)^b.2 = b.1 * (3:ℤ)^a.2)

theorem eqQ_primrec : Primrec₂ eqQ := by
  have an : Primrec (fun p : RatCode × RatCode => p.1.1) := Primrec.fst.comp Primrec.fst
  have ae : Primrec (fun p : RatCode × RatCode => p.1.2) := Primrec.snd.comp Primrec.fst
  have bn : Primrec (fun p : RatCode × RatCode => p.2.1) := Primrec.fst.comp Primrec.snd
  have be : Primrec (fun p : RatCode × RatCode => p.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.eq.decide.comp (intMul_primrec.comp an (pow3_primrec.comp be))
    (intMul_primrec.comp bn (pow3_primrec.comp ae))).to₂

theorem eqQ_exact (a b : RatCode) : eqQ a b = decide (q a = q b) := by
  have ha : (3:ℚ)^a.2 ≠ 0 := by positivity
  have hb : (3:ℚ)^b.2 ≠ 0 := by positivity
  apply Bool.eq_iff_iff.mpr
  simp only [eqQ, decide_eq_true_eq, q, div_eq_div_iff ha hb]
  norm_cast

def positiveQ (a : RatCode) : Bool := decide (0 < a.1)

theorem positiveQ_primrec : Primrec positiveQ := by
  have h : Primrec (fun n : ℕ => (!n.bodd) && decide (0 < n.div2)) :=
    Primrec.and.comp (Primrec.not.comp Primrec.nat_bodd)
      (Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.nat_div2)
  exact (h.comp (Primrec.encode.comp Primrec.fst)).of_eq fun a => by
    obtain ⟨z,m⟩ := a
    cases z with
    | ofNat k =>
      change ((!((Nat.bit false k).bodd)) && decide (0 < (Nat.bit false k).div2)) =
        decide (0 < (k : ℤ))
      simp
    | negSucc k =>
      change ((!((Nat.bit true k).bodd)) && decide (0 < (Nat.bit true k).div2)) =
        decide (0 < Int.negSucc k)
      simp

theorem positiveQ_exact (a : RatCode) : positiveQ a = decide (0 < q a) := by
  apply Bool.eq_iff_iff.mpr
  have h : (0:ℚ) < (3:ℚ)^a.2 := by positivity
  simp [positiveQ,q,div_pos_iff_of_pos_right h]

theorem raw_decode_total (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] (n : ℕ) :
    AFEffectiveScaled.decode α n = ofNat Raw n := by
  unfold AFEffectiveScaled.decode
  rw [show (Encodable.decode n : Option Raw) = some (ofNat Raw n) from decode_eq_ofNat Raw n]
  rfl

def tracePositive (n : ℕ) : Bool := positiveQ (ofNat Raw n).1

theorem tracePositive_primrec : Primrec tracePositive :=
  positiveQ_primrec.comp (Primrec.fst.comp (Primrec.ofNat Raw))

theorem tracePositive_exact (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] (n : ℕ) :
    tracePositive n = decide (0 < traceCode α n) := by
  rw [tracePositive, traceCode, raw_decode_total, positiveQ_exact]

theorem zeroCode_exact (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] :
    zeroCode α = 0 := rfl

theorem unitCode_exact (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] :
    unitCode α = 42 := rfl

end AFScaledScalarCore

#print axioms AFScaledScalarCore.intAdd_primrec
#print axioms AFScaledScalarCore.intMul_primrec
#print axioms AFScaledScalarCore.eqQ_exact
#print axioms AFScaledScalarCore.tracePositive_primrec
#print axioms AFScaledScalarCore.tracePositive_exact
