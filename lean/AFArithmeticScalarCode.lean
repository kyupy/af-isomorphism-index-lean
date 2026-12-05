import AFNormScalarPacket
import AFScaledScalarCore

namespace AFArithmeticScalarCode
open AFNormReplyCode AFNormFractionArithmetic AFScaledScalarCore Encodable Denumerable

def flip (n : ℕ) : ℕ :=
  Nat.pair (encode (-(ofNat ℤ n.unpair.1))) n.unpair.2

theorem flip_primrec : Primrec flip :=
  Primrec₂.natPair.comp
    (Primrec.encode.comp (intNeg_primrec.comp ((Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.unpair))))
    (Primrec.snd.comp Primrec.unpair)

theorem flip_exact (q : ℚ) : flip (encode q) = encode (-q) := by
  change flip (Nat.pair (encode q.num) q.den) =
    Nat.pair (encode (-q).num) (-q).den
  rw [Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num]
  simp only [flip,Nat.unpair_pair,ofNat_encode]

def signed (x : Frac) : ℕ :=
  if x.2.1 ≤ x.1 then numeratorDenominatorCode (x.1-x.2.1) (den x)
  else flip (numeratorDenominatorCode (x.2.1-x.1) (den x))

theorem signed_primrec : Primrec signed := by
  have ha : Primrec (fun x : Frac => x.1) := Primrec.fst
  have hb : Primrec (fun x : Frac => x.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.ite (Primrec.nat_le.comp hb ha)
    (numeratorDenominatorCode_primrec.comp (Primrec.nat_sub.comp ha hb) den_primrec)
    (flip_primrec.comp (numeratorDenominatorCode_primrec.comp (Primrec.nat_sub.comp hb ha) den_primrec))

theorem signed_exact (x : Frac) : signed x = encode (val x) := by
  by_cases h : x.2.1 ≤ x.1
  · simp [signed,h,numeratorDenominatorCode_exact,val,Nat.cast_sub h]
  · have h' : x.1 ≤ x.2.1 := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [signed,ite_eq_right h,numeratorDenominatorCode_exact,flip_exact]
    congr 1
    rw [Nat.cast_sub h',val]
    ring

def reGaussian (x : GFrac) : ℕ := Nat.pair (signed x.1) (signed x.2)

theorem reGaussian_primrec : Primrec reGaussian :=
  Primrec₂.natPair.comp (signed_primrec.comp Primrec.fst) (signed_primrec.comp Primrec.snd)

theorem reGaussian_exact (x : GFrac) : reGaussian x = encode (gval x) := by
  simp [reGaussian,gval,encode_prod_val,signed_exact]

#print axioms reGaussian_exact
end AFArithmeticScalarCode
