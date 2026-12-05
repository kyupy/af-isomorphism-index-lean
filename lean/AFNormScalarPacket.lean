import AFNormFractionArithmetic

/-! Extract unreduced Gaussian fractions directly from valid canonical
`Encodable` scalar numerals. Validation of a raw word is deliberately
separate; this parser agrees exactly whenever the numeral is valid. -/
namespace AFNormScalarPacket

open AFNormFractionArithmetic

def rawRat (q : ℕ) : Frac :=
  let (u,d) := Nat.unpair q
  bif u.bodd then (0,u.div2+1,d) else (u.div2,0,d)

theorem rawRat_primrec : Primrec rawRat := by
  have hu := Primrec.fst.comp Primrec.unpair
  have hd := Primrec.snd.comp Primrec.unpair
  have hh := Primrec.nat_div2.comp hu
  refine (Primrec.cond (Primrec.nat_bodd.comp hu)
    (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.succ.comp hh) hd))
    (Primrec.pair hh (Primrec.pair (Primrec.const 0) hd))).of_eq ?_
  intro q
  unfold rawRat
  rcases q.unpair with ⟨_,_⟩
  rfl

theorem rawRat_exact (q : ℚ) : val (rawRat (Encodable.encode q)) = q := by
  have hc : Encodable.encode q = Nat.pair (Encodable.encode q.num) q.den := rfl
  have hd : 1 ≤ q.den := q.den_pos
  calc
    val (rawRat (Encodable.encode q)) = (q.num : ℚ) / q.den := by
      rw [hc]
      cases hn : q.num with
      | ofNat n =>
        have h : Encodable.encode (Int.ofNat n) = Nat.bit false n := rfl
        rw [h]
        simp [rawRat,val,den,max_eq_right hd]
      | negSucc n =>
        have h : Encodable.encode (Int.negSucc n) = Nat.bit true n := rfl
        rw [h]
        simp [rawRat,val,den,max_eq_right hd,Int.cast_negSucc]
    _ = q := by
      rw [← Int.cast_natCast q.den,Rat.intCast_div_eq_divInt,Rat.num_divInt_den]

def rawGaussian (q : ℕ) : GFrac := (rawRat q.unpair.1,rawRat q.unpair.2)

theorem rawGaussian_primrec : Primrec rawGaussian :=
  Primrec.pair (rawRat_primrec.comp (Primrec.fst.comp Primrec.unpair))
    (rawRat_primrec.comp (Primrec.snd.comp Primrec.unpair))

theorem rawGaussian_exact (q : AFDenseStageCode.QI) :
    gval (rawGaussian (Encodable.encode q)) = q := by
  rcases q with ⟨x,y⟩
  simp [gval,rawGaussian,Encodable.encode_prod_val,rawRat_exact]

end AFNormScalarPacket

#print axioms AFNormScalarPacket.rawGaussian_primrec
#print axioms AFNormScalarPacket.rawGaussian_exact
