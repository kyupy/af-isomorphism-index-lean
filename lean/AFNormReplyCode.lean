import AFNormStagePacket

/-! Bounded rational endpoint coding for the actual AF query protocol.
The natural Euclidean algorithm is checked with a primitive-recursive
step bound; canonical encodings agree with Mathlib's Encodable rationals. -/
namespace AFNormReplyCode

open AFNormGridSearch

private def euclid (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.2 = 0 then x else (x.2,x.1 % x.2)

private theorem euclid_primrec : Primrec euclid :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.id
    (Primrec.pair Primrec.snd (Primrec.nat_mod.comp Primrec.fst Primrec.snd))

private theorem euclid_sufficient (t a b : ℕ) (h : b ≤ t) :
    (euclid^[t] (a,b)).1 = Nat.gcd a b := by
  induction t generalizing a b with
  | zero =>
    have hz : b=0 := by omega
    subst b
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    by_cases hz : b=0
    · subst b
      simp only [euclid, ite_true]
      exact ih _ _ (Nat.zero_le _)
    · have hm := Nat.mod_lt a (Nat.pos_of_ne_zero hz)
      simp only [euclid, ite_eq_right hz]
      rw [ih _ _ (by omega), Nat.gcd_comm b (a%b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]

theorem gcd_primrec : Primrec₂ Nat.gcd :=
  (Primrec.fst.comp
    (Primrec.nat_iterate Primrec.snd Primrec.id (euclid_primrec.comp Primrec.snd).to₂)).to₂.of_eq
      fun a b => euclid_sufficient b a b le_rfl

/-- The Mathlib code is the pair of the signed numerator code and the
denominator. Here the numerator is nonnegative, so its signed code is
the corresponding even numeral. -/
def numeratorDenominatorCode (u d : ℕ) : ℕ :=
  if d = 0 then Nat.pair 0 1 else
    let g := Nat.gcd d u
    Nat.pair (2 * (u/g)) (d/g)

theorem numeratorDenominatorCode_primrec : Primrec₂ numeratorDenominatorCode := by
  have hg := gcd_primrec.comp (Primrec.snd : Primrec fun z : ℕ × ℕ => z.2) Primrec.fst
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.const (Nat.pair 0 1))
    (Primrec₂.natPair.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp Primrec.fst hg))
      (Primrec.nat_div.comp Primrec.snd hg))).to₂

private theorem rat_encode (q : ℚ) :
    Encodable.encode q = Nat.pair (Encodable.encode q.num) q.den := rfl

private theorem encode_nat_as_int (n : ℕ) : Encodable.encode (n : ℤ) = 2*n := rfl

/-- This theorem includes denominator zero, which Lean's rational
division maps to zero; actual norm packets never use that branch. -/
theorem numeratorDenominatorCode_exact (u d : ℕ) :
    numeratorDenominatorCode u d = Encodable.encode ((u:ℚ)/d) := by
  by_cases h : d = 0
  · subst d
    simp [numeratorDenominatorCode]
    rfl
  have hRat : (u:ℚ)/d = mkRat (u:ℤ) d := by
    rw [← Rat.divInt_ofNat, ← Rat.intCast_div_eq_divInt]
    simp
  rw [hRat, numeratorDenominatorCode, ite_eq_right h, rat_encode, Rat.num_mkRat, Rat.den_mkRat]
  simp [h, ← Int.natCast_ediv, encode_nat_as_int]

/-- Exact protocol encoding of the pair of rational norm endpoints. -/
def reencode (x : ℕ × ℕ × ℕ) : ℕ :=
  Nat.pair (numeratorDenominatorCode x.1 x.2.2)
    (numeratorDenominatorCode x.2.1 x.2.2)

theorem reencode_primrec : Primrec reencode :=
  Primrec₂.natPair.comp
    (numeratorDenominatorCode_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (numeratorDenominatorCode_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))

theorem reencode_exact (x : ℕ × ℕ × ℕ) :
    reencode x = Encodable.encode (asRationals x) := by
  simp [reencode, numeratorDenominatorCode_exact, asRationals, Encodable.encode_prod_val]

/-- Exact numerical computation of `ceil(u/d)+1`, the block norm's
coarse bound, from the nonnegative first trace moment. -/
def coarseFromFraction (u d : ℕ) : ℕ := (u+d-1)/d + 1

theorem coarseFromFraction_primrec : Primrec₂ coarseFromFraction :=
  (Primrec.succ.comp (Primrec.nat_div.comp
    (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1))
    Primrec.snd)).to₂

theorem coarseFromFraction_exact (u d : ℕ) (hd : 0 < d) :
    coarseFromFraction u d = ⌈(u:ℚ)/d⌉₊ + 1 := by
  have hd' : (0:ℚ)<d := by exact_mod_cast hd
  unfold coarseFromFraction
  congr 1
  apply eq_of_forall_ge_iff
  intro n
  rw [Nat.div_le_iff_le_mul hd, Nat.ceil_le, div_le_iff₀ hd']
  norm_cast
  omega

end AFNormReplyCode

#print axioms AFNormReplyCode.gcd_primrec
#print axioms AFNormReplyCode.numeratorDenominatorCode_exact
#print axioms AFNormReplyCode.reencode_primrec
#print axioms AFNormReplyCode.reencode_exact
#print axioms AFNormReplyCode.coarseFromFraction_primrec
#print axioms AFNormReplyCode.coarseFromFraction_exact
