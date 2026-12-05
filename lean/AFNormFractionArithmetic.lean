import AFNormReplyCode

/-! Primitive-recursive unreduced signed rational (and Gaussian-rational)
arithmetic with exact interpretation into the existing matrix-entry type.
Triples store positive part, negative part, and denominator; raw zero
denominators are interpreted using 1. -/
namespace AFNormFractionArithmetic

abbrev Frac := ℕ × ℕ × ℕ
abbrev GFrac := Frac × Frac

def den (x : Frac) : ℕ := max 1 x.2.2

def val (x : Frac) : ℚ := ((x.1:ℚ)-x.2.1)/den x

def z : Frac := (0,0,1)

def o : Frac := (1,0,1)

def add (a b : Frac) : Frac :=
  (a.1*den b + b.1*den a,a.2.1*den b+b.2.1*den a,den a*den b)

def neg (a : Frac) : Frac := (a.2.1,a.1,a.2.2)

def sub (a b : Frac) : Frac := add a (neg b)

def mul (a b : Frac) : Frac :=
  (a.1*b.1 + a.2.1*b.2.1,a.1*b.2.1+a.2.1*b.1,den a*den b)

theorem den_pos (x : Frac) : 0 < den x := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem den_primrec : Primrec den :=
  Primrec.nat_max.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)

theorem add_primrec : Primrec₂ add := by
  have hp : Primrec (fun x : Frac × Frac => x.1.1) := Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun x : Frac × Frac => x.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun x : Frac × Frac => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec (fun x : Frac × Frac => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd := den_primrec.comp (Primrec.fst : Primrec fun x : Frac × Frac => x.1)
  have he := den_primrec.comp (Primrec.snd : Primrec fun x : Frac × Frac => x.2)
  exact (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp he) (Primrec.nat_mul.comp hq hd))
    (Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hn he) (Primrec.nat_mul.comp hm hd))
      (Primrec.nat_mul.comp hd he))).to₂

theorem neg_primrec : Primrec neg :=
  Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem sub_primrec : Primrec₂ sub :=
  (add_primrec.comp Primrec.fst (neg_primrec.comp Primrec.snd)).to₂

theorem mul_primrec : Primrec₂ mul := by
  have hp : Primrec (fun x : Frac × Frac => x.1.1) := Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun x : Frac × Frac => x.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun x : Frac × Frac => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec (fun x : Frac × Frac => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd := den_primrec.comp (Primrec.fst : Primrec fun x : Frac × Frac => x.1)
  have he := den_primrec.comp (Primrec.snd : Primrec fun x : Frac × Frac => x.2)
  exact (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hq) (Primrec.nat_mul.comp hn hm))
    (Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hm) (Primrec.nat_mul.comp hn hq))
      (Primrec.nat_mul.comp hd he))).to₂

@[simp] theorem val_z : val z = 0 := by norm_num [val,z,den]

@[simp] theorem val_o : val o = 1 := by norm_num [val,o,den]

@[simp] theorem val_add (a b : Frac) : val (add a b) = val a + val b := by
  have h : 1 ≤ den a * den b := Nat.mul_pos (den_pos a) (den_pos b)
  have ha : (den a:ℚ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b:ℚ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  have hden : den (add a b) = den a * den b := max_eq_right h
  unfold val
  rw [hden]
  simp only [add, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

@[simp] theorem val_neg (a : Frac) : val (neg a) = -val a := by
  simp only [val,neg,den]
  ring

@[simp] theorem val_sub (a b : Frac) : val (sub a b) = val a - val b := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (a b : Frac) : val (mul a b) = val a * val b := by
  have h : 1 ≤ den a * den b := Nat.mul_pos (den_pos a) (den_pos b)
  have ha : (den a:ℚ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b:ℚ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  have hden : den (mul a b) = den a * den b := max_eq_right h
  unfold val
  rw [hden]
  simp only [mul, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

def nonnegNum (x : Frac) : ℕ := x.1-x.2.1

theorem nonnegNum_primrec : Primrec nonnegNum :=
  Primrec.nat_sub.comp Primrec.fst (Primrec.fst.comp Primrec.snd)

theorem nonnegNum_exact (x : Frac) (h : 0 ≤ val x) :
    (nonnegNum x : ℚ) / den x = val x := by
  have hd : (0:ℚ) < den x := by exact_mod_cast den_pos x
  have hx : (x.2.1:ℚ) ≤ (x.1:ℚ) := by
    apply sub_nonneg.mp
    unfold val at h
    exact by simpa only [zero_mul] using (le_div_iff₀ hd).mp h
  have hx' : x.2.1 ≤ x.1 := by exact_mod_cast hx
  rw [nonnegNum,Nat.cast_sub hx',val]

def gz : GFrac := (z,z)

def go : GFrac := (o,z)

def gadd (a b : GFrac) : GFrac := (add a.1 b.1,add a.2 b.2)

def gstar (a : GFrac) : GFrac := (a.1,neg a.2)

def gmul (a b : GFrac) : GFrac :=
  (sub (mul a.1 b.1) (mul a.2 b.2), add (mul a.1 b.2) (mul a.2 b.1))

def gval (a : GFrac) : AFDenseStageCode.QI := (val a.1,val a.2)

@[simp] theorem gval_gz : gval gz = 0 := by simp [gval,gz]

@[simp] theorem gval_go : gval go = (1,0) := by simp [gval,go]

@[simp] theorem gval_add (a b : GFrac) : gval (gadd a b) = gval a + gval b := by simp [gval,gadd]

@[simp] theorem gval_star (a : GFrac) : gval (gstar a) = AFDenseStageCode.qstar (gval a) := by
  simp [gval,gstar,AFDenseStageCode.qstar]

@[simp] theorem gval_mul (a b : GFrac) :
    gval (gmul a b) = AFDenseStageCode.qmul (gval a) (gval b) := by
  simp [gval,gmul,AFDenseStageCode.qmul]

theorem gadd_primrec : Primrec₂ gadd :=
  (Primrec.pair (add_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (add_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

theorem gstar_primrec : Primrec gstar :=
  Primrec.pair Primrec.fst (neg_primrec.comp Primrec.snd)

theorem gmul_primrec : Primrec₂ gmul := by
  have ha : Primrec (fun x : GFrac × GFrac => x.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun x : GFrac × GFrac => x.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun x : GFrac × GFrac => x.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun x : GFrac × GFrac => x.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.pair
    (sub_primrec.comp (mul_primrec.comp ha hc) (mul_primrec.comp hb hd))
    (add_primrec.comp (mul_primrec.comp ha hd) (mul_primrec.comp hb hc))).to₂

end AFNormFractionArithmetic

#print axioms AFNormFractionArithmetic.mul_primrec
#print axioms AFNormFractionArithmetic.gval_mul
#print axioms AFNormFractionArithmetic.gmul_primrec
#print axioms AFNormFractionArithmetic.nonnegNum_exact
