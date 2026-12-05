import AFActualScalarCodec

/-! Numerical padded point decoder. This module exposes the source index
as data, rather than specializing a typeclass for each source. -/
namespace AFActualUniformPad

open Encodable Denumerable AFRecoveredUniformFamily AFEffectivePadding AFActualScalarCodec
set_option linter.style.haveILetI false

def leftRecode (F : Family) (e n : ℕ) : Option ℕ :=
  bif n.bodd then
    (bif (F.program e).accepts n.div2 then some n else none)
  else (if n.div2 = 0 then some n else none)

theorem leftRecode_primrec (F : Family)
    (h : Primrec₂ fun e n => (F.program e).accepts n) : Primrec₂ (leftRecode F) := by
  have hs : Primrec (fun p : ℕ × ℕ => some p.2) := Primrec.option_some.comp Primrec.snd
  have hd : Primrec (fun p : ℕ × ℕ => p.2.div2) := Primrec.nat_div2.comp Primrec.snd
  exact (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd)
    (Primrec.cond (h.comp Primrec.fst hd) hs (Primrec.const none))
    (Primrec.ite (Primrec.eq.comp hd (Primrec.const 0)) hs (Primrec.const none))).to₂

theorem leftRecode_exact (F : Family) (e n : ℕ) :
    leftRecode F e n = (Encodable.decode (α := Unit ⊕ₗ Input F e) n).map Encodable.encode := by
  have hdec := Encodable.decode_ofEquiv (ofLex : (Unit ⊕ₗ Input F e) ≃ (Unit ⊕ Input F e)) n
  change leftRecode F e n = (@Encodable.decode _ (Encodable.ofEquiv _ ofLex) n).map encode
  rw [hdec, Encodable.decode_sum_val]
  unfold leftRecode Encodable.decodeSum
  cases h : n.bodd
  · have hd : (Encodable.decode (α := Unit) n.div2) =
        if n.div2 = 0 then some () else none := by cases n.div2 <;> rfl
    have hn := Nat.bit_bodd_div2 n
    rw [h] at hn
    simp only [Bool.cond_false, hd]
    split
    · simp_all
      rw [← hn]
      rfl
    · simp_all
  · have hpoint : (Encodable.decode (α := Input F e) n.div2) = parsePoint (F.program e) n.div2 := rfl
    have hn := Nat.bit_bodd_div2 n
    rw [h] at hn
    simp only [Bool.cond_true, hpoint]
    unfold parsePoint
    split
    · simp_all [Encodable.encode_ofEquiv]
      exact hn.symm
    · simp_all

def ordRecode (n : ℕ) : Option ℕ := (Encodable.decode (α := Code) n).map Encodable.encode

theorem ordRecode_primrec : Primrec ordRecode := by
  letI := ordinalPrim
  exact (Primrec.option_map₁ (@Primrec.encode Code _)).comp Primrec.decode

def padRecode (F : Family) (e n : ℕ) : Option ℕ :=
  (leftRecode F e n.unpair.1).bind fun x =>
    (ordRecode n.unpair.2).map fun y => Nat.pair x y

theorem padRecode_primrec (F : Family)
    (h : Primrec₂ fun e n => (F.program e).accepts n) : Primrec₂ (padRecode F) := by
  have h₁ : Primrec (fun p : ℕ × ℕ => p.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have h₂ : Primrec (fun p : ℕ × ℕ => p.2.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hr : Primrec (fun p : ℕ × ℕ => ordRecode p.2.unpair.2) := ordRecode_primrec.comp h₂
  exact (Primrec.option_bind ((leftRecode_primrec F h).comp Primrec.fst h₁)
    (Primrec.option_map (hr.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂

theorem padRecode_exact (F : Family) (e n : ℕ) :
    padRecode F e n = (Encodable.decode (α := Pad F e) n).map Encodable.encode := by
  rw [padRecode,leftRecode_exact,ordRecode]
  change
    ((Encodable.decode (α := Unit ⊕ₗ Input F e) n.unpair.1).map encode).bind _ =
      (@Encodable.decode (Pad F e) (Encodable.ofEquiv _ ofLex) n).map encode
  have hr := Encodable.decode_ofEquiv (ofLex : Pad F e ≃ ((Unit ⊕ₗ Input F e) × Code)) n
  rw [hr, Encodable.decode_prod_val]
  cases Encodable.decode (α := Unit ⊕ₗ Input F e) n.unpair.1 <;>
    cases Encodable.decode (α := Code) n.unpair.2 <;> rfl

def ordLess (a b : ℕ) : Bool :=
  (((Encodable.decode (α := Code) a).bind fun x =>
    (Encodable.decode (α := Code) b).map fun y => decide (x < y))).getD false

theorem ordLess_primrec : Primrec₂ ordLess := by
  letI := ordinalPrim
  have ha : Primrec (fun q : ℕ × ℕ => Encodable.decode (α := Code) q.1) :=
    Primrec.decode.comp Primrec.fst
  have hb : Primrec (fun q : (ℕ × ℕ) × Code => Encodable.decode (α := Code) q.1.2) :=
    Primrec.decode.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.option_getD.comp (Primrec.option_bind ha
    (Primrec.option_map hb (ordinal_lt_prim.decide.comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂) (Primrec.const false)).to₂

def leftLess (F : Family) (e a b : ℕ) : Bool :=
  bif a.bodd then (b.bodd && (F.program e).before a.div2 b.div2) else b.bodd

theorem leftLess_primrec (F : Family)
    (h : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Primrec (fun q : ℕ × ℕ × ℕ => leftLess F q.1 q.2.1 q.2.2) := by
  have ha : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hh := h.comp (Primrec.pair Primrec.fst (Primrec.pair
    (Primrec.nat_div2.comp ha) (Primrec.nat_div2.comp hb)))
  exact Primrec.cond (Primrec.nat_bodd.comp ha)
    (Primrec.and.comp (Primrec.nat_bodd.comp hb) hh) (Primrec.nat_bodd.comp hb)

theorem leftLess_exact (F : Family) (e : ℕ) (a b : Unit ⊕ₗ Input F e) :
    leftLess F e (encode a) (encode b) = true ↔ a < b := by
  rcases a with a | a <;> rcases b with b | b
  · change leftLess F e (Nat.bit false (encode a)) (Nat.bit false (encode b)) = true ↔
      (toLex (.inl a) : Unit ⊕ₗ Input F e) < toLex (.inl b)
    simp [leftLess]
  · change leftLess F e (Nat.bit false (encode a)) (Nat.bit true (encode b)) = true ↔
      (toLex (.inl a) : Unit ⊕ₗ Input F e) < toLex (.inr b)
    simp [leftLess]
  · change leftLess F e (Nat.bit true (encode a)) (Nat.bit false (encode b)) = true ↔
      (toLex (.inr a) : Unit ⊕ₗ Input F e) < toLex (.inl b)
    simp [leftLess]
  · change leftLess F e (Nat.bit true a.index) (Nat.bit true b.index) = true ↔
      (toLex (.inr a) : Unit ⊕ₗ Input F e) < toLex (.inr b)
    simp [leftLess]
    rfl

def before (F : Family) (e a b : ℕ) : Bool :=
  leftLess F e a.unpair.1 b.unpair.1 ||
    (a.unpair.1 == b.unpair.1 && ordLess a.unpair.2 b.unpair.2)

theorem before_primrec (F : Family)
    (h : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Primrec (fun q : ℕ × ℕ × ℕ => before F q.1 q.2.1 q.2.2) := by
  have ha : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)
  have h₁ := Primrec.fst.comp ha
  have h₂ := Primrec.fst.comp hb
  exact Primrec.or.comp ((leftLess_primrec F h).comp (Primrec.pair Primrec.fst (Primrec.pair h₁ h₂)))
    (Primrec.and.comp (Primrec.beq.comp h₁ h₂)
      (ordLess_primrec.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb)))

theorem before_exact (F : Family) (e : ℕ) (a b : Pad F e) :
    before F e (encode a) (encode b) = true ↔ a < b := by
  change (leftLess F e (Nat.pair (encode (ofLex a).1) (encode (ofLex a).2)).unpair.1
    (Nat.pair (encode (ofLex b).1) (encode (ofLex b).2)).unpair.1 ||
    ((Nat.pair (encode (ofLex a).1) (encode (ofLex a).2)).unpair.1 ==
      (Nat.pair (encode (ofLex b).1) (encode (ofLex b).2)).unpair.1 &&
    ordLess (Nat.pair (encode (ofLex a).1) (encode (ofLex a).2)).unpair.2
      (Nat.pair (encode (ofLex b).1) (encode (ofLex b).2)).unpair.2)) = true ↔ _
  simp [leftLess_exact,ordLess, Prod.Lex.lt_iff]

end AFActualUniformPad

#print axioms AFActualUniformPad.padRecode_primrec
#print axioms AFActualUniformPad.padRecode_exact
#print axioms AFActualUniformPad.before_primrec
#print axioms AFActualUniformPad.before_exact
