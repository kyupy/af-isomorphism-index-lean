import AFScaledScalarCore
import Mathlib.Logic.Equiv.List

/-! Decode dependent tree-word numerals by a numerical presentation of
the exact generator decoder. Invalid entries invalidate the whole word,
matching the existing Encodable fallback. The top-level scaled group
arithmetic is otherwise uniform. -/
namespace AFScaledWordCode

open AFEffectiveScaled AFEffectiveTree AFScaledScalarCore Encodable Denumerable

abbrev RawWord := List (ℤ × ℕ)

def eraseWord {α : Type*} [Preorder α] [DecidableLT α] [Encodable α] (w : Word α) : RawWord :=
  w.map fun a => (a.1, encode a.2)

theorem encode_eraseWord {α : Type*} [Preorder α] [DecidableLT α] [Encodable α] (w : Word α) :
    encode (eraseWord w) = encode w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Nat.succ (Nat.pair (encode (a.1, encode a.2)) (encode (eraseWord w))) =
      Nat.succ (Nat.pair (encode a) (encode w))
    rw [ih]
    rcases a with ⟨x,y⟩
    rfl

def recodeHead (G : ℕ → ℕ → Option ℕ) (e : ℕ) (a : ℤ × ℕ)
    (tail : Option RawWord) : Option RawWord :=
  (G e a.2).bind fun k => tail.map fun u => (a.1,k) :: u

def decodeRawWord (G : ℕ → ℕ → Option ℕ) (e n : ℕ) : Option RawWord :=
  (ofNat RawWord n).foldr (fun a ih => recodeHead G e a ih) (some [])

theorem decodeRawWord_primrec {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec₂ (decodeRawWord G) := by
  let A := ℕ × ℕ
  let B := (ℤ × ℕ) × Option RawWord
  have h₁ : Primrec (fun p : A × B => G p.1.1 p.2.1.2) :=
    hG.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have h₂ : Primrec (fun q : (A × B) × ℕ => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have h₃ : Primrec (fun q : ((A × B) × ℕ) × RawWord =>
      (q.1.1.2.1.1, q.1.2) :: q.2) :=
    Primrec.list_cons.comp
      (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hStep : Primrec (fun p : A × B => recodeHead G p.1.1 p.2.1 p.2.2) :=
    Primrec.option_bind h₁ (Primrec.option_map h₂ h₃.to₂).to₂
  exact (Primrec.list_foldr ((Primrec.ofNat RawWord).comp Primrec.snd)
    (Primrec.const (some [])) hStep.to₂).to₂

private theorem ofNat_cons (n : ℕ) :
    ofNat RawWord n.succ = ofNat (ℤ × ℕ) n.unpair.1 :: ofNat RawWord n.unpair.2 := by
  apply ofNat_of_decode
  simp

/-- Applies to arbitrary order encodings: the numerical primitive must
model the decoder, not merely accept canonical names. -/
theorem decodeRawWord_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := Generator α) n).map Encodable.encode) (n : ℕ) :
    decodeRawWord G e n = (Encodable.decode (α := Word α) n).map eraseWord := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 : ofNat RawWord 0 = [] := ofNat_of_decode (decode_list_zero)
      simp [decodeRawWord, h0, eraseWord]
    | succ n =>
      have ht := ih n.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le n))
      rw [decodeRawWord, ofNat_cons, List.foldr_cons]
      rw [show List.foldr (fun a ih => recodeHead G e a ih) (some []) (ofNat RawWord n.unpair.2) =
        decodeRawWord G e n.unpair.2 by rfl, ht]
      rw [decode_list_succ, Encodable.decode_prod_val, prod_ofNat_val]
      simp only [recodeHead, ofNat_nat, hG, decode_eq_ofNat ℤ]
      cases (Encodable.decode (α := Generator α) n.unpair.1.unpair.2) <;>
        cases (Encodable.decode (α := Word α) n.unpair.2) <;> rfl

def wordOrEmpty (G : ℕ → ℕ → Option ℕ) (e n : ℕ) : RawWord :=
  (decodeRawWord G e n).getD []

theorem wordOrEmpty_primrec {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec₂ (wordOrEmpty G) :=
  (Primrec.option_getD.comp (decodeRawWord_primrec hG) (Primrec.const [])).to₂

theorem wordOrEmpty_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := Generator α) n).map Encodable.encode) (n : ℕ) :
    wordOrEmpty G e n = eraseWord (enumerateWord (α := α) n) := by
  rw [wordOrEmpty, decodeRawWord_exact G e hG, enumerateWord]
  cases Encodable.decode (α := Word α) n <;> rfl

def indexAdd (G : ℕ → ℕ → Option ℕ) (e n m : ℕ) : ℕ :=
  encode (wordOrEmpty G e n ++ wordOrEmpty G e m)

theorem indexAdd_primrec {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec (fun q : ℕ × ℕ × ℕ => indexAdd G q.1 q.2.1 q.2.2) :=
  Primrec.encode.comp (Primrec.list_append.comp
    ((wordOrEmpty_primrec hG).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    ((wordOrEmpty_primrec hG).comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

def indexNeg (G : ℕ → ℕ → Option ℕ) (e n : ℕ) : ℕ :=
  encode ((wordOrEmpty G e n).map fun a => (-a.1,a.2))

theorem indexNeg_primrec {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec₂ (indexNeg G) :=
  (Primrec.encode.comp (Primrec.list_map (wordOrEmpty_primrec hG)
    (Primrec.pair (intNeg_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂)).to₂

theorem indexAdd_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := Generator α) n).map Encodable.encode)
    (n m : ℕ) : indexAdd G e n m = AFEffectiveTree.indexAdd α n m := by
  rw [indexAdd, wordOrEmpty_exact G e hG n, wordOrEmpty_exact G e hG m,
    AFEffectiveTree.indexAdd, ← encode_eraseWord]
  simp [eraseWord]

theorem indexNeg_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := Generator α) n).map Encodable.encode)
    (n : ℕ) : indexNeg G e n = AFEffectiveTree.indexNegate α n := by
  rw [indexNeg, wordOrEmpty_exact G e hG n, AFEffectiveTree.indexNegate, ← encode_eraseWord]
  simp [eraseWord, negate, List.map_map, Function.comp_def]

def add (G : ℕ → ℕ → Option ℕ) (e n m : ℕ) : ℕ :=
  let x := ofNat Raw n
  let y := ofNat Raw m
  encode (sumQ x.1 y.1, indexAdd G e x.2 y.2)

theorem add_primrec {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec (fun q : ℕ × ℕ × ℕ => add G q.1 q.2.1 q.2.2) := by
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => ofNat Raw p.2.1) :=
    (Primrec.ofNat Raw).comp (Primrec.fst.comp Primrec.snd)
  have hy : Primrec (fun p : ℕ × ℕ × ℕ => ofNat Raw p.2.2) :=
    (Primrec.ofNat Raw).comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.encode.comp (Primrec.pair
    (sumQ_primrec.comp (Primrec.fst.comp hx) (Primrec.fst.comp hy))
    ((indexAdd_primrec hG).comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.snd.comp hx) (Primrec.snd.comp hy)))))

def neg (G : ℕ → ℕ → Option ℕ) (e n : ℕ) : ℕ :=
  let x := ofNat Raw n
  encode (negQ x.1, indexNeg G e x.2)

theorem neg_primrec {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec₂ (neg G) := by
  have hx : Primrec (fun p : ℕ × ℕ => ofNat Raw p.2) := (Primrec.ofNat Raw).comp Primrec.snd
  exact (Primrec.encode.comp (Primrec.pair
    (negQ_primrec.comp (Primrec.fst.comp hx))
    ((indexNeg_primrec hG).comp Primrec.fst (Primrec.snd.comp hx)))).to₂

theorem add_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := Generator α) n).map Encodable.encode)
    (n m : ℕ) : add G e n m = addCode α n m := by
  simp only [add, addCode, raw_decode_total, rawAdd, sumQ, indexAdd_exact G e hG]

theorem neg_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := Generator α) n).map Encodable.encode)
    (n : ℕ) : neg G e n = negCode α n := by
  simp only [neg, negCode, raw_decode_total, rawNeg, negQ, indexNeg_exact G e hG]

/-- Trace equality is a comparison of cross products. Group equality
also needs a comparison of the independently coded tree-coordinate words. -/
def equal (E : ℕ → ℕ → ℕ → Bool) (e n m : ℕ) : Bool :=
  let x := ofNat Raw n
  let y := ofNat Raw m
  eqQ x.1 y.1 && E e x.2 y.2

theorem equal_primrec {E : ℕ → ℕ → ℕ → Bool}
    (hE : Primrec (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2)) :
    Primrec (fun p : ℕ × ℕ × ℕ => equal E p.1 p.2.1 p.2.2) := by
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => ofNat Raw p.2.1) :=
    (Primrec.ofNat Raw).comp (Primrec.fst.comp Primrec.snd)
  have hy : Primrec (fun p : ℕ × ℕ × ℕ => ofNat Raw p.2.2) :=
    (Primrec.ofNat Raw).comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.and.comp (eqQ_primrec.comp (Primrec.fst.comp hx) (Primrec.fst.comp hy))
    (hE.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp hx) (Primrec.snd.comp hy))))

theorem equal_exact {α : Type*} [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
    (p : ℕ → ℕ) (E : ℕ → ℕ → ℕ → Bool) (e : ℕ)
    (hE : ∀ n m, E e n m = equalIndices (α := α) p n m) (n m : ℕ) :
    equal E e n m = eqCode α p n m := by
  simp only [equal, eqCode, traceCode, raw_decode_total, eqQ_exact, hE]

end AFScaledWordCode

#print axioms AFScaledWordCode.decodeRawWord_primrec
#print axioms AFScaledWordCode.decodeRawWord_exact
#print axioms AFScaledWordCode.add_primrec
#print axioms AFScaledWordCode.neg_primrec
#print axioms AFScaledWordCode.add_exact
#print axioms AFScaledWordCode.neg_exact

#print axioms AFScaledWordCode.equal_primrec
#print axioms AFScaledWordCode.equal_exact
