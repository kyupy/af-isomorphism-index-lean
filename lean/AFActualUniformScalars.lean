import AFActualUniformPad
import AFScaledTreeEquality
import AFPrimeLabelIndex

/-! Uniform actual generators and scaled operations, parameterized only
by the already established source-order membership and comparison. -/
namespace AFActualUniformScalars

open Encodable Denumerable AFRecoveredUniformFamily AFEffectiveScaled AFActualUniformPad
open AFTreeSupport AFEffectiveTree

def recodeList (G : ℕ → ℕ → Option ℕ) (e n : ℕ) : Option (List ℕ) :=
  (ofNat (List ℕ) n).foldr (fun a tail => (G e a).bind fun x => tail.map (List.cons x)) (some [])

theorem recodeList_primrec {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec₂ (recodeList G) := by
  let A := ℕ × ℕ
  let B := ℕ × Option (List ℕ)
  have h₁ : Primrec (fun p : A × B => G p.1.1 p.2.1) :=
    hG.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h₂ : Primrec (fun q : (A × B) × ℕ => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_foldr ((Primrec.ofNat (List ℕ)).comp Primrec.snd) (Primrec.const (some []))
    (Primrec.option_bind h₁
      (Primrec.option_map h₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).to₂

theorem recodeList_exact {α : Type*} [Encodable α] (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := α) n).map Encodable.encode) (n : ℕ) :
    recodeList G e n = (Encodable.decode (α := List α) n).map (List.map Encodable.encode) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 : ofNat (List ℕ) 0 = [] := ofNat_of_decode decode_list_zero
      simp [recodeList, h0]
    | succ n =>
      have ht := ih n.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le n))
      have hc : ofNat (List ℕ) n.succ = n.unpair.1 :: ofNat (List ℕ) n.unpair.2 :=
        ofNat_of_decode (by simp)
      unfold recodeList
      rw [hc,List.foldr_cons]
      change (G e n.unpair.1).bind (fun x => (recodeList G e n.unpair.2).map (List.cons x)) = _
      rw [hG, ht, decode_list_succ]
      cases Encodable.decode (α := α) n.unpair.1 <;>
        cases Encodable.decode (α := List α) n.unpair.2 <;> rfl

def desc (F : Family) (e : ℕ) (l : List ℕ) : Bool :=
  l.rec true (fun a tail ih => tail.all (fun b => before F e b a) && ih)

theorem desc_primrec (F : Family)
    (h : Primrec (fun q : ℕ × ℕ × ℕ => before F q.1 q.2.1 q.2.2)) :
    Primrec₂ (desc F) := by
  let A := ℕ × List ℕ
  let B := ℕ × List ℕ × Bool
  have h₁ : Primrec (fun q : (A × B) × ℕ => before F q.1.1.1 q.2 q.1.2.1) :=
    h.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  have h₂ : Primrec (fun q : A × B =>
      q.2.2.1.all (fun b => before F q.1.1 b q.2.1)) :=
    Primrec.list_all (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) h₁.to₂
  exact (Primrec.list_rec Primrec.snd (Primrec.const true)
    (Primrec.and.comp h₂ (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂).to₂

theorem desc_exact (F : Family) (e : ℕ) (l : List (Pad F e)) :
    desc F e (l.map encode) = true ↔ l.Pairwise (fun a b => b < a) := by
  induction l with
  | nil => simp [desc]
  | cons a l ih =>
    change ((l.map encode).all (fun b => before F e b (encode a)) &&
      desc F e (l.map encode)) = true ↔ (a :: l).Pairwise (fun a b => b < a)
    simp [before_exact,List.pairwise_cons, ih]

private theorem encode_listNumerals {α : Type*} [Encodable α] (l : List α) :
    encode (l.map encode) = encode l := by induction l <;> simp [*]

def nodeRecode (F : Family) (e n : ℕ) : Option ℕ :=
  (recodeList (padRecode F) e n).bind fun l => bif desc F e l then some (encode l) else none

theorem nodeRecode_primrec (F : Family)
    (hM : Primrec₂ fun e n => (F.program e).accepts n)
    (hL : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Primrec₂ (nodeRecode F) :=
  (Primrec.option_bind (recodeList_primrec (padRecode_primrec F hM))
    (Primrec.cond ((desc_primrec F (before_primrec F hL)).comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd) (Primrec.option_some.comp (Primrec.encode.comp Primrec.snd))
      (Primrec.const none)).to₂).to₂

theorem nodeRecode_exact (F : Family) (e n : ℕ) :
    nodeRecode F e n = (Encodable.decode (α := Node (Pad F e)) n).map Encodable.encode := by
  rw [nodeRecode, recodeList_exact (padRecode F) e (padRecode_exact F e)]
  change ((Encodable.decode (α := List (Pad F e)) n).map (List.map encode)).bind _ =
    (Encodable.decodeSubtype (P := fun l : List (Pad F e) => l.Pairwise (fun a b => b < a)) n).map encode
  unfold Encodable.decodeSubtype
  cases h : Encodable.decode (α := List (Pad F e)) n with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.bind_some, Bool.cond_eq_ite, desc_exact, encode_listNumerals]
    split <;> rfl

def generatorRecode (F : Family) (e n : ℕ) : Option ℕ :=
  let c := n.div2.unpair.1
  let k := n.div2.unpair.2
  (nodeRecode F e c).bind fun d =>
    bif n.bodd && (d == 0) then none else some (Nat.bit n.bodd (Nat.pair d k))

theorem generatorRecode_primrec (F : Family)
    (hM : Primrec₂ fun e n => (F.program e).accepts n)
    (hL : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Primrec₂ (generatorRecode F) := by
  let A := ℕ × ℕ
  have hd : Primrec (fun p : A => p.2.div2.unpair) :=
    Primrec.unpair.comp (Primrec.nat_div2.comp Primrec.snd)
  have ho : Primrec (fun p : A × ℕ => p.1.2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.snd.comp Primrec.fst)
  have hbit : Primrec₂ Nat.bit := by
    exact (Primrec.cond Primrec.fst
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂.of_eq
      (fun b n => by cases b <;> rfl)
  exact (Primrec.option_bind ((nodeRecode_primrec F hM hL).comp Primrec.fst (Primrec.fst.comp hd))
    (Primrec.cond (Primrec.and.comp ho (Primrec.beq.comp Primrec.snd (Primrec.const 0)))
      (Primrec.const none) (Primrec.option_some.comp (hbit.comp ho
        (Primrec₂.natPair.comp Primrec.snd (Primrec.snd.comp (hd.comp Primrec.fst)))))).to₂).to₂

theorem generatorRecode_exact (F : Family) (e n : ℕ) :
    generatorRecode F e n = AFActualScalarCodec.genRecode F e n := by
  have h := Nat.bit_bodd_div2 n
  rw [← h]
  cases hb : n.bodd <;>
    simp only [generatorRecode,AFActualScalarCodec.genRecode,Nat.div2_bit,Nat.bodd_bit,decode_sum_val,
      decodeSum,decode_prod_val,nodeRecode_exact,decode_nat,Option.map_some]
  · cases Encodable.decode (α := Node (Pad F e)) n.div2.unpair.1 <;> rfl
  · have hD : (Encodable.decode (α := Nonroot (Pad F e)) n.div2.unpair.1) =
        (Encodable.decode (α := Node (Pad F e)) n.div2.unpair.1).bind fun v =>
          if hv : 0 < level v then some ⟨v,hv⟩ else none := rfl
    rw [hD]
    cases Encodable.decode (α := Node (Pad F e)) n.div2.unpair.1 with
    | none => rfl
    | some v =>
      have hv : encode v = 0 ↔ level v = 0 := by
        change encode v.val = encode ([] : List (Pad F e)) ↔ v.val.length = 0
        rw [encode_inj]
        exact List.length_eq_zero_iff.symm
      by_cases hz : 0 < level v
      · have hh : ¬ encode v = 0 := fun h' => Nat.ne_of_gt hz (hv.mp h')
        simp [hz,hh]
        rfl
      · have hh : encode v = 0 := hv.mpr (by omega)
        simp [hz, hh]

theorem add_primrec (F : Family)
    (hM : Primrec₂ fun e n => (F.program e).accepts n)
    (hL : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Primrec (fun q : ℕ × ℕ × ℕ => addCode (Pad F q.1) q.2.1 q.2.2) :=
  (AFScaledWordCode.add_primrec (generatorRecode_primrec F hM hL)).of_eq fun q =>
    AFScaledWordCode.add_exact (α := Pad F q.1) _ q.1 (generatorRecode_exact F q.1) _ _

theorem neg_primrec (F : Family)
    (hM : Primrec₂ fun e n => (F.program e).accepts n)
    (hL : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Primrec₂ (fun e n => negCode (Pad F e) n) :=
  (AFScaledWordCode.neg_primrec (generatorRecode_primrec F hM hL)).of_eq fun e n =>
    AFScaledWordCode.neg_exact (α := Pad F e) _ e (generatorRecode_exact F e) n

theorem equal_primrec (F : Family)
    (hM : Primrec₂ fun e n => (F.program e).accepts n)
    (hL : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Primrec (fun q : ℕ × ℕ × ℕ => eqCode (Pad F q.1) labels q.2.1 q.2.2) :=
  (AFScaledWordCode.equal_primrec (AFScaledTreeEquality.evalEq_primrec AFPrimeLabelIndex.primeLabels_primrec
    (generatorRecode_primrec F hM hL))).of_eq fun q =>
      AFScaledWordCode.equal_exact (α := Pad F q.1) labels _ q.1
        (AFScaledTreeEquality.evalEq_exact labels (fun i => (primeLabels_isPrime i).pos)
          _ q.1 (generatorRecode_exact F q.1)) _ _

end AFActualUniformScalars

#print axioms AFActualUniformScalars.generatorRecode_primrec
#print axioms AFActualUniformScalars.generatorRecode_exact
#print axioms AFActualUniformScalars.add_primrec
#print axioms AFActualUniformScalars.neg_primrec
#print axioms AFActualUniformScalars.equal_primrec
