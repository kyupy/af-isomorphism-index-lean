import AFSyntheticKBOrder
import Mathlib.Computability.PartrecCode

/-! Exact numerical indexing of uniformly computable tree families.
Comparator effectiveness is proved for the existing Kleene–Brouwer
implementation and the existing canonical natural list names. -/
namespace AFTreeOrderIndex

open Encodable Denumerable
open AFKleeneBrouwer

abbrev Code := Nat.Partrec.Code
private abbrev Acc := List ℕ × Option Bool

/-- Keep the result once the first mismatch (or the end of the right
word) is reached. Otherwise consume one right coordinate. -/
private def advance (p : Acc × ℕ) : Acc :=
  Option.casesOn p.1.2
    (List.casesOn p.1.1 ([], some true) fun b t =>
      (t, if p.2 = b then none else some (decide (p.2 < b))))
    fun _ => p.1

private theorem advance_primrec : Primrec advance := by
  have ha : Primrec (fun p : (Acc × ℕ) × (ℕ × List ℕ) => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun p : (Acc × ℕ) × (ℕ × List ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : (Acc × ℕ) × (ℕ × List ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have htest : Primrec (fun p : (Acc × ℕ) × (ℕ × List ℕ) =>
      (p.2.2, if p.1.2 = p.2.1 then none else some (decide (p.1.2 < p.2.1)))) :=
    Primrec.pair ht (Primrec.ite (Primrec.eq.comp ha hb) (Primrec.const none)
      (Primrec.option_some.comp ((Primrec.nat_lt.comp ha hb).decide)))
  have hunset : Primrec (fun p : Acc × ℕ => List.casesOn (motive := fun _ => Acc) p.1.1 ([], some true)
      fun b t => (t, if p.2 = b then none else some (decide (p.2 < b)))) :=
    Primrec.list_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const ([], some true))
      htest.to₂
  exact Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) hunset
    (Primrec.fst.comp Primrec.fst).to₂

private def foldBefore (s t : List ℕ) : Bool :=
  (s.foldl (fun a b => advance (a,b)) (t,none)).2.getD false

private theorem foldl_settled (s t : List ℕ) (b : Bool) :
    s.foldl (fun a n => advance (a,n)) (t,some b) = (t,some b) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    exact ih

private theorem foldBefore_eq (s t : List ℕ) : foldBefore s t = AFKleeneBrouwer.before s t := by
  induction s generalizing t with
  | nil => rfl
  | cons a s ih =>
    cases t with
    | nil =>
        change (s.foldl (fun a n => advance (a,n)) ([],some true)).2.getD false = true
        rw [foldl_settled]
        rfl
    | cons b t =>
        by_cases h : a = b
        · subst b
          simpa [foldBefore, advance, AFKleeneBrouwer.before] using ih t
        · change (s.foldl (fun a n => advance (a,n))
            (t, if a = b then none else some (decide (a < b)))).2.getD false = _
          simp [h, foldl_settled, AFKleeneBrouwer.before]

/-- The exact existing list comparator is primitive recursive. -/
theorem list_before_primrec : Primrec₂ AFKleeneBrouwer.before := by
  have hf : Primrec (fun p : List ℕ × List ℕ =>
      p.1.foldl (fun a b => advance (a,b)) (p.2,none)) :=
    Primrec.list_foldl Primrec.fst (Primrec.pair Primrec.snd (Primrec.const none))
      (advance_primrec.comp Primrec.snd).to₂
  have hg : Primrec fun p : List ℕ × List ℕ => foldBefore p.1 p.2 :=
    Primrec.option_getD.comp (Primrec.snd.comp hf) (Primrec.const false)
  exact hg.to₂.of_eq foldBefore_eq

theorem decodeWord_primrec : Primrec AFSyntheticKBOrder.decodeWord := Primrec.decode₂

theorem leftCode_primrec : Primrec AFSynchronizedTrees.leftCode :=
  Primrec.list_map Primrec.id ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).to₂

theorem rightCode_primrec : Primrec AFSynchronizedTrees.rightCode :=
  Primrec.list_map Primrec.id ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd).to₂

/-- Uniform computation of the actual synchronized membership on typed words. -/
theorem sync_computable (F : ℕ → Tree) (K : Tree)
    (hF : Computable₂ fun i s => (F i).accepts s) (hK : Computable K.accepts) :
    Computable₂ fun i s => (AFSyntheticKBOrder.syntheticTree (F i) K).accepts s := by
  exact (Primrec.and.to_comp.comp
    (hF.comp Computable.fst (leftCode_primrec.to_comp.comp Computable.snd))
    (hK.comp (rightCode_primrec.to_comp.comp Computable.snd))).to₂

theorem raw_accepts_computable (F : ℕ → Tree)
    (hF : Computable₂ fun i s => (F i).accepts s) :
    Computable₂ fun i n => (AFSyntheticKBOrder.codeTree (F i)).accepts n := by
  refine (Computable.option_casesOn (decodeWord_primrec.to_comp.comp Computable.snd)
    (Computable.const false)
    (hF.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂.of_eq ?_
  rintro ⟨i,n⟩
  cases h : AFSyntheticKBOrder.decodeWord n <;> simp [AFSyntheticKBOrder.codeTree, h]

/-- The raw comparator is uniformly computable in the tree parameter
because it is the same primitive-recursive comparator for every tree. -/
theorem raw_before_primrec (T : Tree) :
    Primrec₂ (AFSyntheticKBOrder.codeTree T).before := by
  have hd₁ : Primrec fun p : ℕ × ℕ => AFSyntheticKBOrder.decodeWord p.1 :=
    decodeWord_primrec.comp Primrec.fst
  have hd₂ : Primrec fun p : (ℕ × ℕ) × List ℕ => AFSyntheticKBOrder.decodeWord p.1.2 :=
    decodeWord_primrec.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec fun p : (ℕ × ℕ) × List ℕ =>
      Option.casesOn (motive := fun _ => Bool) (AFSyntheticKBOrder.decodeWord p.1.2) false
        (AFKleeneBrouwer.before p.2) :=
    Primrec.option_casesOn hd₂ (Primrec.const false)
      (list_before_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.option_casesOn hd₁ (Primrec.const false) hr.to₂).to₂.of_eq ?_
  intro a b
  cases ha : AFSyntheticKBOrder.decodeWord a <;> cases hb : AFSyntheticKBOrder.decodeWord b <;>
    simp [AFSyntheticKBOrder.codeTree, ha, hb]

/-- The raw order interface compares only well-named lists. Whether those
lists are accepted is tested by the separate membership query. -/
theorem raw_before_of_bad_name (T : Tree) (a b : ℕ)
    (h : AFSyntheticKBOrder.decodeWord a = none ∨
      AFSyntheticKBOrder.decodeWord b = none) :
    (AFSyntheticKBOrder.codeTree T).before a b = false := by
  rcases h with h | h
  · simp [AFSyntheticKBOrder.codeTree, h]
  · cases ha : AFSyntheticKBOrder.decodeWord a <;> simp [AFSyntheticKBOrder.codeTree, ha, h]

def bit (b : Bool) : ℕ := bif b then 1 else 0

def memberQuery (n : ℕ) : ℕ := Nat.pair 0 n

def beforeQuery (a b : ℕ) : ℕ := Nat.pair 1 (Nat.pair a b)

/-- The total numeric interface, with 0 returned for unsupported tags. -/
def response (F : ℕ → Tree) (p : ℕ × ℕ) : ℕ :=
  let (k,q) := p.2.unpair
  if k = 0 then bit ((AFSyntheticKBOrder.codeTree (F p.1)).accepts q)
  else if k = 1 then bit ((AFSyntheticKBOrder.codeTree (F p.1)).before q.unpair.1 q.unpair.2)
  else 0

private theorem bit_primrec : Primrec bit :=
  Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)

theorem response_computable (F : ℕ → Tree)
    (hF : Computable₂ fun i s => (F i).accepts s) : Computable (response F) := by
  have htag : Primrec (fun p : ℕ × ℕ => p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hq : Primrec (fun p : ℕ × ℕ => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hmem : Computable (fun p : ℕ × ℕ =>
      bit ((AFSyntheticKBOrder.codeTree (F p.1)).accepts p.2.unpair.2)) :=
    bit_primrec.to_comp.comp ((raw_accepts_computable F hF).comp Computable.fst hq.to_comp)
  have hbefore : Computable (fun p : ℕ × ℕ =>
      bit ((AFSyntheticKBOrder.codeTree (F p.1)).before
        p.2.unpair.2.unpair.1 p.2.unpair.2.unpair.2)) := by
    have hp := Primrec.unpair.comp hq
    refine ((bit_primrec.comp ((raw_before_primrec (F 0)).comp
      (Primrec.fst.comp hp) (Primrec.snd.comp hp))).to_comp).of_eq ?_
    intro p
    rfl
  have ht₀ : Computable (fun p : ℕ × ℕ => decide (p.2.unpair.1 = 0)) :=
    ((Primrec.eq.comp htag (Primrec.const 0)).decide).to_comp
  have ht₁ : Computable (fun p : ℕ × ℕ => decide (p.2.unpair.1 = 1)) :=
    ((Primrec.eq.comp htag (Primrec.const 1)).decide).to_comp
  exact (Computable.cond ht₀ hmem (Computable.cond ht₁ hbefore (Computable.const 0))).of_eq
    fun p => by
      unfold response
      rcases p.2.unpair with ⟨k,q⟩
      by_cases h₀ : k = 0 <;> by_cases h₁ : k = 1 <;> simp [h₀,h₁]

/-- A single ordinary total evaluator yields a primitive-recursive factory of
ordinary Gödel indices. The factory is obtained existentially from the
uniform computability proof, not by evaluating that proof. -/
theorem compile_family (F : ℕ → Tree)
    (hF : Computable₂ fun i s => (F i).accepts s) :
    ∃ index : ℕ → ℕ, Primrec index ∧ ∀ i q,
      (ofNat Code (index i)).eval q = Part.some (response F (i,q)) := by
  have hp : Nat.Partrec (fun n => Part.some (response F n.unpair)) :=
    Partrec.nat_iff.mp ((response_computable F hF).comp Primrec.unpair.to_comp).partrec
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hp
  refine ⟨fun i => encode (c.curry i),
     Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id), ?_⟩
  intro i q
  simp [ofNat_encode, Nat.Partrec.Code.eval_curry, hc]

/-- One computed index per input gives both fields of the exact existing
synchronized order. The mathematical well-foundedness property uses the
separate branch assumption, not the code realizer. -/
theorem compile_synchronized (F : ℕ → Tree) (K : Tree)
    (hF : Computable₂ fun i s => (F i).accepts s) (hK : Computable K.accepts) :
    ∃ index : ℕ → ℕ, Primrec index ∧
      (∀ i n, (ofNat Code (index i)).eval (memberQuery n) =
        Part.some (bit ((AFSyntheticKBOrder.family K F i).accepts n))) ∧
      (∀ i a b, (ofNat Code (index i)).eval (beforeQuery a b) =
        Part.some (bit ((AFSyntheticKBOrder.family K F i).before a b))) ∧
      (∀ i q, 1 < q.unpair.1 → (ofNat Code (index i)).eval q = Part.some 0) := by
  obtain ⟨index,hi,he⟩ := compile_family (fun i => AFSyntheticKBOrder.syntheticTree (F i) K)
    (sync_computable F K hF hK)
  refine ⟨index,hi,?_,?_,?_⟩
  · intro i n
    rw [he]
    simp [memberQuery,response,AFSyntheticKBOrder.family,AFSyntheticKBOrder.program]
  · intro i a b
    rw [he]
    simp [beforeQuery,response,AFSyntheticKBOrder.family,AFSyntheticKBOrder.program]
  · intro i q h
    rw [he]
    unfold response
    rcases hq : q.unpair with ⟨k,r⟩
    rw [hq] at h
    simp [Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one h), Nat.ne_of_gt h]

/-- Exact positive result on named nodes; alias rejection is part of
canonical decoding rather than an assumption on the tree. -/
theorem accepts_true_iff (T : Tree) (n : ℕ) :
    (AFSyntheticKBOrder.codeTree T).accepts n = true ↔
      ∃ s : List ℕ, encode s = n ∧ T.accepts s = true := by
  constructor
  · intro h
    cases hs : AFSyntheticKBOrder.decodeWord n with
    | none => simp [AFSyntheticKBOrder.codeTree, hs] at h
    | some s => exact ⟨s, AFSyntheticKBOrder.encode_of_decodeWord hs,
        by simpa [AFSyntheticKBOrder.codeTree, hs] using h⟩
  · rintro ⟨s,rfl,hs⟩
    simpa [AFSyntheticKBOrder.codeTree] using hs

/-- Positive raw comparison means exactly a comparison of uniquely
decoded lists, even when membership of either list is false. -/
theorem before_true_iff (T : Tree) (a b : ℕ) :
    (AFSyntheticKBOrder.codeTree T).before a b = true ↔
      ∃ s t : List ℕ, encode s = a ∧ encode t = b ∧ Lt s t := by
  constructor
  · intro h
    cases hs : AFSyntheticKBOrder.decodeWord a with
    | none => simp [AFSyntheticKBOrder.codeTree, hs] at h
    | some s =>
      cases ht : AFSyntheticKBOrder.decodeWord b with
      | none => simp [AFSyntheticKBOrder.codeTree, hs, ht] at h
      | some t =>
        exact ⟨s,t,AFSyntheticKBOrder.encode_of_decodeWord hs,
          AFSyntheticKBOrder.encode_of_decodeWord ht,
          (AFKleeneBrouwer.before_iff s t).1
            (by simpa only [AFSyntheticKBOrder.codeTree, hs, ht] using h)⟩
  · rintro ⟨s,t,rfl,rfl,h⟩
    simpa only [AFSyntheticKBOrder.codeTree, AFSyntheticKBOrder.decodeWord_encode] using
      (AFKleeneBrouwer.before_iff s t).2 h

/-- Expand synchronized positive membership without hiding either
coordinate projection or accepting noncanonical names. -/
theorem synchronized_accepts_true_iff (F : ℕ → Tree) (K : Tree) (i n : ℕ) :
    (AFSyntheticKBOrder.family K F i).accepts n = true ↔
      ∃ s : List ℕ, encode s = n ∧
        (F i).accepts (AFSynchronizedTrees.leftCode s) = true ∧
        K.accepts (AFSynchronizedTrees.rightCode s) = true := by
  rw [AFSyntheticKBOrder.family, AFSyntheticKBOrder.program, accepts_true_iff]
  simp [AFSyntheticKBOrder.syntheticTree, AFSynchronizedTrees.sync]

end AFTreeOrderIndex

#print axioms AFTreeOrderIndex.list_before_primrec
#print axioms AFTreeOrderIndex.raw_before_primrec
#print axioms AFTreeOrderIndex.compile_family
#print axioms AFTreeOrderIndex.compile_synchronized
#print axioms AFTreeOrderIndex.accepts_true_iff
#print axioms AFTreeOrderIndex.before_true_iff
#print axioms AFTreeOrderIndex.synchronized_accepts_true_iff
