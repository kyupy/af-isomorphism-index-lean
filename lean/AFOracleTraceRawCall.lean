import AFOracleASTGuard

/-!
Exact primitive-recursive one-step checker for raw call and return numbers.
This file does not certify iteration of the checker or arithmetical embedding.
-/

namespace AFOracleTraceRawCall

open AFRelativeJump AFOracleTraceMachine AFOracleTraceArithmetic AFOracleTraceReturn
open AFOracleTraceRawReturn AFOracleASTGuard

def childName (r : ℕ) : ℕ := Nat.pair ((validDepth r).getD 0) r

theorem childName_primrec : Primrec childName :=
  Primrec₂.natPair.comp (Primrec.option_getD.comp validDepth_primrec (Primrec.const 0))
    Primrec.id

theorem childName_rawIndex (c : Code) : childName (rawIndex c) = index c := by
  simp [childName, validDepth_index, index]

/-- Pure dispatch; the AST and stack guard are checked separately. -/
def outCall (x answer : ℕ) : ℕ :=
  let name := rawProgram x
  let r := (Nat.unpair name).2
  let tag := (Nat.unpair r).1
  let payload := (Nat.unpair r).2
  let p := childName (Nat.unpair payload).1
  let q := childName (Nat.unpair payload).2
  let a := rawInput x
  let k := rawStack x
  let u := (Nat.unpair a).1
  let j := (Nat.unpair a).2
  let i := j - 1
  if tag = 0 then mkRet 0 k
  else if tag = 1 then mkRet (a + 1) k
  else if tag = 2 then mkRet u k
  else if tag = 3 then mkRet j k
  else if tag = 4 then mkRet answer k
  else if tag = 5 then mkCall p a (push (Nat.pair 0 (Nat.pair q a)) k)
  else if tag = 6 then mkCall q a (push (Nat.pair 2 p) k)
  else if tag = 7 then
    if j = 0 then mkCall p u k
    else mkCall name (Nat.pair u i) (push (Nat.pair 3 (Nat.pair q (Nat.pair u i))) k)
  else if tag = 8 then
    let s := childName payload
    mkCall s (Nat.pair a 0) (push (Nat.pair 4 (Nat.pair s (Nat.pair a 0))) k)
  else 0

private theorem pPair {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => Nat.pair (f a) (g a)) :=
  Primrec₂.natPair.comp hf hg

private theorem pEq {α : Type} [Primcodable α] {f : α → ℕ}
    (hf : Primrec f) (n : ℕ) : PrimrecPred (fun a => f a = n) :=
  Primrec.eq.comp hf (Primrec.const n)

private theorem pCall {α : Type} [Primcodable α] {f g h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => mkCall (f a) (g a) (h a)) :=
  pPair (Primrec.const 0) (pPair hf (pPair hg hh))

private theorem pRet {α : Type} [Primcodable α] {v k : α → ℕ}
    (hv : Primrec v) (hk : Primrec k) :
    Primrec (fun a => mkRet (v a) (k a)) :=
  pPair (Primrec.const 1) (pPair hv hk)

private theorem pPush {α : Type} [Primcodable α] {f k : α → ℕ}
    (hf : Primrec f) (hk : Primrec k) :
    Primrec (fun a => push (f a) (k a)) :=
  Primrec.succ.comp (pPair hf hk)

theorem rawProgram_primrec : Primrec rawProgram :=
  Primrec.fst.comp rawHeader_primrec

theorem rawTag_primrec : Primrec rawTag := Primrec.fst.comp Primrec.unpair

theorem outCall_primrec : Primrec₂ outCall := by
  have x : Primrec (@Prod.fst ℕ ℕ) := Primrec.fst
  have v : Primrec (@Prod.snd ℕ ℕ) := Primrec.snd
  have name := rawProgram_primrec.comp x
  have rr := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp name))
  have tag := Primrec.fst.comp rr
  have body := Primrec.snd.comp rr
  have bodyPair := Primrec.unpair.comp body
  have p := childName_primrec.comp (Primrec.fst.comp bodyPair)
  have q := childName_primrec.comp (Primrec.snd.comp bodyPair)
  have s := childName_primrec.comp body
  have a := rawInput_primrec.comp x
  have k := rawStack_primrec.comp x
  have u := Primrec.fst.comp (Primrec.unpair.comp a)
  have j := Primrec.snd.comp (Primrec.unpair.comp a)
  have i := Primrec.pred.comp j
  have ni := pPair u i
  have n₀ := pPair a (Primrec.const 0)
  exact Primrec.ite (pEq tag 0) (pRet (Primrec.const 0) k)
    (Primrec.ite (pEq tag 1) (pRet (Primrec.succ.comp a) k)
      (Primrec.ite (pEq tag 2) (pRet u k)
        (Primrec.ite (pEq tag 3) (pRet j k)
          (Primrec.ite (pEq tag 4) (pRet v k)
            (Primrec.ite (pEq tag 5)
              (pCall p a (pPush (pPair (Primrec.const 0) (pPair q a)) k))
              (Primrec.ite (pEq tag 6) (pCall q a (pPush (pPair (Primrec.const 2) p) k))
                (Primrec.ite (pEq tag 7)
                  (Primrec.ite (pEq j 0) (pCall p u k)
                    (pCall name ni (pPush (pPair (Primrec.const 3) (pPair q ni)) k)))
                  (Primrec.ite (pEq tag 8)
                    (pCall s n₀ (pPush (pPair (Primrec.const 4) (pPair s n₀)) k))
                    (Primrec.const 0)))))))))

set_option linter.unusedSimpArgs false in
theorem outCall_correct (c : Code) (a v : ℕ) (k : List Frame) :
    outCall (stateCode (.call c a k)) v = stateCode (stepCall (fun _ => v) c a k) := by
  cases c with
  | zero | succ | left | right | oracle | pair | comp | rfind =>
    simp [outCall, stateCode, rawProgram, rawHeader, rawInput, rawStack, rawIndex, index,
      childName, validDepth_index, Nat.unpair_pair, mkCall, mkRet, push, frameCode, stepCall]
  | prec p q =>
    cases hj : (Nat.unpair a).2 <;>
      simp [outCall, stateCode, rawProgram, rawHeader, rawInput, rawStack, rawIndex, index,
        childName, validDepth_index, Nat.unpair_pair, mkCall, mkRet, push, frameCode, stepCall, hj]

private theorem index_of_decode {n : ℕ} {p : Code} (h : decode n = some p) :
    index p = n := by
  unfold decode at h
  cases hf : decodeFuel (Nat.unpair n).1 (Nat.unpair n).2 with
  | none => simp [hf] at h
  | some c =>
    simp [hf] at h
    exact h.2

def rawCallCheck (x v y : ℕ) : Bool :=
  if rawTag x = 0 then
    canonicalGuard (rawProgram x) && (stackGuard canonicalGuard (rawStack x) &&
      decide (outCall x v = y))
  else false

abbrev Args := ℕ × (ℕ × ℕ)

theorem rawCallCheck_primrec : Primrec (fun r : Args => rawCallCheck r.1 r.2.1 r.2.2) := by
  have x : Primrec (fun r : Args => r.1) := Primrec.fst
  have v : Primrec (fun r : Args => r.2.1) := Primrec.fst.comp Primrec.snd
  have y : Primrec (fun r : Args => r.2.2) := Primrec.snd.comp Primrec.snd
  have t := rawTag_primrec.comp x
  have p := rawProgram_primrec.comp x
  have k := rawStack_primrec.comp x
  have hg := canonicalGuard_primrec.comp p
  have hs := (stackGuard_primrec canonicalGuard_primrec).comp k
  have ht := (Primrec.eq.comp (outCall_primrec.comp x v) y).decide
  exact Primrec.ite (pEq t 0) (Primrec.and.comp hg (Primrec.and.comp hs ht))
    (Primrec.const false)

theorem stateDecode_call_shape {x : ℕ} (ht : rawTag x = 0) :
    stateDecode x = (do
      let p ← decode (rawProgram x)
      let k ← Encodable.decode (α := List Frame) (rawStack x)
      pure (.call p (rawInput x) k)) := by
  have ht' : (Nat.unpair x).1 = 0 := ht
  simp only [stateDecode, rawProgram, rawInput, rawStack, rawHeader, ht']

theorem call_state_canonical {x : ℕ} {p : Code} {k : List Frame}
    (ht : rawTag x = 0) (hp : decode (rawProgram x) = some p)
    (hk : Encodable.decode (rawStack x) = some k) :
    stateCode (.call p (rawInput x) k) = x := by
  calc
    stateCode (.call p (rawInput x) k) =
        Nat.pair (rawTag x) (Nat.pair (rawProgram x)
          (Nat.pair (rawInput x) (rawStack x))) := by
      simp only [stateCode, index_of_decode hp, stackDecode_sound hk, ht]
    _ = x := by simp [rawTag, rawProgram, rawInput, rawStack, rawHeader]

theorem answerCheck_raw_call {x : ℕ} (ht : rawTag x = 0) (v y : ℕ) :
    answerCheck x v y = rawCallCheck x v y := by
  have hd := stateDecode_call_shape ht
  unfold rawCallCheck
  rw [ite_eq_left ht, canonicalGuard_correct (rawProgram x),
    stackGuard_correct canonicalGuard_correct]
  cases hp : decode (rawProgram x) with
  | none =>
    simp [answerCheck, localCheck, stepCode, hd, hp]
  | some p =>
    cases hk : Encodable.decode (α := List Frame) (rawStack x) with
    | none =>
      simp [answerCheck, localCheck, stepCode, hd, hp, hk]
    | some k =>
      have he : stateDecode x = some (.call p (rawInput x) k) := by simp [hd, hp, hk]
      have hc : outCall x v = stateCode (stepCall (fun _ => v) p (rawInput x) k) :=
        (congrArg (fun z => outCall z v) (call_state_canonical ht hp hk).symm).trans
          (outCall_correct p (rawInput x) v k)
      simp [answerCheck, localCheck, stepCode, he, step, hc]

/-- One fixed numeric primitive-recursive checker for arbitrary raw states. -/
def rawAnswerCheck (r : Args) : Bool :=
  if rawTag r.1 = 0 then rawCallCheck r.1 r.2.1 r.2.2
  else if rawTag r.1 = 1 then rawReturnCheck canonicalGuard r.1 r.2.2
  else false

theorem rawAnswerCheck_primrec : Primrec rawAnswerCheck := by
  have x : Primrec (fun r : Args => r.1) := Primrec.fst
  have y : Primrec (fun r : Args => r.2.2) := Primrec.snd.comp Primrec.snd
  have t := rawTag_primrec.comp x
  exact Primrec.ite (pEq t 0) rawCallCheck_primrec
    (Primrec.ite (pEq t 1) (canonicalRawReturnCheck_primrec.comp x y) (Primrec.const false))

theorem rawAnswerCheck_correct (r : Args) :
    rawAnswerCheck r = answerCheck r.1 r.2.1 r.2.2 := by
  by_cases h0 : rawTag r.1 = 0
  · simpa [rawAnswerCheck, h0] using (answerCheck_raw_call h0 r.2.1 r.2.2).symm
  · by_cases h1 : rawTag r.1 = 1
    · simpa [rawAnswerCheck, h0, h1] using
        (answerCheck_canonical_raw_return h1 r.2.1 r.2.2).symm
    · have hge : 2 ≤ rawTag r.1 := by omega
      have htag : (Nat.unpair r.1).1 = (rawTag r.1 - 2) + 2 := by
        change rawTag r.1 = _
        omega
      have he : stateDecode r.1 = none := by
        unfold stateDecode
        rw [htag]
        rfl
      simp [rawAnswerCheck, h0, h1, answerCheck, localCheck, stepCode, he]

theorem answerCheck_primrec : Primrec (fun r : Args => answerCheck r.1 r.2.1 r.2.2) :=
  rawAnswerCheck_primrec.of_eq rawAnswerCheck_correct

end AFOracleTraceRawCall

#print axioms AFOracleTraceRawCall.outCall_primrec
#print axioms AFOracleTraceRawCall.outCall_correct
#print axioms AFOracleTraceRawCall.answerCheck_raw_call
#print axioms AFOracleTraceRawCall.answerCheck_primrec
