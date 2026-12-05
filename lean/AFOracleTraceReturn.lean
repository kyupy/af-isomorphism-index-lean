import AFOracleTraceArithmetic

/-!
Primitive-recursive return dispatch on numeric continuation stacks.  This
checks every return frame on every finite decoded stack, independent of
its size.  It makes no claim about primitive recursion for normalization
of malformed stack codes or for recursively decoding a call program.
-/

namespace AFOracleTraceReturn

open AFRelativeJump AFOracleTraceMachine AFOracleTraceArithmetic

def push (f k : ℕ) : ℕ := Nat.pair f k + 1

def mkCall (p a k : ℕ) : ℕ := Nat.pair 0 (Nat.pair p (Nat.pair a k))

def mkRet (v k : ℕ) : ℕ := Nat.pair 1 (Nat.pair v k)

theorem encode_cons (f : Frame) (k : List Frame) :
    Encodable.encode (f :: k) = push (frameCode f) (Encodable.encode k) := rfl

@[simp] theorem encode_frame (f : Frame) : Encodable.encode f = frameCode f := rfl

theorem encode_stack_map (k : List Frame) :
    Encodable.encode k = Encodable.encode (k.map frameCode) := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    rw [encode_cons, List.map_cons, Encodable.encode_list_cons, ← ih]
    rfl

def stackView (k : ℕ) : Option (ℕ × ℕ) :=
  if k = 0 then none else some (Nat.unpair (k - 1))

theorem stackView_push (f k : ℕ) : stackView (push f k) = some (f, k) := by
  simp [stackView, push, Nat.unpair_pair]

theorem stackView_primrec : Primrec stackView :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const none)
    (Primrec.option_some.comp (Primrec.unpair.comp Primrec.pred))

abbrev ReturnPacket := ℕ × (ℕ × ℕ)

def outFrame (r : ReturnPacket) : Option ℕ :=
  let v := r.1
  let k := r.2.2
  let tag := (Nat.unpair r.2.1).1
  let body := (Nat.unpair r.2.1).2
  let p := (Nat.unpair body).1
  let arg := (Nat.unpair body).2
  let a := (Nat.unpair arg).1
  let i := (Nat.unpair arg).2
  if tag = 0 then some (mkCall p arg (push (Nat.pair 1 v) k))
  else if tag = 1 then some (mkRet (Nat.pair body v) k)
  else if tag = 2 then some (mkCall body v k)
  else if tag = 3 then some (mkCall p (Nat.pair a (Nat.pair i v)) k)
  else if tag = 4 then
    if v = 0 then some (mkRet i k)
    else
      let j := i + 1
      some (mkCall p (Nat.pair a j)
        (push (Nat.pair 4 (Nat.pair p (Nat.pair a j))) k))
  else none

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

theorem outFrame_primrec : Primrec outFrame := by
  have v : Primrec (fun r : ReturnPacket => r.1) := Primrec.fst
  have k : Primrec (fun r : ReturnPacket => r.2.2) := Primrec.snd.comp Primrec.snd
  have f : Primrec (fun r : ReturnPacket => Nat.unpair r.2.1) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
  have tag := Primrec.fst.comp f
  have body := Primrec.snd.comp f
  have ba := Primrec.unpair.comp body
  have p := Primrec.fst.comp ba
  have arg := Primrec.snd.comp ba
  have ai := Primrec.unpair.comp arg
  have a := Primrec.fst.comp ai
  have i := Primrec.snd.comp ai
  have j := Primrec.succ.comp i
  exact Primrec.ite (pEq tag 0)
    (Primrec.option_some.comp (pCall p arg (pPush (pPair (Primrec.const 1) v) k)))
    (Primrec.ite (pEq tag 1)
      (Primrec.option_some.comp (pRet (pPair body v) k))
      (Primrec.ite (pEq tag 2)
        (Primrec.option_some.comp (pCall body v k))
        (Primrec.ite (pEq tag 3)
          (Primrec.option_some.comp (pCall p (pPair a (pPair i v)) k))
          (Primrec.ite (pEq tag 4)
            (Primrec.ite (pEq v 0)
              (Primrec.option_some.comp (pRet i k))
              (Primrec.option_some.comp (pCall p (pPair a j)
                (pPush (pPair (Primrec.const 4) (pPair p (pPair a j))) k))))
            (Primrec.const none)))))

def numericReturn (v k : ℕ) : Option ℕ :=
  (stackView k).bind (fun h => outFrame (v, h))

theorem numericReturn_primrec : Primrec₂ numericReturn := by
  change Primrec (fun p : ℕ × ℕ => (stackView p.2).bind (fun h => outFrame (p.1, h)))
  exact Primrec.option_bind (stackView_primrec.comp Primrec.snd)
    ((outFrame_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)

theorem outFrame_correct (v : ℕ) (f : Frame) (k : List Frame) :
    outFrame (v, frameCode f, Encodable.encode k) =
      (stepReturn v (f :: k)).map stateCode := by
  cases f with
  | pairLeft | pairRight | comp | prec =>
    simp [outFrame, frameCode, stepReturn, stateCode, mkCall, mkRet, push,
      Nat.unpair_pair]
  | seek p a i =>
    by_cases hv : v = 0 <;>
      simp [outFrame, frameCode, stepReturn, stateCode, mkCall, mkRet, push,
        Nat.unpair_pair, hv]

theorem numericReturn_correct (v : ℕ) (k : List Frame) :
    numericReturn v (Encodable.encode k) = (stepReturn v k).map stateCode := by
  cases k with
  | nil => rfl
  | cons f k =>
    rw [encode_cons, numericReturn, stackView_push]
    exact outFrame_correct v f k

/-- Applies even when the input name is an alias, after supplying the decoded
stack's canonical name. The result is the exact old checker, not a substitute. -/
theorem answerCheck_of_ret_decode {x v : ℕ} {k : List Frame}
    (h : stateDecode x = some (.ret v k)) (answer y : ℕ) :
    answerCheck x answer y = decide (numericReturn v (Encodable.encode k) = some y) := by
  unfold answerCheck localCheck stepCode
  rw [h, numericReturn_correct]
  rfl

theorem answerCheck_ret (v : ℕ) (k : List Frame) (answer y : ℕ) :
    answerCheck (stateCode (.ret v k)) answer y =
      decide (numericReturn v (Encodable.encode k) = some y) :=
  answerCheck_of_ret_decode (stateDecode_code _) answer y

def numericReturnCheck (r : ReturnPacket) : Bool :=
  decide (numericReturn r.1 r.2.1 = some r.2.2)

theorem numericReturnCheck_primrec : Primrec numericReturnCheck :=
  (Primrec.eq.comp
    (numericReturn_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))).decide

theorem answerCheck_eq_numericReturnCheck {x v : ℕ} {k : List Frame}
    (h : stateDecode x = some (.ret v k)) (answer y : ℕ) :
    answerCheck x answer y = numericReturnCheck (v, Encodable.encode k, y) :=
  answerCheck_of_ret_decode h answer y

end AFOracleTraceReturn

#print axioms AFOracleTraceReturn.stackView_primrec
#print axioms AFOracleTraceReturn.numericReturn_primrec
#print axioms AFOracleTraceReturn.numericReturn_correct
#print axioms AFOracleTraceReturn.answerCheck_of_ret_decode
#print axioms AFOracleTraceReturn.numericReturnCheck_primrec
