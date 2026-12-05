import AFOracleTraceCompleteness

/-! One-query factorization of the checked finite numeric trace. The address
gate does not traverse the AST or decode any stack frames. -/
namespace AFOracleTraceArithmetic

open AFRelativeJump AFOracleTraceMachine

def rawTag (x : ℕ) : ℕ := (Nat.unpair x).1

def rawHeader (x : ℕ) : ℕ × ℕ := Nat.unpair (Nat.unpair x).2

def rawProgram (x : ℕ) : ℕ := (rawHeader x).1

def rawInput (x : ℕ) : ℕ := (Nat.unpair (rawHeader x).2).1

def rawStack (x : ℕ) : ℕ := (Nat.unpair (rawHeader x).2).2

/-- An exact address for any actual query, with harmless overapproximation on
malformed states. In particular, no state decoding is performed here. -/
def rawAddress (x : ℕ) : Option ℕ :=
  if rawTag x = 0 then
    if rawProgram x = index .oracle then some (rawInput x) else none
  else none

theorem rawHeader_primrec : Primrec rawHeader :=
  Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)

theorem rawInput_primrec : Primrec rawInput :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp rawHeader_primrec))

theorem rawStack_primrec : Primrec rawStack :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp rawHeader_primrec))

theorem rawAddress_primrec : Primrec rawAddress :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp rawHeader_primrec)
        (Primrec.const (index .oracle)))
      (Primrec.option_some.comp rawInput_primrec) (Primrec.const none)) (Primrec.const none)

/-- A total numeric address, using 0 on nonquery steps. -/
def address (x : ℕ) : ℕ := (rawAddress x).getD 0

theorem address_primrec : Primrec address :=
  Primrec.option_getD.comp rawAddress_primrec (Primrec.const 0)

private theorem decode_canonical {n : ℕ} {p : Code} (h : decode n = some p) :
    index p = n := by
  unfold decode at h
  cases hf : decodeFuel (Nat.unpair n).1 (Nat.unpair n).2 with
  | none => simp [hf] at h
  | some c =>
    simp [hf] at h
    exact h.2

private theorem stateDecode_oracle {x n : ℕ} {k : List Frame}
    (h : stateDecode x = some (.call .oracle n k)) : rawAddress x = some n := by
  unfold stateDecode at h
  cases ht : (Nat.unpair x).1 with
  | zero =>
    simp only [ht] at h
    obtain ⟨p, hp, hh⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨frames, _, he⟩ := Option.bind_eq_some_iff.mp hh
    have hf := Option.some.inj he
    injection hf with hcode hinput hstack
    subst p
    have ha : rawProgram x = index .oracle := (decode_canonical hp).symm
    have ht' : rawTag x = 0 := ht
    have hin : rawInput x = n := hinput
    simp [rawAddress, ht', ha, hin]
  | succ j =>
    cases j with
    | zero =>
      simp only [ht] at h
      cases hf : Encodable.decode (α := List Frame) (rawHeader x).2 with
      | none => simp [rawHeader] at hf; simp [hf] at h
      | some frames => simp [rawHeader] at hf; simp [hf] at h
    | succ j => simp [ht] at h

theorem rawAddress_of_actual_query {x i : ℕ} (h : queryCode x = some i) :
    rawAddress x = some i := by
  unfold queryCode at h
  cases hs : stateDecode x with
  | none => simp [hs] at h
  | some s =>
    have he : queryAddress s = some i := by simpa [hs] using h
    cases s with
    | ret v k => simp [queryAddress] at he
    | call p n k =>
      cases p with
      | oracle =>
        have hn : n = i := Option.some.inj he
        subst i
        exact stateDecode_oracle hs
      | zero | succ | left | right | pair | comp | prec | rfind =>
        simp [queryAddress] at he

theorem address_of_actual_query {x i : ℕ} (h : queryCode x = some i) : address x = i := by
  simp [address, rawAddress_of_actual_query h]

/-- Pure verifier: the only externally supplied information is one numeric answer. -/
def answerCheck (x v y : ℕ) : Bool := localCheck (fun _ => v) x y

/-- The exact local step check factors through a single addressed answer.
When the option gate is empty, no tape read is needed. -/
theorem localCheck_answer (D : Tape) (x y : ℕ) :
    localCheck D x y = answerCheck x ((rawAddress x).elim 0 D) y := by
  apply localCheck_local
  intro i hi
  rw [rawAddress_of_actual_query hi]
  rfl

/-- A whole witness can be checked using the pure answer rule and a fixed address gate. -/
def answeredNumericCheck (D : Tape) (n : ℕ) (s t : State) (z : ℕ) : Bool :=
  match Encodable.decode (α := List ℕ) z with
  | none => false
  | some xs =>
    decide (xs.length = n + 1) &&
      (decide (traceRead xs 0 = stateCode s) &&
        (decide (traceRead xs n = stateCode t) &&
          (List.range n).all (fun i =>
            let x := traceRead xs i
            answerCheck x ((rawAddress x).elim 0 D) (traceRead xs (i + 1)))))

theorem numericCheck_answer (D : Tape) (n : ℕ) (s t : State) (z : ℕ) :
    numericCheck D n s t z = answeredNumericCheck D n s t z := by
  unfold numericCheck answeredNumericCheck
  cases Encodable.decode (α := List ℕ) z with
  | none => rfl
  | some xs =>
    have he : (fun i => localCheck D (traceRead xs i) (traceRead xs (i + 1))) =
        (fun i =>
          let x := traceRead xs i
          answerCheck x ((rawAddress x).elim 0 D) (traceRead xs (i + 1))) :=
      funext (fun i => localCheck_answer D _ _)
    simp only [he]

def answeredQueryCheck (D : Tape) (q n v z : ℕ) : Bool :=
  match decode (Nat.unpair q).1 with
  | none => false
  | some p => answeredNumericCheck D n (.call p (Nat.unpair q).2 []) (.ret v []) z

theorem numericQueryCheck_answer (D : Tape) (q n v z : ℕ) :
    numericQueryCheck D q n v z = answeredQueryCheck D q n v z := by
  unfold numericQueryCheck answeredQueryCheck
  cases decode (Nat.unpair q).1 with
  | none => rfl
  | some p => exact numericCheck_answer D n _ _ z

/-- The pure return-state calculation for a canonical oracle call does not
need to decode or reencode its saved stack. -/
def oracleResultCode (x v : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair v (rawStack x))

theorem oracleResultCode_primrec : Primrec₂ oracleResultCode :=
  Primrec₂.natPair.comp₂ (Primrec₂.const 1)
    (Primrec₂.natPair.comp₂ Primrec₂.right (rawStack_primrec.comp₂ Primrec₂.left))

theorem answerCheck_oracle (n : ℕ) (k : List Frame) (v y : ℕ) :
    answerCheck (stateCode (.call .oracle n k)) v y =
      decide (oracleResultCode (stateCode (.call .oracle n k)) v = y) := by
  unfold answerCheck localCheck stepCode
  rw [stateDecode_code]
  simp [step, stepCall, oracleResultCode, rawStack, rawHeader, stateCode, Nat.unpair_pair]

end AFOracleTraceArithmetic

#print axioms AFOracleTraceArithmetic.rawAddress_primrec
#print axioms AFOracleTraceArithmetic.numericQueryCheck_answer
#print axioms AFOracleTraceArithmetic.oracleResultCode_primrec
#print axioms AFOracleTraceArithmetic.answerCheck_oracle
