import AFOracleTraceRawCall

/-!
Finite trace aggregation separates the primitive-recursive verifier from the
actual tape. The tape supplies a finite answer packet, one position for each
step. No primitive recursiveness of an arbitrary tape is assumed.
-/

namespace AFOracleTraceAggregate

open AFRelativeJump AFOracleTraceMachine AFOracleTraceArithmetic AFOracleTraceReturn
open AFOracleTraceRawCall AFOracleASTGuard

def traceStates (z : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) z

theorem traceStates_primrec : Primrec traceStates := Primrec.ofNat (List ℕ)

theorem traceRead_primrec : Primrec₂ traceRead :=
  Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const 0)

/-- The request at a step is computed before consulting the tape. -/
def requests (n z : ℕ) : List (Option ℕ) :=
  (List.range n).map (fun i => rawAddress (traceRead (traceStates z) i))

theorem requests_primrec : Primrec₂ requests := by
  change Primrec (fun p : ℕ × ℕ => (List.range p.1).map
    (fun i => rawAddress (traceRead (traceStates p.2) i)))
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (rawAddress_primrec.comp₂
      (traceRead_primrec.comp₂ (traceStates_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.left))
        Primrec₂.right))

def answers (D : Tape) (n z : ℕ) : List ℕ :=
  (requests n z).map (fun a => a.elim 0 D)

theorem answers_length (D : Tape) (n z : ℕ) : (answers D n z).length = n := by
  simp [answers, requests]

theorem requests_at {n z i : ℕ} (hi : i < n) :
    (requests n z)[i]? = some (rawAddress (traceRead (traceStates z) i)) := by
  simp [requests, List.getElem?_range hi]

theorem answers_at (D : Tape) {n z i : ℕ} (hi : i < n) :
    traceRead (answers D n z) i = (rawAddress (traceRead (traceStates z) i)).elim 0 D := by
  simp [traceRead, answers, requests_at hi]

abbrev Packet := ℕ × ℕ × ℕ × ℕ × List ℕ

def suppliedCheck (p : Packet) : Bool :=
  let q := p.1
  let n := p.2.1
  let v := p.2.2.1
  let xs := traceStates p.2.2.2.1
  let ys := p.2.2.2.2
  let prog := (Nat.unpair q).1
  let input := (Nat.unpair q).2
  canonicalGuard prog &&
    (decide (xs.length = n + 1) &&
      (decide (ys.length = n) &&
        (decide (traceRead xs 0 = mkCall prog input 0) &&
          (decide (traceRead xs n = mkRet v 0) &&
            (List.range n).all (fun i =>
              answerCheck (traceRead xs i) (traceRead ys i) (traceRead xs (i + 1)))))))

private theorem pPair {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => Nat.pair (f a) (g a)) :=
  Primrec₂.natPair.comp hf hg

theorem suppliedCheck_primrec : Primrec suppliedCheck := by
  have hq : Primrec (fun p : Packet => p.1) := Primrec.fst
  have hn : Primrec (fun p : Packet => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : Packet => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hz : Primrec (fun p : Packet => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ys : Primrec (fun p : Packet => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have xs := traceStates_primrec.comp hz
  have hp := Primrec.fst.comp (Primrec.unpair.comp hq)
  have ha := Primrec.snd.comp (Primrec.unpair.comp hq)
  have hg := canonicalGuard_primrec.comp hp
  have hxlen := (Primrec.eq.comp (Primrec.list_length.comp xs) (Primrec.succ.comp hn)).decide
  have hylen := (Primrec.eq.comp (Primrec.list_length.comp ys) hn).decide
  have hstart := (Primrec.eq.comp (traceRead_primrec.comp xs (Primrec.const 0))
    (pPair (Primrec.const 0) (pPair hp (pPair ha (Primrec.const 0))))).decide
  have hend := (Primrec.eq.comp (traceRead_primrec.comp xs hn)
    (pPair (Primrec.const 1) (pPair hv (Primrec.const 0)))).decide
  have hi : Primrec (fun p : Packet × ℕ => p.2) := Primrec.snd
  have xsl := xs.comp (Primrec.fst (α := Packet) (β := ℕ))
  have ysl := ys.comp (Primrec.fst (α := Packet) (β := ℕ))
  have tick := answerCheck_primrec.comp
    ((traceRead_primrec.comp xsl hi).pair
      ((traceRead_primrec.comp ysl hi).pair
        (traceRead_primrec.comp xsl (Primrec.succ.comp hi))))
  exact Primrec.and.comp hg (Primrec.and.comp hxlen (Primrec.and.comp hylen
    (Primrec.and.comp hstart (Primrec.and.comp hend
      (Primrec.list_all (Primrec.list_range.comp hn) tick.to₂)))))

private theorem index_of_decode {n : ℕ} {p : Code} (h : decode n = some p) :
    index p = n := by
  unfold decode at h
  cases hf : decodeFuel (Nat.unpair n).1 (Nat.unpair n).2 with
  | none => simp [hf] at h
  | some c =>
    simp [hf] at h
    exact h.2

private theorem fold_answers (D : Tape) (n z : ℕ) :
    (List.range n).all (fun i =>
      let x := traceRead (traceStates z) i
      answerCheck x ((rawAddress x).elim 0 D) (traceRead (traceStates z) (i + 1))) =
    (List.range n).all (fun i =>
      answerCheck (traceRead (traceStates z) i) (traceRead (answers D n z) i)
        (traceRead (traceStates z) (i + 1))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    rw [answers_at D hi]
    exact h i hi
  · intro h i hi
    have he := h i hi
    rw [answers_at D hi] at he
    exact he

/-- Exact aggregation of the old oracle-aware numeric checker. -/
theorem numericQueryCheck_eq_suppliedCheck (D : Tape) (q n v z : ℕ) :
    numericQueryCheck D q n v z = suppliedCheck (q, n, v, z, answers D n z) := by
  rw [numericQueryCheck_answer]
  unfold answeredQueryCheck suppliedCheck
  have hg := canonicalGuard_correct (Nat.unpair q).1
  cases hd : decode (Nat.unpair q).1 with
  | none => simp [hg, hd]
  | some p =>
    have hc := index_of_decode hd
    have hfold := fold_answers D n z
    have hxs : Denumerable.ofNat (List ℕ) z = traceStates z := rfl
    simp [hg, hd, answeredNumericCheck, hxs, stateCode, hc, mkCall, mkRet,
      answers_length, hfold]
    rfl

/-- Only natural inputs, including the number coding the supplied answers. -/
abbrev NumericPacket := ℕ × ℕ × ℕ × ℕ × ℕ

def encodedCheck (p : NumericPacket) : Bool :=
  suppliedCheck (p.1, p.2.1, p.2.2.1, p.2.2.2.1, traceStates p.2.2.2.2)

theorem encodedCheck_primrec : Primrec encodedCheck :=
  suppliedCheck_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
        (traceStates_primrec.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))))

theorem numericQueryCheck_eq_encodedCheck (D : Tape) (q n v z : ℕ) :
    numericQueryCheck D q n v z =
      encodedCheck (q, n, v, z, Encodable.encode (answers D n z)) := by
  rw [numericQueryCheck_eq_suppliedCheck]
  simp [encodedCheck, traceStates]

end AFOracleTraceAggregate

#print axioms AFOracleTraceAggregate.requests_primrec
#print axioms AFOracleTraceAggregate.suppliedCheck_primrec
#print axioms AFOracleTraceAggregate.encodedCheck_primrec
#print axioms AFOracleTraceAggregate.numericQueryCheck_eq_encodedCheck
