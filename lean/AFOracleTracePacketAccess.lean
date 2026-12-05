import AFOracleTraceAggregate

/-!
Numerical packet access for oracle trace verification.  Every atomic shape
test is primitive recursive.  A candidate answer number is authenticated by
bounded pointwise checks, each involving at most one tape read.
-/

namespace AFOracleTracePacketAccess

open AFRelativeJump AFKBQueryComputability AFOracleTraceMachine AFOracleTraceArithmetic
open AFOracleTraceAggregate

abbrev Triple := ℕ × ℕ × ℕ
abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-- Outer none means out-of-bounds; inner none means a real trace position
where the local rule requires no tape answer. -/
def requestAt (p : Triple) : Option (Option ℕ) :=
  (requests p.1 p.2.1)[p.2.2]?

def requestNone (p : Triple) : Bool := decide (requestAt p = some none)

def requestSome (p : Quad) : Bool :=
  decide (requestAt (p.1, p.2.1, p.2.2.1) = some (some p.2.2.2))

def answerAt (p : ℕ × ℕ) : Option ℕ := (traceStates p.1)[p.2]?

def answerAtEq (p : Triple) : Bool := decide (answerAt (p.1, p.2.1) = some p.2.2)

def answerLengthEq (p : ℕ × ℕ) : Bool := decide ((traceStates p.1).length = p.2)

theorem requestAt_primrec : Primrec requestAt :=
  Primrec.list_getElem?.comp (requests_primrec.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

theorem requestNone_primrec : Primrec requestNone :=
  (Primrec.eq.comp requestAt_primrec (Primrec.const (some none))).decide

theorem requestSome_primrec : Primrec requestSome :=
  (Primrec.eq.comp
    (requestAt_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.option_some.comp (Primrec.option_some.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).decide

theorem answerAt_primrec : Primrec answerAt :=
  Primrec.list_getElem?.comp (traceStates_primrec.comp Primrec.fst) Primrec.snd

theorem answerAtEq_primrec : Primrec answerAtEq :=
  (Primrec.eq.comp (answerAt_primrec.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))).decide

theorem answerLengthEq_primrec : Primrec answerLengthEq :=
  (Primrec.eq.comp (Primrec.list_length.comp (traceStates_primrec.comp Primrec.fst))
    Primrec.snd).decide

theorem requestAt_outOfBounds {n z i : ℕ} (hi : n ≤ i) :
    requestAt (n,z,i) = none := by
  apply List.getElem?_eq_none_iff.mpr
  simpa [requests] using hi

theorem requestAt_inBounds {n z i : ℕ} (hi : i < n) :
    requestAt (n,z,i) = some (rawAddress (traceRead (traceStates z) i)) :=
  requests_at hi

theorem answers_getElem {D : Tape} {n z i : ℕ} (hi : i < n) :
    (answers D n z)[i]? =
      some ((rawAddress (traceRead (traceStates z) i)).elim 0 D) := by
  simp [answers, requests_at hi]

/-- Bounded numerical authentication of an answer packet.  In particular, a
missing outer list entry cannot count as a no-query step. -/
def AnswersMatch (D : Tape) (n z w : ℕ) : Prop :=
  answerLengthEq (w,n) = true ∧ ∀ i, i < n →
    (requestNone (n,z,i) = true ∧ answerAtEq (w,i,0) = true) ∨
    ∃ a v, requestSome (n,z,i,a) = true ∧ answerAtEq (w,i,v) = true ∧ D a = v

theorem answersMatch_inBounds {D : Tape} {n z w i : ℕ}
    (h : AnswersMatch D n z w) (hi : i < n) :
    answerAt (w,i) = some ((rawAddress (traceRead (traceStates z) i)).elim 0 D) := by
  rcases h.2 i hi with ⟨hn,hv⟩ | ⟨a,v,ha,hv,hd⟩
  · have he : requestAt (n,z,i) = some none := of_decide_eq_true hn
    have hraw := Option.some.inj ((requestAt_inBounds hi).symm.trans he)
    have hv' : answerAt (w,i) = some 0 := of_decide_eq_true hv
    simpa [hraw] using hv'
  · have he : requestAt (n,z,i) = some (some a) := of_decide_eq_true ha
    have hraw := Option.some.inj ((requestAt_inBounds hi).symm.trans he)
    have hv' : answerAt (w,i) = some v := of_decide_eq_true hv
    simpa [hraw, hd] using hv'

/-- The pointwise authentication fixes the whole natural answer number, not
merely a decoded prefix or a possibly aliased representation. -/
theorem answersMatch_iff (D : Tape) (n z w : ℕ) :
    AnswersMatch D n z w ↔ w = Encodable.encode (answers D n z) := by
  constructor
  · intro h
    have hw : (traceStates w).length = n := of_decide_eq_true h.1
    have ha := answers_length D n z
    have he : traceStates w = answers D n z := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < n
      · exact (answersMatch_inBounds h hi).trans (answers_getElem hi).symm
      · have h₁ : (traceStates w)[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by omega)
        have h₂ : (answers D n z)[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by omega)
        exact h₁.trans h₂.symm
    have hc : Encodable.encode (traceStates w) = w := Denumerable.encode_ofNat w
    exact hc.symm.trans (congrArg Encodable.encode he)
  · intro h
    subst w
    refine ⟨?_, ?_⟩
    · simp [answerLengthEq, traceStates, answers_length]
    · intro i hi
      have hr := requestAt_inBounds (z := z) hi
      have hv := answers_getElem (D := D) (z := z) hi
      have hdecoded : traceStates (Encodable.encode (answers D n z)) = answers D n z :=
        Denumerable.ofNat_encode _
      cases hd : rawAddress (traceRead (traceStates z) i) with
      | none =>
        apply Or.inl
        constructor
        · exact decide_eq_true (hr.trans (congrArg some hd))
        · apply decide_eq_true
          unfold answerAt
          rw [hdecoded]
          simpa only [hd, Option.elim] using hv
      | some a =>
        refine Or.inr ⟨a, D a, ?_, ?_, rfl⟩
        · exact decide_eq_true (hr.trans (congrArg some hd))
        · apply decide_eq_true
          unfold answerAt
          rw [hdecoded]
          simpa only [hd, Option.elim] using hv

theorem numericQueryCheck_iff_authenticated (D : Tape) (q n v z : ℕ) :
    numericQueryCheck D q n v z = true ↔
      ∃ w, AnswersMatch D n z w ∧ encodedCheck (q,n,v,z,w) = true := by
  rw [numericQueryCheck_eq_encodedCheck]
  constructor
  · intro h
    exact ⟨_, (answersMatch_iff _ _ _ _).mpr rfl, h⟩
  · rintro ⟨w,hw,h⟩
    exact (answersMatch_iff _ _ _ _).mp hw ▸ h

/-- Exact halting interface for arithmetic-language assembly. The only tape
dependence is D a = v inside bounded answer authentication. -/
theorem interpret_dom_iff_authenticated (D : Tape) (q : ℕ) :
    (interpret (asOracle D) q).Dom ↔
      ∃ n v z w, AnswersMatch D n z w ∧ encodedCheck (q,n,v,z,w) = true := by
  rw [interpret_dom_iff_numericQuery]
  constructor
  · rintro ⟨n,v,z,h⟩
    obtain ⟨w,hw,he⟩ := (numericQueryCheck_iff_authenticated D q n v z).mp h
    exact ⟨n,v,z,w,hw,he⟩
  · rintro ⟨n,v,z,w,hw,he⟩
    exact ⟨n,v,z,(numericQueryCheck_iff_authenticated D q n v z).mpr ⟨w,hw,he⟩⟩

theorem jump_negative_iff_no_authenticated (D : Tape) (q : ℕ) :
    jump D q = 0 ↔
      ¬ ∃ n v z w, AnswersMatch D n z w ∧ encodedCheck (q,n,v,z,w) = true := by
  rw [jump_negative_iff, interpret_dom_iff_authenticated]

end AFOracleTracePacketAccess

#print axioms AFOracleTracePacketAccess.requestNone_primrec
#print axioms AFOracleTracePacketAccess.requestSome_primrec
#print axioms AFOracleTracePacketAccess.answerAtEq_primrec
#print axioms AFOracleTracePacketAccess.answerLengthEq_primrec
#print axioms AFOracleTracePacketAccess.answersMatch_iff
#print axioms AFOracleTracePacketAccess.interpret_dom_iff_authenticated
