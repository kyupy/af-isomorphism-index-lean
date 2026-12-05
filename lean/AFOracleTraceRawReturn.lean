import AFOracleTraceReturn

/-!
Raw saved stack validation. A successful frame/list decode reencodes to
the original raw number, so a raw return never needs a separate normalizer.
Its arithmetic guard is parameterized by the canonical AST-name test.
-/

namespace AFOracleTraceRawReturn

open AFRelativeJump AFOracleTraceMachine AFOracleTraceArithmetic AFOracleTraceReturn

private theorem decode_index_exact {n : ℕ} {p : Code} (h : decode n = some p) :
    index p = n := by
  unfold decode at h
  cases hf : decodeFuel (Nat.unpair n).1 (Nat.unpair n).2 with
  | none => simp [hf] at h
  | some c =>
    simp [hf] at h
    exact h.2

private theorem some_from_map {α β : Type} {o : Option α} {f : α → β}
    {b : β} (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem frame_pair_sound (t b : ℕ) {f : Frame}
    (h : frameDecode (Nat.pair t b) = some f) : frameCode f = Nat.pair t b := by
  by_cases ht : t < 5
  · have hs : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · have hm : (decode (Nat.unpair b).1).map (fun p => Frame.pairLeft p (Nat.unpair b).2)
          = some f := by
        simpa only [frameDecode, Nat.unpair_pair] using h
      obtain ⟨p, hp, rfl⟩ := some_from_map hm
      simp [frameCode, decode_index_exact hp]
    · have he : Frame.pairRight b = f := by
        simpa only [frameDecode, Nat.unpair_pair, Option.some.injEq] using h
      subst f
      rfl
    · have hm : (decode b).map Frame.comp = some f := by
        simpa only [frameDecode, Nat.unpair_pair] using h
      obtain ⟨p, hp, rfl⟩ := some_from_map hm
      simp [frameCode, decode_index_exact hp]
    · have hm : (decode (Nat.unpair b).1).map (fun p => Frame.prec p
          (Nat.unpair (Nat.unpair b).2).1 (Nat.unpair (Nat.unpair b).2).2) = some f := by
        simpa only [frameDecode, Nat.unpair_pair] using h
      obtain ⟨p, hp, rfl⟩ := some_from_map hm
      simp [frameCode, decode_index_exact hp]
    · have hm : (decode (Nat.unpair b).1).map (fun p => Frame.seek p
          (Nat.unpair (Nat.unpair b).2).1 (Nat.unpair (Nat.unpair b).2).2) = some f := by
        simpa only [frameDecode, Nat.unpair_pair] using h
      obtain ⟨p, hp, rfl⟩ := some_from_map hm
      simp [frameCode, decode_index_exact hp]
  · have he : t = (t - 5) + 5 := by omega
    rw [he] at h
    simp [frameDecode, Nat.unpair_pair] at h

theorem frameDecode_sound {x : ℕ} {f : Frame} (h : frameDecode x = some f) :
    frameCode f = x := by
  simpa only [Nat.pair_unpair] using
    frame_pair_sound (Nat.unpair x).1 (Nat.unpair x).2 (f := f)
      (by simpa only [Nat.pair_unpair] using h)

theorem frameDecode_iff {x : ℕ} {f : Frame} : frameDecode x = some f ↔ frameCode f = x :=
  ⟨frameDecode_sound, fun h => h ▸ frameDecode_code f⟩

theorem stackDecode_sound {x : ℕ} {k : List Frame}
    (h : Encodable.decode x = some k) : Encodable.encode k = x := by
  induction x using Nat.strong_induction_on generalizing k with
  | ind x ih =>
    cases x with
    | zero =>
      have hk : [] = k := by simpa using h
      subst k
      rfl
    | succ n =>
      rw [Encodable.decode_list_succ] at h
      let a := (Nat.unpair n).1
      let d := (Nat.unpair n).2
      change ((List.cons <$> frameDecode a) <*> Encodable.decode (α := List Frame) d) =
        some k at h
      cases hf : frameDecode a with
      | none =>
        rw [hf] at h
        change (none : Option (List Frame)) = some k at h
        cases h
      | some f =>
        cases hk : Encodable.decode (α := List Frame) d with
        | none =>
          rw [hf, hk] at h
          change (none : Option (List Frame)) = some k at h
          cases h
        | some l =>
          have he : f :: l = k := by simpa [hf, hk] using h
          subst k
          have hd : Encodable.encode l = d :=
            ih d (Nat.lt_succ_of_le (Nat.unpair_right_le n)) hk
          rw [encode_cons, frameDecode_sound hf, hd]
          simp [push, a, d]

theorem stackDecode_iff {x : ℕ} {k : List Frame} :
    Encodable.decode x = some k ↔ Encodable.encode k = x :=
  ⟨stackDecode_sound, fun h => h ▸ Encodable.encodek k⟩

abbrev ASTGuard := ℕ → Bool

def ASTGuardCorrect (valid : ASTGuard) : Prop :=
  ∀ n, valid n = (decode n).isSome

def frameGuard (valid : ASTGuard) (f : ℕ) : Bool :=
  let t := (Nat.unpair f).1
  let b := (Nat.unpair f).2
  let p := (Nat.unpair b).1
  if t = 0 then valid p
  else if t = 1 then true
  else if t = 2 then valid b
  else if t = 3 then valid p
  else if t = 4 then valid p
  else false

theorem frameGuard_primrec {valid : ASTGuard} (hv : Primrec valid) :
    Primrec (frameGuard valid) := by
  have ht (j : ℕ) : PrimrecPred (fun f : ℕ => (Nat.unpair f).1 = j) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const j)
  have hb := Primrec.snd.comp Primrec.unpair
  have hbody := hv.comp hb
  have hp := hv.comp (Primrec.fst.comp (Primrec.unpair.comp hb))
  exact Primrec.ite (ht 0) hp (Primrec.ite (ht 1) (Primrec.const true)
    (Primrec.ite (ht 2) hbody (Primrec.ite (ht 3) hp
      (Primrec.ite (ht 4) hp (Primrec.const false)))))

private theorem frameGuard_pair {valid : ASTGuard} (hv : ASTGuardCorrect valid) (t b : ℕ) :
    frameGuard valid (Nat.pair t b) = (frameDecode (Nat.pair t b)).isSome := by
  by_cases ht : t < 5
  · have hs : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [frameGuard, frameDecode, Nat.unpair_pair] <;> apply hv
  · have he : t = (t - 5) + 5 := by omega
    have h0 : t ≠ 0 := by omega
    have h1 : t ≠ 1 := by omega
    have h2 : t ≠ 2 := by omega
    have h3 : t ≠ 3 := by omega
    have h4 : t ≠ 4 := by omega
    simp only [frameGuard, Nat.unpair_pair, ite_eq_right h0, ite_eq_right h1,
      ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    rw [he]
    simp [frameDecode, Nat.unpair_pair]

theorem frameGuard_correct {valid : ASTGuard} (hv : ASTGuardCorrect valid) (x : ℕ) :
    frameGuard valid x = (frameDecode x).isSome := by
  simpa only [Nat.pair_unpair] using frameGuard_pair hv (Nat.unpair x).1 (Nat.unpair x).2

def stackGuard (valid : ASTGuard) (x : ℕ) : Bool :=
  (Denumerable.ofNat (List ℕ) x).all (frameGuard valid)

theorem stackGuard_primrec {valid : ASTGuard} (hv : Primrec valid) :
    Primrec (stackGuard valid) :=
  Primrec.list_all (Primrec.ofNat (List ℕ))
    ((frameGuard_primrec hv).comp₂ Primrec₂.right)

theorem stackGuard_correct {valid : ASTGuard} (hv : ASTGuardCorrect valid) (x : ℕ) :
    stackGuard valid x = (Encodable.decode (α := List Frame) x).isSome := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [stackGuard]
    | succ n =>
      have he : stackGuard valid (n + 1) =
          (frameGuard valid (Nat.unpair n).1 && stackGuard valid (Nat.unpair n).2) := by
        simp [stackGuard, Denumerable.list_ofNat_succ]
      rw [he, frameGuard_correct hv, ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n)),
        Encodable.decode_list_succ]
      change ((frameDecode (Nat.unpair n).1).isSome &&
          (Encodable.decode (α := List Frame) (Nat.unpair n).2).isSome) =
        (((· :: ·) <$> frameDecode (Nat.unpair n).1) <*>
          Encodable.decode (α := List Frame) (Nat.unpair n).2).isSome
      cases frameDecode (Nat.unpair n).1 <;>
        cases Encodable.decode (α := List Frame) (Nat.unpair n).2 <;> rfl

/-- Pure numeric return branch on a raw state. Malformed stacks are rejected,
and a successful raw stack number is passed to the old return rule unchanged. -/
def rawReturnCheck (valid : ASTGuard) (x y : ℕ) : Bool :=
  if rawTag x = 1 then
    stackGuard valid (rawHeader x).2 &&
      numericReturnCheck ((rawHeader x).1, (rawHeader x).2, y)
  else false

theorem rawReturnCheck_primrec {valid : ASTGuard} (hv : Primrec valid) :
    Primrec₂ (rawReturnCheck valid) := by
  have hx : Primrec (@Prod.fst ℕ ℕ) := Primrec.fst
  have hy : Primrec (@Prod.snd ℕ ℕ) := Primrec.snd
  have ht : Primrec rawTag := Primrec.fst.comp Primrec.unpair
  have hh := rawHeader_primrec.comp hx
  have ha := Primrec.fst.comp hh
  have hk := Primrec.snd.comp hh
  have hg := (stackGuard_primrec hv).comp hk
  have hr := numericReturnCheck_primrec.comp (ha.pair (hk.pair hy))
  exact Primrec.ite (Primrec.eq.comp (ht.comp hx) (Primrec.const 1))
    (Primrec.and.comp hg hr) (Primrec.const false)

theorem answerCheck_raw_return {valid : ASTGuard} (hv : ASTGuardCorrect valid)
    {x : ℕ} (ht : rawTag x = 1) (answer y : ℕ) :
    answerCheck x answer y = rawReturnCheck valid x y := by
  have ht' : (Nat.unpair x).1 = 1 := ht
  have hd : stateDecode x =
      (Encodable.decode (α := List Frame) (rawHeader x).2).map
        (fun k => State.ret (rawHeader x).1 k) := by
    simp only [stateDecode, rawHeader, ht']
  cases hs : Encodable.decode (α := List Frame) (rawHeader x).2 with
  | none =>
    have hv' : stackGuard valid (rawHeader x).2 = false := by
      rw [stackGuard_correct hv, hs]
      rfl
    simp [answerCheck, localCheck, stepCode, rawReturnCheck, ht, hv', hd, hs]
  | some k =>
    have he : stateDecode x = some (.ret (rawHeader x).1 k) := by
      simp [hd, hs]
    rw [answerCheck_eq_numericReturnCheck he, stackDecode_sound hs]
    simp [rawReturnCheck, ht, stackGuard_correct hv, hs]

end AFOracleTraceRawReturn

#print axioms AFOracleTraceRawReturn.frameDecode_iff
#print axioms AFOracleTraceRawReturn.stackDecode_iff
#print axioms AFOracleTraceRawReturn.rawReturnCheck_primrec
#print axioms AFOracleTraceRawReturn.answerCheck_raw_return
