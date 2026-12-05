import AFOracleTraceRawReturn

/-!
Primitive-recursive recognition of canonical AST numbers by a bounded
bottom-up table. The table never interprets oracle behavior.
-/

namespace AFOracleASTGuard

open AFRelativeJump AFOracleTraceRawReturn

abbrev Hist := List (Option ℕ)

def prior (x : ℕ × Hist) (c : ℕ) : Option ℕ :=
  if c < x.1 then (x.2[x.1 - (c + 1)]?).getD none else none

theorem prior_primrec : Primrec₂ prior := by
  have hr : Primrec (fun x : (ℕ × Hist) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun x : (ℕ × Hist) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun x : (ℕ × Hist) × ℕ => x.2) := Primrec.snd
  exact Primrec.ite (Primrec.nat_lt.comp hc hr)
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp ht (Primrec.nat_sub.comp hr (Primrec.succ.comp hc)))
      (Primrec.const none)) (Primrec.const none)

def combine (a b : Option ℕ) : Option ℕ :=
  a.bind (fun x => b.map (fun y => max x y + 1))

theorem combine_primrec : Primrec₂ combine := by
  change Primrec (fun a : Option ℕ × Option ℕ => a.1.bind
    (fun x => a.2.map (fun y => max x y + 1)))
  refine Primrec.option_bind Primrec.fst ?_
  have hb : Primrec (fun q : (Option ℕ × Option ℕ) × ℕ => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hf : Primrec₂ (fun (q : (Option ℕ × Option ℕ) × ℕ) (y : ℕ) => max q.2 y + 1) :=
    Primrec.succ.comp₂ (Primrec.nat_max.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  exact (Primrec.option_map hb hf).to₂

def remember (r : ℕ) (ts : Hist) : Option ℕ :=
  let t := (Nat.unpair r).1
  let b := (Nat.unpair r).2
  if t ≤ 4 then
    if b = 0 then some 1 else none
  else if t ≤ 7 then
    combine (prior (r, ts) (Nat.unpair b).1) (prior (r, ts) (Nat.unpair b).2)
  else if t = 8 then (prior (r, ts) b).map Nat.succ
  else none

theorem remember_primrec : Primrec₂ remember := by
  have h : Primrec (fun x : ℕ × Hist => Nat.unpair x.1) :=
    Primrec.unpair.comp Primrec.fst
  have ht := Primrec.fst.comp h
  have hb := Primrec.snd.comp h
  have hu := Primrec.unpair.comp hb
  have hL := prior_primrec.comp Primrec.id (Primrec.fst.comp hu)
  have hR := prior_primrec.comp Primrec.id (Primrec.snd.comp hu)
  have hU := prior_primrec.comp Primrec.id hb
  exact Primrec.ite (Primrec.nat_le.comp ht (Primrec.const 4))
    (Primrec.ite (Primrec.eq.comp hb (Primrec.const 0))
      (Primrec.const (some 1)) (Primrec.const none))
    (Primrec.ite (Primrec.nat_le.comp ht (Primrec.const 7))
      (combine_primrec.comp hL hR)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 8))
        ((Primrec.option_map₁ Primrec.succ).comp hU) (Primrec.const none)))

def history : ℕ → Hist :=
  Nat.rec [] (fun r ts => remember r ts :: ts)

theorem history_primrec : Primrec history :=
  Primrec.nat_rec₁ [] (Primrec.list_cons.comp₂ remember_primrec Primrec₂.right)

def validDepth (r : ℕ) : Option ℕ := remember r (history r)

theorem validDepth_primrec : Primrec validDepth :=
  remember_primrec.comp Primrec.id history_primrec

/-- The table is newest first. Looking up a strictly earlier raw number
returns its exact entry, without evaluating the AST or looking up a tape. -/
theorem prior_history {c r : ℕ} (h : c < r) :
    prior (r, history r) c = validDepth c := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : c = r
    · subst c
      simp [prior, history, validDepth]
    · have hc : c < r := by omega
      have hi : r + 1 - (c + 1) = (r - (c + 1)) + 1 := by omega
      simpa [prior, history, h, hc, hi] using ih hc

theorem payload_lt {t : ℕ} (b : ℕ) (ht : 0 < t) : b < Nat.pair t b :=
  lt_of_le_of_lt (Nat.right_le_pair 0 b) (Nat.pair_lt_pair_left b ht)

theorem left_child_lt {t : ℕ} (a b : ℕ) (ht : 0 < t) :
    a < Nat.pair t (Nat.pair a b) :=
  lt_of_le_of_lt (Nat.left_le_pair a b) (payload_lt _ ht)

theorem right_child_lt {t : ℕ} (a b : ℕ) (ht : 0 < t) :
    b < Nat.pair t (Nat.pair a b) :=
  lt_of_le_of_lt (Nat.right_le_pair a b) (payload_lt _ ht)

theorem validDepth_atom {t : ℕ} (b : ℕ) (ht : t ≤ 4) :
    validDepth (Nat.pair t b) = if b = 0 then some 1 else none := by
  simp [validDepth, remember, Nat.unpair_pair, ht]

theorem validDepth_binary {t : ℕ} (a b : ℕ) (hlo : 5 ≤ t) (hhi : t ≤ 7) :
    validDepth (Nat.pair t (Nat.pair a b)) = combine (validDepth a) (validDepth b) := by
  have ht : 0 < t := by omega
  have h4 : ¬t ≤ 4 := by omega
  conv_lhs => unfold validDepth
  simp only [remember, Nat.unpair_pair, ite_eq_right h4, ite_eq_left hhi,
    prior_history (left_child_lt a b ht), prior_history (right_child_lt a b ht)]

theorem validDepth_unary (b : ℕ) :
    validDepth (Nat.pair 8 b) = (validDepth b).map Nat.succ := by
  conv_lhs => unfold validDepth
  have hb := prior_history (payload_lt b (by decide : 0 < 8))
  simp [remember, Nat.unpair_pair, hb]

theorem validDepth_index (c : Code) :
    validDepth (rawIndex c) = some (depth c) := by
  induction c with
  | zero | succ | left | right | oracle =>
    rw [rawIndex, validDepth_atom _ (by decide)]
    rfl
  | pair p q hp hq | comp p q hp hq | prec p q hp hq =>
    rw [rawIndex, validDepth_binary _ _ (by decide) (by decide), hp, hq]
    rfl
  | rfind p hp =>
    rw [rawIndex, validDepth_unary, hp]
    rfl

theorem validDepth_sound {r d : ℕ} (hd : validDepth r = some d) :
    ∃ c : Code, rawIndex c = r ∧ depth c = d := by
  induction r using Nat.strong_induction_on generalizing d with
  | ind r ih =>
    let t := (Nat.unpair r).1
    let b := (Nat.unpair r).2
    have er : Nat.pair t b = r := Nat.pair_unpair r
    by_cases h4 : t ≤ 4
    · have he := hd
      rw [← er, validDepth_atom _ h4] at he
      by_cases hb : b = 0
      · have hd' : 1 = d := by simpa [hb] using he
        have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
        rcases ht with e | e | e | e | e
        · exact ⟨.zero, by simpa only [rawIndex, e, hb] using er, hd'⟩
        · exact ⟨.succ, by simpa only [rawIndex, e, hb] using er, hd'⟩
        · exact ⟨.left, by simpa only [rawIndex, e, hb] using er, hd'⟩
        · exact ⟨.right, by simpa only [rawIndex, e, hb] using er, hd'⟩
        · exact ⟨.oracle, by simpa only [rawIndex, e, hb] using er, hd'⟩
      · simp [hb] at he
    · by_cases h7 : t ≤ 7
      · have ht : 0 < t := by omega
        have h5 : 5 ≤ t := by omega
        let l := (Nat.unpair b).1
        let q := (Nat.unpair b).2
        have eb : Nat.pair l q = b := Nat.pair_unpair b
        have hroot : Nat.pair t (Nat.pair l q) = r := by rw [eb, er]
        have hlr : l < r := hroot ▸ left_child_lt l q ht
        have hqr : q < r := hroot ▸ right_child_lt l q ht
        have he : combine (validDepth l) (validDepth q) = some d := by
          rw [← validDepth_binary l q h5 h7, hroot]
          exact hd
        cases hl : validDepth l with
        | none => simp [combine, hl] at he
        | some dl =>
          cases hq : validDepth q with
          | none => simp [combine, hl, hq] at he
          | some dq =>
            have hz : max dl dq + 1 = d := by simpa [combine, hl, hq] using he
            obtain ⟨p, hp, hpd⟩ := ih l hlr hl
            obtain ⟨s, hs, hsd⟩ := ih q hqr hq
            have htag : t = 5 ∨ t = 6 ∨ t = 7 := by omega
            rcases htag with et | et | et
            · exact ⟨.pair p s, by simpa only [rawIndex, hp, hs, et] using hroot,
                by simpa only [depth, hpd, hsd] using hz⟩
            · exact ⟨.comp p s, by simpa only [rawIndex, hp, hs, et] using hroot,
                by simpa only [depth, hpd, hsd] using hz⟩
            · exact ⟨.prec p s, by simpa only [rawIndex, hp, hs, et] using hroot,
                by simpa only [depth, hpd, hsd] using hz⟩
      · by_cases h8 : t = 8
        · have eb : Nat.pair 8 b = r := by simpa only [h8] using er
          have hbr : b < r := eb ▸ payload_lt b (by decide : 0 < 8)
          have he : (validDepth b).map Nat.succ = some d := by
            rw [← validDepth_unary b, eb]
            exact hd
          cases hb : validDepth b with
          | none => simp [hb] at he
          | some db =>
            have hdb : db + 1 = d := by simpa [hb] using he
            obtain ⟨p, hp, hpd⟩ := ih b hbr hb
            exact ⟨.rfind p, by simpa only [rawIndex, hp] using eb,
              by simpa only [depth, hpd] using hdb⟩
        · have he : validDepth (Nat.pair t b) = none := by
            simp [validDepth, remember, Nat.unpair_pair, h4, h7, h8]
          rw [← er, he] at hd
          cases hd

theorem validDepth_iff {r d : ℕ} :
    validDepth r = some d ↔ ∃ c : Code, rawIndex c = r ∧ depth c = d := by
  constructor
  · exact validDepth_sound
  · rintro ⟨p, rfl, rfl⟩
    exact validDepth_index p

private theorem index_of_decode {n : ℕ} {p : Code} (h : decode n = some p) :
    index p = n := by
  unfold decode at h
  cases hf : decodeFuel (Nat.unpair n).1 (Nat.unpair n).2 with
  | none => simp [hf] at h
  | some c =>
    simp [hf] at h
    exact h.2

def canonicalGuard (n : ℕ) : Bool :=
  decide (validDepth (Nat.unpair n).2 = some (Nat.unpair n).1)

theorem canonicalGuard_primrec : Primrec canonicalGuard :=
  (Primrec.eq.comp
    (validDepth_primrec.comp (Primrec.snd.comp Primrec.unpair))
    (Primrec.option_some.comp (Primrec.fst.comp Primrec.unpair))).decide

theorem canonicalGuard_correct : ASTGuardCorrect canonicalGuard := by
  intro n
  apply Bool.eq_iff_iff.mpr
  rw [canonicalGuard, decide_eq_true_eq, validDepth_iff]
  constructor
  · rintro ⟨p, hr, hd⟩
    have he : index p = n := by rw [index, hr, hd, Nat.pair_unpair]
    simp [← he]
  · intro h
    cases hc : decode n with
    | none => simp [hc] at h
    | some p =>
      have he := congrArg Nat.unpair (index_of_decode hc)
      rw [index, Nat.unpair_pair] at he
      exact ⟨p, congrArg Prod.snd he, congrArg Prod.fst he⟩

theorem canonicalRawReturnCheck_primrec : Primrec₂ (rawReturnCheck canonicalGuard) :=
  rawReturnCheck_primrec canonicalGuard_primrec

theorem answerCheck_canonical_raw_return {x : ℕ}
    (ht : AFOracleTraceArithmetic.rawTag x = 1) (v y : ℕ) :
    AFOracleTraceArithmetic.answerCheck x v y = rawReturnCheck canonicalGuard x y :=
  answerCheck_raw_return canonicalGuard_correct ht v y

end AFOracleASTGuard

#print axioms AFOracleASTGuard.validDepth_iff
#print axioms AFOracleASTGuard.canonicalGuard_primrec
#print axioms AFOracleASTGuard.canonicalGuard_correct
#print axioms AFOracleASTGuard.canonicalRawReturnCheck_primrec
#print axioms AFOracleASTGuard.answerCheck_canonical_raw_return
