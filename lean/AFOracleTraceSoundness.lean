import AFOracleTraceMachine

namespace AFOracleTraceMachine

open AFRelativeJump AFKBQueryComputability

set_option backward.isDefEq.respectTransparency false

/-- Search beginning at i. Earlier numbers are treated as automatic failed tests. -/
def seekFrom (p : ℕ →. ℕ) (i : ℕ) : Part ℕ :=
  Nat.rfind fun j => if j < i then Part.some false else (fun v : ℕ => v = 0) <$> p j

theorem seekFrom_zero (p : ℕ →. ℕ) :
    seekFrom p 0 = Nat.rfind (fun j => (fun v : ℕ => v = 0) <$> p j) := by
  simp [seekFrom]

theorem mem_seekFrom (p : ℕ →. ℕ) (i o : ℕ) :
    o ∈ seekFrom p i ↔ i ≤ o ∧ 0 ∈ p o ∧
      ∀ k, i ≤ k → k < o → ∃ v, v ∈ p k ∧ v ≠ 0 := by
  rw [seekFrom, Nat.mem_rfind]
  constructor
  · rintro ⟨ht, hbefore⟩
    have hi : i ≤ o := by
      by_contra hn
      have he : o < i := Nat.lt_of_not_ge hn
      simp [he] at ht
    refine ⟨hi, ?_, ?_⟩
    · simpa [Nat.not_lt.mpr hi, Part.mem_map_iff] using ht
    · intro k hk hko
      simpa [Nat.not_lt.mpr hk, Part.mem_map_iff] using hbefore hko
  · rintro ⟨hi, ht, hbefore⟩
    refine ⟨?_, ?_⟩
    · simpa [Nat.not_lt.mpr hi, Part.mem_map_iff] using ht
    · intro k hko
      by_cases hk : k < i
      · simp [hk]
      · simpa [hk, Part.mem_map_iff] using hbefore k (Nat.le_of_not_gt hk) hko

theorem seekFrom_step (p : ℕ →. ℕ) (i : ℕ) :
    seekFrom p i = (p i).bind (fun v => if v = 0 then Part.some i else seekFrom p (i + 1)) := by
  apply Part.ext
  intro o
  rw [mem_seekFrom, Part.mem_bind_iff]
  constructor
  · rintro ⟨hi, hzero, hprev⟩
    by_cases he : o = i
    · subst o
      exact ⟨0, hzero, by simp⟩
    · have hlt : i < o := by omega
      obtain ⟨v, hv, hn⟩ := hprev i le_rfl hlt
      refine ⟨v, hv, ?_⟩
      rw [ite_eq_right hn, mem_seekFrom]
      exact ⟨Nat.succ_le_of_lt hlt, hzero,
        fun k hk hko => hprev k (Nat.le_trans (Nat.le_succ i) hk) hko⟩
  · rintro ⟨v, hv, ho⟩
    by_cases hz : v = 0
    · subst v
      have he : o = i := by simpa using ho
      subst o
      exact ⟨le_rfl, hv, fun _ hk hko => (Nat.not_lt_of_ge hk hko).elim⟩
    · rw [ite_eq_right hz, mem_seekFrom] at ho
      obtain ⟨hi, hzero, hprev⟩ := ho
      refine ⟨Nat.le_trans (Nat.le_succ i) hi, hzero, ?_⟩
      intro k hk hko
      by_cases he : k = i
      · subst k
        exact ⟨v, hv, hz⟩
      · exact hprev k (by omega) hko

def trial (D : Tape) (p : Code) (a i : ℕ) : Part ℕ :=
  eval (asOracle D) p (Nat.pair a i)

def resume (D : Tape) : List Frame → ℕ →. ℕ
  | [], v => Part.some v
  | .pairLeft q n :: k, v => (eval (asOracle D) q n).bind
      (fun b => resume D k (Nat.pair v b))
  | .pairRight a :: k, v => resume D k (Nat.pair a v)
  | .comp p :: k, v => (eval (asOracle D) p v).bind (resume D k)
  | .prec q a i :: k, v => (eval (asOracle D) q (Nat.pair a (Nat.pair i v))).bind (resume D k)
  | .seek p a i :: k, v =>
    (if v = 0 then Part.some i else seekFrom (trial D p a) (i + 1)).bind (resume D k)

def denote (D : Tape) : State → Part ℕ
  | .call p n k => (eval (asOracle D) p n).bind (resume D k)
  | .ret v k => resume D k v

/-- Every verified machine step preserves the actual partial result. -/
theorem step_sound (D : Tape) {s t : State} (h : step D s = some t) :
    denote D s = denote D t := by
  cases s with
  | call p n k =>
    have he : stepCall D p n k = t := Option.some.inj h
    subst t
    cases p with
    | zero => exact Part.bind_some 0 (resume D k)
    | succ | left | right | oracle =>
      simp [stepCall, denote, eval, asOracle]
    | pair p q =>
      simp [stepCall, denote, eval, resume, seq_eq_bind_map, Part.bind_assoc]
    | comp p q =>
      simp [stepCall, denote, eval, resume, Part.bind_assoc, Part.bind_eq_bind]
    | prec p q =>
      cases hn : Nat.unpair n with
      | mk a i =>
        cases i <;> simp [stepCall, denote, eval, resume, hn, Nat.unpair_pair, Part.bind_assoc]
    | rfind p =>
      change (Nat.rfind (fun i => (fun v : ℕ => v = 0) <$> trial D p n i)).bind (resume D k) =
        (trial D p n 0).bind (resume D (.seek p n 0 :: k))
      rw [← seekFrom_zero, seekFrom_step _ 0, Part.bind_assoc]
      rfl
  | ret v k =>
    cases k with
    | nil => simp [step, stepReturn] at h
    | cons f k =>
      cases f with
      | pairLeft | pairRight | comp | prec =>
        simp only [step, stepReturn, Option.some.injEq] at h
        subst t
        rfl
      | seek p a i =>
        by_cases hv : v = 0
        · have he : State.ret i k = t := by simpa [step, stepReturn, hv] using h
          subst t
          simp [denote, resume, hv]
        · have he : State.call p (Nat.pair a (i + 1)) (.seek p a (i + 1) :: k) = t := by
            simpa [step, stepReturn, hv] using h
          subst t
          simp only [denote, resume, ite_eq_right hv]
          rw [seekFrom_step (trial D p a) (i + 1), Part.bind_assoc]
          rfl

theorem run_sound (D : Tape) (n : ℕ) {s t : State} (h : run D n s = some t) :
    denote D s = denote D t := by
  induction n generalizing t with
  | zero => exact congrArg (denote D) (Option.some.inj h)
  | succ n ih =>
    obtain ⟨u, hu, hs⟩ := Option.bind_eq_some_iff.mp h
    exact (ih hu).trans (step_sound D hs)

theorem trace_sound (D r : Tape) (n : ℕ) (p : Code) (a v : ℕ)
    (h : ValidTrace D r n (.call p a []) (.ret v [])) : v ∈ eval (asOracle D) p a := by
  have he := run_sound D n ((validTrace_iff_run D n _ _).mp ⟨r, h⟩)
  change ((eval (asOracle D) p a).bind Part.some) = Part.some v at he
  rw [Part.bind_some_right] at he
  exact Part.eq_some_iff.mp he

end AFOracleTraceMachine

#print axioms AFOracleTraceMachine.step_sound
#print axioms AFOracleTraceMachine.trace_sound
