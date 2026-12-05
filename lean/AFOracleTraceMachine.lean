import AFRelativeJump

/-! A deterministic continuation machine for the relative AST, with natural-coded
states and finite traces. This file checks machine steps, without asserting
a semantic characterization of their termination. -/

namespace AFOracleTraceMachine

open AFRelativeJump

abbrev Tape := ℕ → ℕ

inductive Frame where
  | pairLeft (q : Code) (input : ℕ)
  | pairRight (left : ℕ)
  | comp (p : Code)
  | prec (q : Code) (base iteration : ℕ)
  | seek (p : Code) (input trial : ℕ)

inductive State where
  | call (p : Code) (input : ℕ) (stack : List Frame)
  | ret (value : ℕ) (stack : List Frame)

def stepCall (D : Tape) : Code → ℕ → List Frame → State
  | .zero, _, k => .ret 0 k
  | .succ, n, k => .ret (n + 1) k
  | .left, n, k => .ret (Nat.unpair n).1 k
  | .right, n, k => .ret (Nat.unpair n).2 k
  | .oracle, n, k => .ret (D n) k
  | .pair p q, n, k => .call p n (.pairLeft q n :: k)
  | .comp p q, n, k => .call q n (.comp p :: k)
  | .prec p q, n, k =>
    let a := (Nat.unpair n).1
    match (Nat.unpair n).2 with
    | 0 => .call p a k
    | i + 1 => .call (.prec p q) (Nat.pair a i) (.prec q a i :: k)
  | .rfind p, a, k => .call p (Nat.pair a 0) (.seek p a 0 :: k)

def stepReturn (v : ℕ) : List Frame → Option State
  | [] => none
  | .pairLeft q n :: k => some (.call q n (.pairRight v :: k))
  | .pairRight a :: k => some (.ret (Nat.pair a v) k)
  | .comp p :: k => some (.call p v k)
  | .prec q a i :: k => some (.call q (Nat.pair a (Nat.pair i v)) k)
  | .seek p a i :: k =>
    if v = 0 then some (.ret i k)
    else some (.call p (Nat.pair a (i + 1)) (.seek p a (i + 1) :: k))

def step (D : Tape) : State → Option State
  | .call p n k => some (stepCall D p n k)
  | .ret v k => stepReturn v k

def queryAddress : State → Option ℕ
  | .call .oracle n _ => some n
  | _ => none

/-- The step's complete dependence on its tape is a single explicitly named query. -/
theorem step_local (D E : Tape) (s : State)
    (h : ∀ i, queryAddress s = some i → D i = E i) : step D s = step E s := by
  cases s with
  | ret v k => rfl
  | call p n k =>
    cases p with
    | oracle => simp [step, stepCall, h n rfl]
    | zero | succ | left | right | pair | comp | prec | rfind => rfl

def frameCode : Frame → ℕ
  | .pairLeft q n => Nat.pair 0 (Nat.pair (index q) n)
  | .pairRight a => Nat.pair 1 a
  | .comp p => Nat.pair 2 (index p)
  | .prec q a i => Nat.pair 3 (Nat.pair (index q) (Nat.pair a i))
  | .seek p a i => Nat.pair 4 (Nat.pair (index p) (Nat.pair a i))

def frameDecode (n : ℕ) : Option Frame :=
  let tag := (Nat.unpair n).1
  let v := (Nat.unpair n).2
  let p := (Nat.unpair v).1
  let a := (Nat.unpair v).2
  match tag with
  | 0 => (decode p).map (fun q => .pairLeft q a)
  | 1 => some (.pairRight v)
  | 2 => (decode v).map Frame.comp
  | 3 => (decode p).map (fun q => .prec q (Nat.unpair a).1 (Nat.unpair a).2)
  | 4 => (decode p).map (fun q => .seek q (Nat.unpair a).1 (Nat.unpair a).2)
  | _ => none

theorem frameDecode_code (f : Frame) : frameDecode (frameCode f) = some f := by
  cases f <;> simp [frameDecode, frameCode, Nat.unpair_pair]

instance : Encodable Frame := ⟨frameCode, frameDecode, frameDecode_code⟩

def stateCode : State → ℕ
  | .call p n k => Nat.pair 0 (Nat.pair (index p) (Nat.pair n (Encodable.encode k)))
  | .ret v k => Nat.pair 1 (Nat.pair v (Encodable.encode k))

def stateDecode (n : ℕ) : Option State :=
  let tag := (Nat.unpair n).1
  let v := (Nat.unpair n).2
  let a := (Nat.unpair v).1
  let b := (Nat.unpair v).2
  match tag with
  | 0 => do
    let p ← decode a
    let k ← Encodable.decode (α := List Frame) (Nat.unpair b).2
    pure (.call p (Nat.unpair b).1 k)
  | 1 => (Encodable.decode (α := List Frame) b).map (fun k => .ret a k)
  | _ => none

theorem stateDecode_code (s : State) : stateDecode (stateCode s) = some s := by
  cases s <;> simp [stateDecode, stateCode, Nat.unpair_pair, Encodable.encodek]

theorem stateCode_injective : Function.Injective stateCode := by
  intro a b h
  exact Option.some.inj ((stateDecode_code a).symm.trans
    ((congrArg stateDecode h).trans (stateDecode_code b)))

def stepCode (D : Tape) (x : ℕ) : Option ℕ :=
  (stateDecode x).bind (fun s => (step D s).map stateCode)

def queryCode (x : ℕ) : Option ℕ := (stateDecode x).bind queryAddress

def localCheck (D : Tape) (x y : ℕ) : Bool := decide (stepCode D x = some y)

theorem localCheck_local (D E : Tape) (x y : ℕ)
    (h : ∀ i, queryCode x = some i → D i = E i) :
    localCheck D x y = localCheck E x y := by
  have e : stepCode D x = stepCode E x := by
    unfold stepCode
    cases hdecode : stateDecode x with
    | none => rfl
    | some s =>
      have he : step D s = step E s :=
        step_local D E s (fun i hi => h i (by simpa [queryCode, hdecode] using hi))
      simp [he]
  simp [localCheck, e]

def run (D : Tape) : ℕ → State → Option State
  | 0, s => some s
  | n + 1, s => (run D n s).bind (step D)

theorem run_prefix (D : Tape) {m n : ℕ} {s t : State}
    (hmn : m ≤ n) (h : run D n s = some t) : ∃ v, run D m s = some v := by
  induction n generalizing t with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    exact ⟨t, by simpa [hm] using h⟩
  | succ n ih =>
    by_cases hm : m = n + 1
    · exact ⟨t, by simpa [hm] using h⟩
    · obtain ⟨v, hv, _⟩ := Option.bind_eq_some_iff.mp h
      have hh : m ≤ n := by omega
      exact ih hh hv

/-- A real can supply the state names; only its entries 0 through n are used. -/
def ValidTrace (D r : Tape) (n : ℕ) (s t : State) : Prop :=
  r 0 = stateCode s ∧ r n = stateCode t ∧
    ∀ i, i < n → localCheck D (r i) (r (i + 1)) = true

theorem validTrace_iff_run (D : Tape) (n : ℕ) (s t : State) :
    (∃ r, ValidTrace D r n s t) ↔ run D n s = some t := by
  constructor
  · rintro ⟨r, hr0, hrn, hr⟩
    have aux : ∀ i, i ≤ n → ∃ u, run D i s = some u ∧ stateCode u = r i := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨s, rfl, hr0.symm⟩
      | succ i ih =>
        intro hi
        obtain ⟨u, hu, he⟩ := ih (Nat.le_of_succ_le hi)
        have h : stepCode D (r i) = some (r (i + 1)) :=
          of_decide_eq_true (hr i (Nat.lt_of_succ_le hi))
        rw [← he, stepCode, stateDecode_code] at h
        change (step D u).map stateCode = some (r (i + 1)) at h
        cases hv : step D u with
        | none => simp [hv] at h
        | some v =>
          refine ⟨v, ?_, ?_⟩
          · simpa [run, hu] using hv
          · simpa [hv] using h
    obtain ⟨u, hu, he⟩ := aux n le_rfl
    have hut : u = t := stateCode_injective (he.trans hrn)
    exact hut ▸ hu
  · intro h
    let r (i : ℕ) := ((run D i s).map stateCode).getD 0
    refine ⟨r, by simp [r, run], by simp [r, h], ?_⟩
    intro i hi
    obtain ⟨u, hu⟩ := run_prefix D (Nat.le_of_lt hi) h
    obtain ⟨v, hv⟩ := run_prefix D (Nat.succ_le_of_lt hi) h
    have he : step D u = some v := by simpa [run, hu] using hv
    simp [r, hu, hv, localCheck, stepCode, stateDecode_code, he]

end AFOracleTraceMachine

#print axioms AFOracleTraceMachine.step_local
#print axioms AFOracleTraceMachine.localCheck_local
#print axioms AFOracleTraceMachine.validTrace_iff_run
