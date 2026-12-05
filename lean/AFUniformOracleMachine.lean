import AFRelativeJump

/-! A single uniform project oracle code for a machine with primitive-recursive
state initialization, query address, response-dependent update and Boolean
halt/accept tests. No compilation of any particular presentation protocol. -/
namespace AFUniformOracleMachine

open AFRelativeJump AFKBQueryComputability

abbrev Oracle := ℕ → ℕ

@[simp] private theorem bind_some' {α β : Type} (a : α) (f : α → Part β) :
    (Part.some a >>= f) = f a := Part.bind_some a f

@[simp] private theorem pure_seq' {α β : Type} (f : α → β) (p : Part α) :
    (Part.some f <*> p : Part β) = p.map f := by
  change (pure f <*> p : Part β) = _
  rw [pure_seq]
  rfl

private theorem eval_comp (D : ℕ →. ℕ) (p q : Code) (a : ℕ) :
    eval D (.comp p q) a = (eval D q a).bind (fun x => eval D p x) := rfl

private theorem eval_pair (D : ℕ →. ℕ) (p q : Code) (a : ℕ) :
    eval D (.pair p q) a = (Part.map Nat.pair (eval D p a) <*> eval D q a) := rfl

private theorem eval_prec_zero (D : ℕ →. ℕ) (p q : Code) (a : ℕ) :
    eval D (.prec p q) (Nat.pair a 0) = eval D p a := by
  simp only [eval,Nat.unpair_pair]; rfl

private theorem eval_prec_succ (D : ℕ →. ℕ) (p q : Code) (a n : ℕ) :
    eval D (.prec p q) (Nat.pair a (n+1)) =
      (eval D (.prec p q) (Nat.pair a n)).bind
        (fun s => eval D q (Nat.pair a (Nat.pair n s))) := by
  simp only [eval,Nat.unpair_pair]; rfl

private theorem eval_rfind (D : ℕ →. ℕ) (p : Code) (a : ℕ) :
    eval D (.rfind p) a =
      Nat.rfind (fun n => Part.map (fun m => decide (m = 0)) (eval D p (Nat.pair a n))) := rfl

private theorem eval_right (D : ℕ →. ℕ) (a : ℕ) : eval D .right a = Part.some a.unpair.2 := rfl
private theorem eval_oracle (D : ℕ →. ℕ) (a : ℕ) : eval D .oracle a = D a := rfl

theorem pure_code_exists {f : ℕ → ℕ} (h : Nat.Primrec f) :
    ∃ c : Code, ∀ D : ℕ →. ℕ, ∀ a, eval D c a = Part.some (f a) := by
  induction h with
  | zero => exact ⟨.zero, fun _ _ => rfl⟩
  | succ => exact ⟨.succ, fun _ _ => rfl⟩
  | left => exact ⟨.left, fun _ _ => rfl⟩
  | right => exact ⟨.right, fun _ _ => rfl⟩
  | pair _ _ ihf ihg =>
    obtain ⟨p,hp⟩ := ihf
    obtain ⟨q,hq⟩ := ihg
    exact ⟨.pair p q, fun D a => by simp [eval,hp,hq]⟩
  | comp _ _ ihf ihg =>
    obtain ⟨p,hp⟩ := ihf
    obtain ⟨q,hq⟩ := ihg
    exact ⟨.comp p q, fun D a => by rw [eval_comp,hq,Part.bind_some,hp]⟩
  | @prec f g _ _ ihf ihg =>
    obtain ⟨p,hp⟩ := ihf
    obtain ⟨q,hq⟩ := ihg
    refine ⟨.prec p q, fun D a => ?_⟩
    have aux (z n : ℕ) :
        eval D (.prec p q) (Nat.pair z n) =
          Part.some (n.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))) := by
      induction n with
      | zero => rw [eval_prec_zero,hp]; rfl
      | succ n ih => rw [eval_prec_succ,ih,Part.bind_some,hq]
    simpa only [Nat.pair_unpair,Nat.unpaired] using aux a.unpair.1 a.unpair.2

structure Machine where
  init : ℕ → ℕ
  address : ℕ → ℕ
  step : ℕ → ℕ → ℕ
  halt : ℕ → Bool
  accept : ℕ → Bool

structure Effective (M : Machine) : Prop where
  init : Primrec M.init
  address : Primrec M.address
  step : Primrec₂ M.step
  halt : Primrec M.halt
  accept : Primrec M.accept

def run (M : Machine) (Z : Oracle) (a : ℕ) : ℕ → ℕ
  | 0 => M.init a
  | n+1 => let s := run M Z a n; M.step s (Z (M.address s))

def bit (b : Bool) : ℕ := bif b then 1 else 0

def haltBit (b : Bool) : ℕ := bif b then 0 else 1

def firstHalt (M : Machine) (Z : Oracle) (a : ℕ) : Part ℕ :=
  Nat.rfind (fun n => Part.some (M.halt (run M Z a n)))

def output (M : Machine) (Z : Oracle) (a : ℕ) : Part ℕ :=
  (firstHalt M Z a).map (fun n => bit (M.accept (run M Z a n)))

def identity : Code := .pair .left .right

def stateOf : Code := .comp .right .right

def transition (address step : Code) : Code :=
  .comp step (.pair stateOf (.comp .oracle (.comp address stateOf)))

def runCode (init address step : Code) : Code := .prec init (transition address step)

def outputCode (run testHalt testAccept : Code) : Code :=
  .comp testAccept (.comp run (.pair identity (.rfind (.comp testHalt run))))

private theorem run_code_correct (M : Machine) (ci ca cs : Code)
    (hi : ∀ D a, eval D ci a = Part.some (M.init a))
    (ha : ∀ D a, eval D ca a = Part.some (M.address a))
    (hs : ∀ D a, eval D cs a = Part.some (M.step a.unpair.1 a.unpair.2)) (Z : Oracle)
    (a n : ℕ) :
    eval (asOracle Z) (runCode ci ca cs) (Nat.pair a n) = Part.some (run M Z a n) := by
  unfold runCode
  induction n with
  | zero => rw [eval_prec_zero,hi]; rfl
  | succ n ih =>
    rw [eval_prec_succ,ih,Part.bind_some]
    simp only [transition,stateOf,eval_comp,eval_pair,eval_right,eval_oracle,Nat.unpair_pair,
      Part.bind_some,Part.map_some,pure_seq',ha,hs,asOracle,run]

private theorem bit_primrec : Primrec bit :=
  Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)

private theorem haltBit_primrec : Primrec haltBit :=
  Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)

theorem uniform_code (M : Machine) (h : Effective M) :
    ∃ c : Code, ∀ (Z : Oracle) a, eval (asOracle Z) c a = output M Z a := by
  obtain ⟨ci,hi⟩ := pure_code_exists (Primrec.nat_iff.mp h.init)
  obtain ⟨ca,ha⟩ := pure_code_exists (Primrec.nat_iff.mp h.address)
  obtain ⟨cs,hs⟩ := pure_code_exists (Primrec.nat_iff.mp
    (h.step.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨ch,hh⟩ := pure_code_exists (Primrec.nat_iff.mp (haltBit_primrec.comp h.halt))
  obtain ⟨cb,hb⟩ := pure_code_exists (Primrec.nat_iff.mp (bit_primrec.comp h.accept))
  let R := runCode ci ca cs
  have hR (Z : Oracle) (a n : ℕ) : eval (asOracle Z) R (Nat.pair a n) =
      Part.some (run M Z a n) := run_code_correct M ci ca cs hi ha hs Z a n
  refine ⟨outputCode R ch cb, fun Z a => ?_⟩
  have hf : eval (asOracle Z) (.rfind (.comp ch R)) a = firstHalt M Z a := by
    rw [eval_rfind,firstHalt]
    congr 1
    funext n
    rw [eval_comp,hR,Part.bind_some,hh,Part.map_some]
    cases M.halt (run M Z a n) <;> rfl
  have hid : eval (asOracle Z) identity a = Part.some a := by
    simp [identity,eval]
  simp only [outputCode,eval_comp,eval_pair,hid,hf,Part.map_some,pure_seq',output]
  simp only [Part.bind_map,hR,hb,Part.bind_some_eq_map,Part.map_map,Function.comp_def]

theorem accepts_iff (M : Machine) (Z : Oracle) (a : ℕ) :
    1 ∈ output M Z a ↔ ∃ n,
      M.halt (run M Z a n) = true ∧
      (∀ j, j < n → M.halt (run M Z a j) = false) ∧
      M.accept (run M Z a n) = true := by
  simp only [output,Part.mem_map_iff]
  apply exists_congr
  intro n
  have hn : n ∈ firstHalt M Z a ↔
      M.halt (run M Z a n) = true ∧ ∀ j, j < n → M.halt (run M Z a j) = false := by
    constructor
    · intro h
      have hh := Nat.mem_rfind.mp h
      exact ⟨(Part.mem_some_iff.mp hh.1).symm,fun _ hj => (Part.mem_some_iff.mp (hh.2 hj)).symm⟩
    · rintro ⟨hh,hs⟩
      exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr hh.symm,
        fun {j} hj => Part.mem_some_iff.mpr (hs j hj).symm⟩
  rw [hn]
  cases M.accept (run M Z a n) <;> simp [bit]

theorem uniform_boolean (M : Machine) (h : Effective M)
    (total : ∀ (Z : Oracle) a, ∃ n, M.halt (run M Z a n) = true) :
    ∃ c : Code, ∀ (Z : Oracle) a,
      ∃ b : Bool, eval (asOracle Z) c a = Part.some (bit b) ∧
        (b = true ↔ ∃ n, M.halt (run M Z a n) = true ∧
          (∀ j, j < n → M.halt (run M Z a j) = false) ∧
          M.accept (run M Z a n) = true) := by
  obtain ⟨c,hc⟩ := uniform_code M h
  refine ⟨c, fun Z a => ?_⟩
  have ht := total Z a
  let n := Nat.find ht
  have hf : n ∈ firstHalt M Z a := by
    refine Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec ht).symm, fun {j} hj => ?_⟩
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min ht hj)).symm
  have hout : bit (M.accept (run M Z a n)) ∈ output M Z a :=
    Part.mem_map _ hf
  have he : eval (asOracle Z) c a = Part.some (bit (M.accept (run M Z a n))) :=
    (hc Z a).trans (Part.eq_some_iff.mpr hout)
  refine ⟨_,he,?_⟩
  rw [← accepts_iff,← hc,he,Part.mem_some_iff]
  cases M.accept (run M Z a n) <;> simp [bit]

/-- Interface for a particular finite-query test. The one code is chosen
before the oracle, the input and the challenge. -/
theorem uniform_boolean_test (M : Machine) (h : Effective M) (T : Oracle → ℕ → ℕ → Bool)
    (correct : ∀ Z e n, output M Z (Nat.pair e n) = Part.some (bit (T Z e n))) :
    ∃ c : Code, ∀ Z e n, (1 ∈ eval (asOracle Z) c (Nat.pair e n)) ↔ T Z e n = true := by
  obtain ⟨c,hc⟩ := uniform_code M h
  refine ⟨c,fun Z e n => ?_⟩
  rw [hc,correct,Part.mem_some_iff]
  cases T Z e n <;> simp [bit]

end AFUniformOracleMachine

#print axioms AFUniformOracleMachine.pure_code_exists
#print axioms AFUniformOracleMachine.uniform_code
#print axioms AFUniformOracleMachine.accepts_iff
#print axioms AFUniformOracleMachine.uniform_boolean
#print axioms AFUniformOracleMachine.uniform_boolean_test
