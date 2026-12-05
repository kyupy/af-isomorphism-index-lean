import AFOracleTraceSoundness

/-! Exact finite halting certificates for the semantic oracle AST. -/

namespace AFOracleTraceMachine

open AFRelativeJump AFKBQueryComputability

set_option backward.isDefEq.respectTransparency false

theorem run_add (D : Tape) (m n : ℕ) (s : State) :
    run D (m + n) s = (run D m s).bind (run D n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    cases h : run D m s <;> simp [run]
  | succ n ih =>
    change ((run D (m + n) s).bind (step D)) =
      (run D m s).bind (fun a => (run D n a).bind (step D))
    rw [ih, Option.bind_assoc]

def Reaches (D : Tape) (s t : State) : Prop := ∃ n, run D n s = some t

theorem reaches_one {D : Tape} {s t : State} (h : step D s = some t) : Reaches D s t :=
  ⟨1, h⟩

theorem reaches_trans {D : Tape} {s t u : State}
    (h : Reaches D s t) (k : Reaches D t u) : Reaches D s u := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := k
  exact ⟨m + n, by simpa [run_add, hm] using hn⟩

instance (D : Tape) : Trans (Reaches D) (Reaches D) (Reaches D) := ⟨reaches_trans⟩

/-- Structural induction on programs, with finite induction on recursion length and
the number of preceding failed tests in minimization. -/
theorem eval_reaches (D : Tape) (p : Code) (a v : ℕ) (k : List Frame)
    (h : v ∈ eval (asOracle D) p a) : Reaches D (.call p a k) (.ret v k) := by
  induction p generalizing a v k with
  | zero =>
    have hv := Part.mem_some_iff.mp (show v ∈ Part.some 0 from h)
    subst v
    exact reaches_one rfl
  | succ | left | right | oracle =>
    apply reaches_one
    simp [eval, asOracle, Part.mem_some_iff] at h
    subst v
    rfl
  | pair p q hp hq =>
    simp only [eval, seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
      Part.mem_bind_iff, Part.mem_map_iff] at h
    obtain ⟨g, ⟨x, hx, hg⟩, y, hy, he⟩ := h
    subst g
    subst v
    calc
      Reaches D (.call (.pair p q) a k) (.call p a (.pairLeft q a :: k)) := reaches_one rfl
      Reaches D _ (.ret x (.pairLeft q a :: k)) := hp a x _ hx
      Reaches D _ (.call q a (.pairRight x :: k)) := reaches_one rfl
      Reaches D _ (.ret y (.pairRight x :: k)) := hq a y _ hy
      Reaches D _ (.ret (Nat.pair x y) k) := reaches_one rfl
  | comp p q hp hq =>
    simp only [eval, Part.bind_eq_bind, Part.mem_bind_iff] at h
    obtain ⟨x, hx, hv⟩ := h
    calc
      Reaches D (.call (.comp p q) a k) (.call q a (.comp p :: k)) := reaches_one rfl
      Reaches D _ (.ret x (.comp p :: k)) := hq a x _ hx
      Reaches D _ (.call p x k) := reaches_one rfl
      Reaches D _ (.ret v k) := hp x v _ hv
  | prec p q hp hq =>
    have aux : ∀ j b w (l : List Frame),
        w ∈ eval (asOracle D) (.prec p q) (Nat.pair b j) →
        Reaches D (.call (.prec p q) (Nat.pair b j) l) (.ret w l) := by
      intro j
      induction j with
      | zero =>
        intro b w l hw
        have he : w ∈ eval (asOracle D) p b := by simpa [eval, Nat.unpair_pair] using hw
        calc
          Reaches D (.call (.prec p q) (Nat.pair b 0) l) (.call p b l) :=
            reaches_one (by simp [step, stepCall, Nat.unpair_pair])
          Reaches D _ (.ret w l) := hp b w l he
      | succ j ih =>
        intro b w l hw
        have he : w ∈ (eval (asOracle D) (.prec p q) (Nat.pair b j)).bind
            (fun z => eval (asOracle D) q (Nat.pair b (Nat.pair j z))) := by
          simpa [eval, Nat.unpair_pair] using hw
        obtain ⟨x, hx, hw'⟩ := Part.mem_bind_iff.mp he
        calc
          Reaches D (.call (.prec p q) (Nat.pair b (j + 1)) l)
              (.call (.prec p q) (Nat.pair b j) (.prec q b j :: l)) :=
            reaches_one (by simp [step, stepCall, Nat.unpair_pair])
          Reaches D _ (.ret x (.prec q b j :: l)) := ih b x _ hx
          Reaches D _ (.call q (Nat.pair b (Nat.pair j x)) l) := reaches_one rfl
          Reaches D _ (.ret w l) := hq _ w l hw'
    simpa only [Nat.pair_unpair] using
      aux (Nat.unpair a).2 (Nat.unpair a).1 v k (by simpa only [Nat.pair_unpair] using h)
  | rfind p hp =>
    have hs : v ∈ seekFrom (trial D p a) 0 := by
      simpa only [seekFrom_zero, trial, eval] using h
    obtain ⟨_, hz, hbefore⟩ := (mem_seekFrom _ _ _).mp hs
    have searchTail : ∀ l i, i + l = v →
        Reaches D (.call p (Nat.pair a i) (.seek p a i :: k)) (.ret v k) := by
      intro l
      induction l with
      | zero =>
        intro i hi
        have he : i = v := by simpa using hi
        subst i
        calc
          Reaches D (.call p (Nat.pair a v) (.seek p a v :: k)) (.ret 0 (.seek p a v :: k)) :=
            hp _ _ _ hz
          Reaches D _ (.ret v k) := reaches_one (by simp [step, stepReturn])
      | succ l ih =>
        intro i hi
        obtain ⟨x, hx, hn⟩ := hbefore i (Nat.zero_le _) (by omega)
        calc
          Reaches D (.call p (Nat.pair a i) (.seek p a i :: k)) (.ret x (.seek p a i :: k)) :=
            hp _ _ _ hx
          Reaches D _ (.call p (Nat.pair a (i + 1)) (.seek p a (i + 1) :: k)) :=
            reaches_one (by simp [step, stepReturn, hn])
          Reaches D _ (.ret v k) := ih (i + 1) (by omega)
    calc
      Reaches D (.call (.rfind p) a k) (.call p (Nat.pair a 0) (.seek p a 0 :: k)) :=
        reaches_one rfl
      Reaches D _ (.ret v k) := searchTail v 0 (Nat.zero_add _)

theorem eval_iff_trace (D : Tape) (p : Code) (a v : ℕ) :
    v ∈ eval (asOracle D) p a ↔
      ∃ n r, ValidTrace D r n (.call p a []) (.ret v []) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := eval_reaches D p a v [] h
    obtain ⟨r, hr⟩ := (validTrace_iff_run D n _ _).mpr hn
    exact ⟨n, r, hr⟩
  · rintro ⟨n, r, hr⟩
    exact trace_sound D r n p a v hr

theorem interpret_dom_iff_trace (D : Tape) (q : ℕ) :
    (interpret (asOracle D) q).Dom ↔
      ∃ p n v r, decode (Nat.unpair q).1 = some p ∧
        ValidTrace D r n (.call p (Nat.unpair q).2 []) (.ret v []) := by
  unfold interpret
  cases he : decode (Nat.unpair q).1 with
  | none => simp
  | some p =>
    constructor
    · intro h
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
      obtain ⟨n, r, hr⟩ := (eval_iff_trace D p _ _).mp hv
      exact ⟨p, n, v, r, rfl, hr⟩
    · rintro ⟨p', n, v, r, hp, hr⟩
      have he' : p = p' := Option.some.inj hp
      subst p'
      exact Part.dom_iff_mem.mpr ⟨v, (eval_iff_trace D p _ _).mpr ⟨n, r, hr⟩⟩

def traceRead (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

/-- The entire finite history is one natural. No existential function oracle is
needed to state a halting witness. -/
def numericCheck (D : Tape) (n : ℕ) (s t : State) (z : ℕ) : Bool :=
  match Encodable.decode (α := List ℕ) z with
  | none => false
  | some xs =>
    decide (xs.length = n + 1) &&
      (decide (traceRead xs 0 = stateCode s) &&
        (decide (traceRead xs n = stateCode t) &&
          (List.range n).all (fun i => localCheck D (traceRead xs i) (traceRead xs (i + 1)))))

theorem numericCheck_iff (D : Tape) (n : ℕ) (s t : State) (z : ℕ) :
    numericCheck D n s t z = true ↔
      ∃ xs : List ℕ, Encodable.decode z = some xs ∧ xs.length = n + 1 ∧
        ValidTrace D (traceRead xs) n s t := by
  unfold numericCheck
  cases Encodable.decode (α := List ℕ) z with
  | none => simp
  | some xs => simp [ValidTrace, List.all_eq_true, List.mem_range]

theorem exists_numeric_iff (D : Tape) (n : ℕ) (s t : State) :
    (∃ z, numericCheck D n s t z = true) ↔ ∃ r, ValidTrace D r n s t := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨xs, _, _, h⟩ := (numericCheck_iff D n s t z).mp hz
    exact ⟨traceRead xs, h⟩
  · rintro ⟨r, h0, hn, hs⟩
    let xs := List.ofFn (fun i : Fin (n + 1) => r i)
    have hr (i : ℕ) (hi : i ≤ n) : traceRead xs i = r i := by
      simp only [traceRead, xs, List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_le hi), Option.getD_some]
    refine ⟨Encodable.encode xs, (numericCheck_iff D n s t _).mpr
      ⟨xs, Encodable.encodek _, by simp [xs], ?_⟩⟩
    refine ⟨(hr 0 (Nat.zero_le n)).trans h0, (hr n le_rfl).trans hn, ?_⟩
    intro i hi
    rw [hr i (Nat.le_of_lt hi), hr (i + 1) (Nat.succ_le_of_lt hi)]
    exact hs i hi

/-- Only natural quantifiers are needed for the witness; the tape D remains a
parameter. A noncanonical program index still has no accepting trace. -/
theorem interpret_dom_iff_numeric (D : Tape) (q : ℕ) :
    (interpret (asOracle D) q).Dom ↔
      ∃ p n v z, decode (Nat.unpair q).1 = some p ∧
        numericCheck D n (.call p (Nat.unpair q).2 []) (.ret v []) z = true := by
  rw [interpret_dom_iff_trace]
  constructor
  · rintro ⟨p, n, v, r, hp, hr⟩
    obtain ⟨z, hz⟩ := (exists_numeric_iff D n _ _).mpr ⟨r, hr⟩
    exact ⟨p, n, v, z, hp, hz⟩
  · rintro ⟨p, n, v, z, hp, hz⟩
    obtain ⟨r, hr⟩ := (exists_numeric_iff D n _ _).mp ⟨z, hz⟩
    exact ⟨p, n, v, r, hp, hr⟩

/-- Decoding the program is part of the check, so only numerical witnesses are quantified. -/
def numericQueryCheck (D : Tape) (q n v z : ℕ) : Bool :=
  match decode (Nat.unpair q).1 with
  | none => false
  | some p => numericCheck D n (.call p (Nat.unpair q).2 []) (.ret v []) z

theorem interpret_dom_iff_numericQuery (D : Tape) (q : ℕ) :
    (interpret (asOracle D) q).Dom ↔ ∃ n v z, numericQueryCheck D q n v z = true := by
  rw [interpret_dom_iff_numeric]
  constructor
  · rintro ⟨p, n, v, z, hp, hz⟩
    exact ⟨n, v, z, by simpa [numericQueryCheck, hp] using hz⟩
  · rintro ⟨n, v, z, hz⟩
    cases hp : decode (Nat.unpair q).1 with
    | none => simp [numericQueryCheck, hp] at hz
    | some p =>
      exact ⟨p, n, v, z, rfl, by simpa [numericQueryCheck, hp] using hz⟩

theorem jump_negative_iff_no_numeric (D : Tape) (q : ℕ) :
    jump D q = 0 ↔ ¬ ∃ n v z, numericQueryCheck D q n v z = true := by
  rw [jump_negative_iff, interpret_dom_iff_numericQuery]

end AFOracleTraceMachine

#print axioms AFOracleTraceMachine.eval_iff_trace
#print axioms AFOracleTraceMachine.interpret_dom_iff_trace
#print axioms AFOracleTraceMachine.interpret_dom_iff_numericQuery
#print axioms AFOracleTraceMachine.jump_negative_iff_no_numeric
