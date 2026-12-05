import AFAnalyticPrefix

/-! Finite oracle-query formulas and exact finite-prefix checking.
A missing query carries no rejection; every false total check is detected at
some finite cutoff. This is semantic soundness, independent of a computability
proof of the concrete local clauses. -/

namespace AFHarrisonQuery

inductive Query where
  | stop : Bool → Query
  | read : Nat → (Nat → Query) → Query

def Query.run (oracle : Nat → Nat) : Query → Bool
  | .stop b => b
  | .read i k => (k (oracle i)).run oracle

def Query.runPrefix (s : List Nat) : Query → Option Bool
  | .stop b => some b
  | .read i k => (s[i]?).bind fun a => (k a).runPrefix s

private theorem read_initial (oracle : Nat → Nat) (i n : Nat) (h : i < n) :
    (AFAnalyticPrefix.initial oracle n)[i]? = some (oracle i) := by
  have hm : i < (AFAnalyticPrefix.initial oracle n).length := by simpa
  rw [List.getElem?_eq_getElem hm]
  simp [AFAnalyticPrefix.initial]

theorem Query.runPrefix_sound (q : Query) (oracle : Nat → Nat) (n : Nat) (b : Bool) :
    q.runPrefix (AFAnalyticPrefix.initial oracle n) = some b → q.run oracle = b := by
  induction q with
  | stop _ =>
    simp [Query.runPrefix, Query.run]
  | read i k ih =>
    by_cases hi : i < n
    · simpa [Query.runPrefix, Query.run, read_initial oracle i n hi] using ih (oracle i)
    · simp [Query.runPrefix, hi]

theorem Query.eventually_runPrefix (q : Query) (oracle : Nat → Nat) :
    ∃ N : Nat, ∀ n ≥ N,
      q.runPrefix (AFAnalyticPrefix.initial oracle n) = some (q.run oracle) := by
  induction q with
  | stop b => exact ⟨0, fun _ _ => rfl⟩
  | read i k ih =>
    obtain ⟨N, hN⟩ := ih (oracle i)
    refine ⟨max (i + 1) N, ?_⟩
    intro n hn
    have hi : i < n := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_left ..) hn)
    simpa [Query.runPrefix, Query.run, read_initial oracle i n hi] using
      hN n (Nat.le_trans (Nat.le_max_right ..) hn)

def rejection (script : Nat → Query) (_ : Nat) (s : List Nat) (j : Nat) : Bool :=
  (script j).runPrefix s == some false

def verifier (script : Nat → Query) (s : List Nat) : Bool :=
  AFAnalyticPrefix.accept (rejection script) s

theorem verifier_prefixClosed (script : Nat → Query) (s t : List Nat) :
    verifier script (s ++ t) = true → verifier script s = true := by
  intro h
  have hh := AFAnalyticPrefix.accept_take (rejection script) h s.length
  simpa [verifier, List.take_append_of_le_length] using hh

theorem branch_iff_total_script (script : Nat → Query) (oracle : Nat → Nat) :
    (∀ n, verifier script (AFAnalyticPrefix.initial oracle n) = true) ↔
      ∀ j, (script j).run oracle = true := by
  apply AFAnalyticPrefix.branch_iff_total (rejection script)
  · intro n j _ h
    exact (script j).runPrefix_sound oracle n false (by simpa [rejection] using h)
  · intro j h
    obtain ⟨N, hN⟩ := (script j).eventually_runPrefix oracle
    let n := max (j + 1) N
    refine ⟨n, Nat.lt_of_succ_le (Nat.le_max_left ..), ?_⟩
    simp [rejection, hN n (Nat.le_max_right ..), h]

#print axioms branch_iff_total_script
#print axioms verifier_prefixClosed

end AFHarrisonQuery
