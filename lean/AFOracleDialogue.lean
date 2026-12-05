import AFAnalyticPrefix

/-!
# Finite-query dialogue checks

A dialogue either returns a Boolean or asks for one oracle value and
continues with a dialogue depending on that value. On a finite prefix the
evaluator returns `none` when it runs out of fuel or needs an absent value.
This module gives the actual bounded rejector and discharges both hypotheses
of the analytic prefix-to-branch bridge.
-/

namespace AFOracleDialogue

universe u

/-- A total oracle computation in dialogue form; queries may be adaptive. -/
inductive Dialogue (α : Type u) : Type u where
  | answer : Bool → Dialogue α
  | query : Nat → (α → Dialogue α) → Dialogue α

namespace Dialogue

variable {α : Type u}

/-- Evaluate against a total oracle. The recursive call follows the supplied answer. -/
def eval : Dialogue α → (Nat → α) → Bool
  | .answer b, _ => b
  | .query i k, f => (k (f i)).eval f

/-- A sufficient fuel and oracle-prefix length for this particular run. -/
def bound : Dialogue α → (Nat → α) → Nat
  | .answer _, _ => 1
  | .query i k, f => max i.succ ((k (f i)).bound f).succ

/-- Evaluate with bounded fuel and finite oracle access. An unresolved run is not rejection. -/
def evalBounded : Nat → List α → Dialogue α → Option Bool
  | 0, _, _ => none
  | _ + 1, _, .answer b => some b
  | fuel + 1, s, .query i k =>
      match s[i]? with
      | none => none
      | some a => evalBounded fuel s (k a)

private theorem initial_lookup (f : Nat → α) (i n : Nat) :
    (AFAnalyticPrefix.initial f n)[i]? = if i < n then some (f i) else none := by
  by_cases h : i < n
  · simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_range h,
      Option.map_some, ite_eq_left h]
  · have hn : (List.range n).length ≤ i := by
      simpa only [List.length_range] using Nat.le_of_not_gt h
    simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_eq_none_iff.mpr hn,
      Option.map_none, ite_eq_right h]

/-- A result returned by the bounded evaluator is already the total result. -/
theorem evalBounded_sound (f : Nat → α) (fuel n : Nat) (t : Dialogue α) {b : Bool}
    (h : evalBounded fuel (AFAnalyticPrefix.initial f n) t = some b) : t.eval f = b := by
  induction fuel generalizing t with
  | zero => simp [evalBounded] at h
  | succ fuel ih =>
    cases t with
    | answer a => simpa only [evalBounded, Option.some.injEq, eval] using h
    | query i k =>
      by_cases hi : i < n
      · simp only [evalBounded, initial_lookup, ite_eq_left hi] at h
        exact ih (k (f i)) h
      · simp [evalBounded, hi] at h

/-- Fuel and prefix length at least the pathwise bound suffice to recover the total result. -/
theorem evalBounded_complete (f : Nat → α) (t : Dialogue α) (fuel n : Nat)
    (hFuel : t.bound f ≤ fuel) (hLength : t.bound f ≤ n) :
    evalBounded fuel (AFAnalyticPrefix.initial f n) t = some (t.eval f) := by
  induction t generalizing fuel n with
  | answer b =>
    cases fuel with
    | zero => simp [bound] at hFuel
    | succ fuel => rfl
  | query i k ih =>
    have hQuery : i.succ ≤ n :=
      Nat.le_trans (Nat.le_max_left _ _) hLength
    have hStep : ((k (f i)).bound f).succ ≤ fuel :=
      Nat.le_trans (Nat.le_max_right _ _) hFuel
    have hRemain : (k (f i)).bound f ≤ n :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_max_right _ _) hLength)
    cases fuel with
    | zero => exact (Nat.not_succ_le_zero _ hStep).elim
    | succ fuel =>
      simp only [eval, evalBounded, initial_lookup, ite_eq_left (Nat.lt_of_succ_le hQuery)]
      exact ih (f i) fuel n (Nat.le_of_succ_le_succ hStep) hRemain

/-- The total result is fixed by a finite initial segment of the oracle. -/
theorem eval_eq_of_initial_eq (f g : Nat → α) (t : Dialogue α)
    (h : AFAnalyticPrefix.initial f (t.bound f) = AFAnalyticPrefix.initial g (t.bound f)) :
    t.eval f = t.eval g := by
  have hr := evalBounded_complete f t (t.bound f) (t.bound f)
    (Nat.le_refl _) (Nat.le_refl _)
  rw [h] at hr
  exact (evalBounded_sound g _ _ t hr).symm

/-- Run the query-indexed family at a finite budget, counting only explicit false as rejection. -/
def reject (verify : Nat → Dialogue α) (fuel : Nat) (s : List α) (q : Nat) : Bool :=
  decide (evalBounded fuel s (verify q) = some false)

theorem reject_sound (verify : Nat → Dialogue α) (f : Nat → α) (fuel q : Nat)
    (h : reject verify fuel (AFAnalyticPrefix.initial f fuel) q = true) :
    (verify q).eval f = false :=
  evalBounded_sound f fuel fuel (verify q) (of_decide_eq_true h)

/-- Choose a budget larger than the index and at least the pathwise bound. -/
theorem reject_detect (verify : Nat → Dialogue α) (f : Nat → α) (q : Nat)
    (h : (verify q).eval f = false) :
    ∃ fuel, q < fuel ∧ reject verify fuel (AFAnalyticPrefix.initial f fuel) q = true := by
  let fuel := max q.succ ((verify q).bound f)
  refine ⟨fuel, Nat.lt_of_succ_le (Nat.le_max_left _ _), ?_⟩
  have hFuel : (verify q).bound f ≤ fuel := Nat.le_max_right _ _
  have hr := evalBounded_complete f (verify q) fuel fuel hFuel hFuel
  rw [h] at hr
  exact decide_eq_true hr

/-- The concrete tree has exactly the branches accepted by this family of total dialogue checks. -/
theorem branch_iff_eval (verify : Nat → Dialogue α) (f : Nat → α) :
    AFAnalyticPrefix.Branch (reject verify) f ↔ ∀ q, (verify q).eval f = true :=
  AFAnalyticPrefix.branch_iff_total (reject verify) (fun g q => (verify q).eval g) f
    (fun fuel q _ => reject_sound verify f fuel q) (reject_detect verify f)

end Dialogue

end AFOracleDialogue
