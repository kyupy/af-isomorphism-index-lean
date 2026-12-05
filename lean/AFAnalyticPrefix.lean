import Std

/-!
# Finite-prefix rejection checks for an analytic tree

A test `reject k s q` is allowed to answer `false` both for acceptance and
for an unresolved bounded run. A positive answer means a witnessed rejection.
The tree aggregates all earlier cutoffs, so no monotonicity of the raw test is
needed. The bridge to a total checker needs precisely soundness and finite
detection of rejection.
-/

namespace AFAnalyticPrefix

universe u

variable {α : Type u}

/-- First `n` symbols of a total sequence. -/
def initial (f : Nat → α) (n : Nat) : List α :=
  (List.range n).map f

@[simp] theorem initial_length (f : Nat → α) (n : Nat) :
    (initial f n).length = n := by
  simp only [initial, List.length_map, List.length_range]

theorem take_initial (f : Nat → α) {k n : Nat} (h : k ≤ n) :
    (initial f n).take k = initial f k := by
  simp only [initial, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- Check all budgets at most the prefix length; at budget `k`, test each `q < k`
using only the first `k` symbols. A test needs no access to the remaining symbols. -/
def accept (reject : Nat → List α → Nat → Bool) (s : List α) : Bool :=
  (List.range (s.length + 1)).all fun k =>
    (List.range k).all fun q => !reject k (s.take k) q

theorem accept_iff (reject : Nat → List α → Nat → Bool) (s : List α) :
    accept reject s = true ↔
      ∀ k, k ≤ s.length → ∀ q, q < k → reject k (s.take k) q = false := by
  simp only [accept, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true']

/-- The aggregate test is initial closed even if individual bounded checks are not. -/
theorem accept_take (reject : Nat → List α → Nat → Bool) {s : List α}
    (hs : accept reject s = true) (n : Nat) : accept reject (s.take n) = true := by
  apply (accept_iff reject _).2
  intro k hk q hq
  have hk' : k ≤ min n s.length := by simpa only [List.length_take] using hk
  have hkn : k ≤ n := Nat.le_trans hk' (Nat.min_le_left _ _)
  have hks : k ≤ s.length := Nat.le_trans hk' (Nat.min_le_right _ _)
  rw [List.take_take, Nat.min_eq_left hkn]
  exact (accept_iff reject _).1 hs k hks q hq

/-- The length-zero prefix has no tests. -/
theorem accept_nil (reject : Nat → List α → Nat → Bool) : accept reject [] = true := by
  apply (accept_iff reject _).2
  intro k hk q hq
  have hzero : k = 0 := Nat.eq_zero_of_le_zero hk
  exact (Nat.not_lt_zero q (hzero ▸ hq)).elim

/-- A branch is a sequence all of whose prefixes are accepted. -/
def Branch (reject : Nat → List α → Nat → Bool) (f : Nat → α) : Prop :=
  ∀ n, accept reject (initial f n) = true

theorem branch_iff_bounded (reject : Nat → List α → Nat → Bool) (f : Nat → α) :
    Branch reject f ↔ ∀ k q, q < k → reject k (initial f k) q = false := by
  constructor
  · intro hf k q hq
    have hk : k ≤ (initial f k).length := by simpa only [initial_length] using Nat.le_refl k
    simpa only [take_initial f (Nat.le_refl k)] using
      (accept_iff reject _).1 (hf k) k hk q hq
  · intro h n
    apply (accept_iff reject _).2
    intro k hk q hq
    have hkn : k ≤ n := by simpa only [initial_length] using hk
    rw [take_initial f hkn]
    exact h k q hq

/-- If bounded rejection is sound and every failed total check is detected at
some finite budget strictly greater than its query index, the accepted
branches are exactly the sequences passing every total check. -/
theorem branch_iff_total (reject : Nat → List α → Nat → Bool)
    (check : (Nat → α) → Nat → Bool) (f : Nat → α)
    (sound : ∀ k q, q < k → reject k (initial f k) q = true → check f q = false)
    (detect : ∀ q, check f q = false → ∃ k, q < k ∧ reject k (initial f k) q = true) :
    Branch reject f ↔ ∀ q, check f q = true := by
  rw [branch_iff_bounded]
  constructor
  · intro h q
    cases hc : check f q with
    | false =>
      obtain ⟨k, hqk, hr⟩ := detect q hc
      rw [h k q hqk] at hr
      contradiction
    | true => rfl
  · intro h k q hqk
    cases hr : reject k (initial f k) q with
    | false => rfl
    | true =>
      have hc := sound k q hqk hr
      rw [h q] at hc
      contradiction

theorem exists_branch_iff_exists_total (reject : Nat → List α → Nat → Bool)
    (check : (Nat → α) → Nat → Bool)
    (sound : ∀ f k q, q < k → reject k (initial f k) q = true → check f q = false)
    (detect : ∀ f q, check f q = false → ∃ k, q < k ∧ reject k (initial f k) q = true) :
    (∃ f, Branch reject f) ↔ ∃ f, ∀ q, check f q = true := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, (branch_iff_total reject check f (sound f) (detect f)).1 hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, (branch_iff_total reject check f (sound f) (detect f)).2 hf⟩

end AFAnalyticPrefix
