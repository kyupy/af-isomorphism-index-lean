import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded

/-! The Kleene--Brouwer order on decidable trees of finite natural words.
Proper extensions are strictly smaller. Comparison is executable; extracting
a branch from an arbitrary descending sequence is classical. -/

namespace AFKleeneBrouwer

/-- First unequal natural digit is ordered normally; a longer word is
smaller when the shorter word is its wordPrefix. -/
def Lt : List ℕ → List ℕ → Prop
  | [], _ => False
  | _ :: _, [] => True
  | a :: s, b :: t => a < b ∨ (a = b ∧ Lt s t)

def before : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: s, b :: t => decide (a < b) || (decide (a = b) && before s t)

@[simp] theorem before_iff (s t : List ℕ) : before s t = true ↔ Lt s t := by
  induction s generalizing t with
  | nil => cases t <;> simp [before,Lt]
  | cons a s ih => cases t <;> simp [before,Lt,ih]

instance : DecidableRel Lt := fun s t =>
  decidable_of_iff (before s t = true) (before_iff s t)

theorem lt_irrefl (s : List ℕ) : ¬ Lt s s := by
  induction s with
  | nil => simp [Lt]
  | cons a s ih => simpa [Lt] using ih

theorem lt_trans {s t u : List ℕ} (hst : Lt s t) (htu : Lt t u) : Lt s u := by
  induction s generalizing t u with
  | nil => exact False.elim hst
  | cons a s ih =>
    cases t with
    | nil => exact False.elim htu
    | cons b t =>
      cases u with
      | nil => exact trivial
      | cons c u =>
        change a < b ∨ (a = b ∧ Lt s t) at hst
        change b < c ∨ (b = c ∧ Lt t u) at htu
        change a < c ∨ (a = c ∧ Lt s u)
        rcases hst with hab | ⟨hab,hst⟩
        · rcases htu with hbc | ⟨hbc,_⟩
          · exact Or.inl (hab.trans hbc)
          · exact Or.inl (hab.trans_le hbc.le)
        · rcases htu with hbc | ⟨hbc,htu⟩
          · exact Or.inl (hab.le.trans_lt hbc)
          · exact Or.inr ⟨hab.trans hbc,ih hst htu⟩

theorem lt_trichotomy (s t : List ℕ) : Lt s t ∨ s = t ∨ Lt t s := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b t => exact Or.inr (Or.inr trivial)
  | cons a s ih =>
    cases t with
    | nil => exact Or.inl trivial
    | cons b t =>
      rcases _root_.lt_trichotomy a b with hab | hab | hab
      · exact Or.inl (Or.inl hab)
      · subst b
        rcases ih t with h | h | h
        · exact Or.inl (Or.inr ⟨rfl,h⟩)
        · exact Or.inr (Or.inl (congrArg (List.cons a) h))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
      · exact Or.inr (Or.inr (Or.inl hab))

theorem lt_append_cancel (p s t : List ℕ) : Lt (p ++ s) (p ++ t) ↔ Lt s t := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [Lt,ih]

theorem lt_append_singleton (p : List ℕ) (a : ℕ) : Lt (p ++ [a]) p := by
  have h := (lt_append_cancel p [a] []).2 (show Lt [a] [] from trivial)
  simpa only [List.append_nil] using h

#guard before [0,2] [0]
#guard before [1,100] [2]
#guard !(before [0] [0,0])
#guard !(before [1,2] [1,2])

/-- Boolean acceptance is downward closed under taking prefixes. -/
structure Tree where
  accepts : List ℕ → Bool
  prefix_closed : ∀ s t, accepts (s ++ t) = true → accepts s = true

abbrev Node (T : Tree) := {s : List ℕ // T.accepts s = true}

def wordPrefix (f : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map f

@[simp] theorem prefix_zero (f : ℕ → ℕ) : wordPrefix f 0 = [] := rfl

theorem prefix_succ (f : ℕ → ℕ) (n : ℕ) :
    wordPrefix f (n + 1) = wordPrefix f n ++ [f n] := by
  simp only [wordPrefix,List.range_succ,List.map_append,List.map_cons,List.map_nil]

def HasBranch (T : Tree) : Prop :=
  ∃ f : ℕ → ℕ, ∀ n, T.accepts (wordPrefix f n) = true

/-- A tape already carries exact, not weak, Kleene--Brouwer descent. -/
structure Descending where
  nodes : ℕ → List ℕ
  step : ∀ n, Lt (nodes (n + 1)) (nodes n)

private theorem nonempty_left {s t : List ℕ} (hc : Lt s t) : s ≠ [] := by
  intro h
  subst s
  exact hc

private theorem head_le {s t : List ℕ} (h : Lt s t) (ht : t ≠ []) :
    s.headD 0 ≤ t.headD 0 := by
  cases s with
  | nil => exact False.elim h
  | cons a s =>
    cases t with
    | nil => exact False.elim (ht rfl)
    | cons b t =>
      change a ≤ b
      change a < b ∨ (a = b ∧ Lt s t) at h
      exact h.elim (fun h => h.le) (fun h => h.1.le)

private theorem cons_head_tail {s : List ℕ} (h : s ≠ []) :
    s = s.headD 0 :: s.tail := by
  cases s with
  | nil => exact False.elim (h rfl)
  | cons a t => rfl

/-- One common head can be removed from an entire final part of a tape. -/
structure Peel (d : Descending) where
  offset : ℕ
  digit : ℕ
  tail : Descending
  exact_tail (n : ℕ) : d.nodes (offset+n) = digit :: tail.nodes n

theorem peel_exists (d : Descending) : Nonempty (Peel d) := by
  classical
  let hd (n : ℕ) := (d.nodes (n + 1)).headD 0
  have hnon (n : ℕ) : d.nodes (n+1) ≠ [] := nonempty_left (d.step n)
  have hanti : Antitone hd :=
    antitone_nat_of_succ_le (fun n => head_le (d.step (n+1)) (hnon n))
  have hex : ∃ k, ∃ n, hd n = k := ⟨hd 0,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec hex
  have hm (n : ℕ) : hd N ≤ hd n := by
    rw [hN]
    exact Nat.find_min' hex ⟨n,rfl⟩
  let tail (n : ℕ) := (d.nodes (N+1+n)).tail
  have hform (n : ℕ) : d.nodes (N+1+n) = hd N :: tail n := by
    rw [Nat.add_right_comm N 1 n]
    calc
      _ = hd (N+n) :: (d.nodes (N+n+1)).tail := cons_head_tail (hnon (N+n))
      _ = hd N :: tail n := by
        have hconst : hd (N+n) = hd N :=
          le_antisymm (hanti (Nat.le_add_right N n)) (hm _)
        rw [hconst]
        simp only [tail,Nat.add_right_comm N 1 n]
  have hstep (n : ℕ) : Lt (tail (n+1)) (tail n) := by
    have hx : Lt (d.nodes (N+1+(n+1))) (d.nodes (N+1+n)) := d.step (N+1+n)
    rw [hform (n+1),hform n] at hx
    simpa [Lt] using hx
  exact ⟨⟨N+1,hd N,⟨tail,hstep⟩,hform⟩⟩

noncomputable def peel (d : Descending) : Peel d :=
  Classical.choice (peel_exists d)

noncomputable def residual (d : Descending) : ℕ → Descending
  | 0 => d
  | n+1 => (peel (residual d n)).tail

noncomputable def branch (d : Descending) (n : ℕ) : ℕ :=
  (peel (residual d n)).digit

noncomputable def start (d : Descending) : ℕ → ℕ
  | 0 => 0
  | n+1 => start d n + (peel (residual d n)).offset

/-- The finite wordPrefix of the extracted branch is a wordPrefix of every
original word past its explicit cutoff. This is useful independently
of the well-foundedness equivalence. -/
theorem exact_prefix_at (d : Descending) (n j : ℕ) :
    d.nodes (start d n+j) = wordPrefix (branch d) n ++ (residual d n).nodes j := by
  induction n generalizing j with
  | zero => simp [start,residual]
  | succ n ih =>
    let p := peel (residual d n)
    change d.nodes ((start d n+p.offset)+j) =
      wordPrefix (branch d) (n+1) ++ p.tail.nodes j
    rw [Nat.add_assoc,ih (p.offset+j),p.exact_tail,prefix_succ,List.append_assoc]
    rfl

theorem branch_of_descending (T : Tree) (d : Descending)
    (hd : ∀ n, T.accepts (d.nodes n) = true) : HasBranch T := by
  refine ⟨branch d,fun n => ?_⟩
  have h := hd (start d n+0)
  rw [exact_prefix_at d n 0] at h
  exact T.prefix_closed _ _ h

/-- Both directions, with no bound on branching, no effective-path premise,
and with the empty wordPrefix convention of the external AF interface. -/
theorem wellFounded_iff_no_branch (T : Tree) :
    WellFounded (fun a b : Node T => Lt a.val b.val) ↔ ¬ HasBranch T := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · intro hn h
    rcases h with ⟨f,hf⟩
    let g (n : ℕ) : Node T := ⟨wordPrefix f n,hf n⟩
    apply hn.false
    refine ⟨g,fun n => ?_⟩
    change Lt (wordPrefix f (n+1)) (wordPrefix f n)
    rw [prefix_succ]
    exact lt_append_singleton _ _
  · intro hn
    refine ⟨fun h => ?_⟩
    rcases h with ⟨g,hg⟩
    let d : Descending := ⟨fun n => (g n).val,hg⟩
    exact hn (branch_of_descending T d (fun n => (g n).property))

end AFKleeneBrouwer

#print axioms AFKleeneBrouwer.before_iff
#print axioms AFKleeneBrouwer.lt_trans
#print axioms AFKleeneBrouwer.exact_prefix_at
#print axioms AFKleeneBrouwer.wellFounded_iff_no_branch
