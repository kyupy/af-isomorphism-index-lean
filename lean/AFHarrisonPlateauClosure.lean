import AFHarrisonPlateauSelection
import Mathlib.Order.Interval.Set.UnorderedInterval

/-! Reserve-class closure: the common rank bound is needed just for the
one analytically selected chain. The final separating bound is its supremum,
not the uniform upper bound provided by analytic boundedness. -/

open Set
open scoped Ordinal
universe u

namespace AFHarrisonPlateauRanks

variable {L : Type u} [LinearOrder L]

def LeftBlock (b : L) : Set L := {x | x ≤ b ∧ (Icc x b).IsWF}

theorem mem_leftBlock_self (b : L) : b ∈ LeftBlock b := by
  exact ⟨le_rfl, by rw [Icc_self]; exact (Set.finite_singleton b).isWF⟩

def SelectedChain (b : L) (x : ℕ → L) : Prop :=
  Step b b (x 0) ∧ ∀ n, Step (x n) b (x (n + 1))

theorem exists_leftmost_of_selected_rank_bound (b : L) (κ : Ordinal.{u})
    (hsmall : ∀ y : L, ∀ h : (Icc y b).IsWF, closedRank y b h < κ)
    (hplateauLeast : ∀ a (δ : Ordinal.{u}), δ < κ →
      {x : L | x < a ∧ ClosedBound x b δ}.Nonempty →
        ∃ x, IsLeast {x : L | x < a ∧ ClosedBound x b δ} x)
    (hcutLeast : ∀ δ : Ordinal.{u}, δ < κ →
      {x : L | x ≤ b ∧ ClosedBound x b δ}.Nonempty →
        ∃ x, IsLeast {x : L | x ≤ b ∧ ClosedBound x b δ} x)
    (hCommon : ∀ x : ℕ → L, SelectedChain b x →
      ∀ hwf : ∀ n, (Icc (x n) b).IsWF,
        ∃ β < κ, ∀ n, closedRank (x n) b (hwf n) ≤ β) :
    ∃ m, IsLeast (LeftBlock b) m := by
  classical
  by_contra hno
  let C := LeftBlock b
  let bC : C := ⟨b, mem_leftBlock_self b⟩
  have hNext (a : C) : ∃ x : C, Step a.val b x.val := by
    have hray : ∃ y < a.val, (Icc y b).IsWF := by
      by_contra hr
      apply hno
      refine ⟨a, a.property, ?_⟩
      intro y hy
      exact le_of_not_gt (fun hylt => hr ⟨y, hylt, hy.2⟩)
    obtain ⟨x, hx⟩ := step_exists hray (fun y _ h => hsmall y h) (hplateauLeast a)
    exact ⟨⟨x, hx.1.le.trans a.property.1, step_wf hx hray⟩, hx⟩
  let next (a : C) := Classical.choose (hNext a)
  have hn (a : C) : Step a.val b (next a).val := Classical.choose_spec (hNext a)
  let y : ℕ → C := Nat.rec (next bC) (fun _ a => next a)
  let x (n : ℕ) := (y n).val
  have hs : SelectedChain b x := ⟨hn bC, fun n => hn (y n)⟩
  have hdown (n : ℕ) : x (n + 1) < x n := (hs.2 n).1
  have hbelow (n : ℕ) : x n ≤ b := (y n).property.1
  have hwf (n : ℕ) : (Icc (x n) b).IsWF := (y n).property.2
  have hup (n : ℕ) :
      halfRank (x n) b (hwf n) < halfRank (x (n + 1)) b (hwf (n + 1)) := by
    have hc : StrictCompare (x n) (x (n + 1)) b := by
      cases n with
      | zero =>
        exact (hs.1.2.2 _ (hdown 0)).resolve_left (fun h => h (hwf 1))
      | succ n =>
        exact ((hs.2 n).2.2 _ (hdown (n + 1))).resolve_left (fun h => h (hwf (n + 2)))
    have hlt := (strictCompare_iff (hwf n) (hwf (n + 1))).mp hc
    rw [closedRank_eq_succ_halfRank (hbelow n), closedRank_eq_succ_halfRank (hbelow (n + 1))]
      at hlt
    exact lt_of_not_ge (fun h => (not_le_of_gt hlt) (Order.succ_mono h))
  obtain ⟨β, hβ, hbound⟩ := hCommon x hs hwf
  have hhbound (n : ℕ) : halfRank (x n) b (hwf n) ≤ β := by
    have hc := hbound n
    rw [closedRank_eq_succ_halfRank (hbelow n)] at hc
    exact (Order.le_succ _).trans hc
  obtain ⟨δ, hδ, _, hne, hnoleast⟩ :=
    exact_least_free_cut b x hbelow hdown hwf hup β hhbound
  exact hnoleast (hcutLeast δ (hδ.trans_lt hβ) hne)

/-- The well-founded convex class is detected from any least point of its left half. -/
theorem unordered_class_isWF_of_leftmost (b : L)
    (hex : ∃ m, IsLeast (LeftBlock b) m) : {x : L | (uIcc b x).IsWF}.IsWF := by
  obtain ⟨m, hm, hmin⟩ := hex
  apply (Set.wellFoundedOn_iff_no_descending_seq (r := ((· < ·) : L → L → Prop))).2
  intro f hf
  have hfa (n : ℕ) : m ≤ f n := by
    rcases le_total b (f n) with h | h
    · exact hm.1.trans h
    · apply hmin
      refine ⟨h, ?_⟩
      have he : (uIcc b (f n)).IsWF := hf n
      rwa [uIcc_of_ge h] at he
  have hfirst : (uIcc b (f 0)).IsWF := hf 0
  have hleft : (uIcc m b).IsWF := by
    rw [uIcc_of_le hm.1]
    exact hm.2
  have hfull : (Icc m (f 0)).IsWF := by
    rw [← uIcc_of_le (hfa 0)]
    exact (hleft.union hfirst).mono uIcc_subset_uIcc_union_uIcc
  apply (Set.wellFoundedOn_iff_no_descending_seq (r := ((· < ·) : L → L → Prop))).1
    hfull f
  intro n
  refine ⟨hfa n, ?_⟩
  cases n with
  | zero => exact le_rfl
  | succ n => exact ((f.map_rel_iff).2 (Nat.zero_lt_succ n)).le

/-- The selected-chain bound and the two admitted bounded-test cuts suffice
for well-foundedness of the entire convex interval class. -/
theorem interval_class_isWF_of_selected_rank_bound (b : L) (κ : Ordinal.{u})
    (hsmall : ∀ y : L, ∀ h : (Icc y b).IsWF, closedRank y b h < κ)
    (hplateauLeast : ∀ a (δ : Ordinal.{u}), δ < κ →
      {x : L | x < a ∧ ClosedBound x b δ}.Nonempty →
        ∃ x, IsLeast {x : L | x < a ∧ ClosedBound x b δ} x)
    (hcutLeast : ∀ δ : Ordinal.{u}, δ < κ →
      {x : L | x ≤ b ∧ ClosedBound x b δ}.Nonempty →
        ∃ x, IsLeast {x : L | x ≤ b ∧ ClosedBound x b δ} x)
    (hCommon : ∀ x : ℕ → L, SelectedChain b x →
      ∀ hwf : ∀ n, (Icc (x n) b).IsWF,
        ∃ β < κ, ∀ n, closedRank (x n) b (hwf n) ≤ β) :
    {x : L | (uIcc b x).IsWF}.IsWF :=
  unordered_class_isWF_of_leftmost b
    (exists_leftmost_of_selected_rank_bound b κ hsmall hplateauLeast hcutLeast hCommon)

#print axioms interval_class_isWF_of_selected_rank_bound
#print axioms exists_leftmost_of_selected_rank_bound
#print axioms unordered_class_isWF_of_leftmost

end AFHarrisonPlateauRanks
