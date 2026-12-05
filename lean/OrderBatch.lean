import LexTupleGame

/-!
# Finite batches of order moves

A finite list can be played before a chosen residual ordinal clock, while
all previous tuple coordinates keep their matched values.
-/

namespace AFPadding

open Ordinal
open scoped Ordinal

universe u

section OrderGame

variable {A B ι : Type u} [LinearOrder A] [LinearOrder B]

/-- A winning continuation already matches the atomic order diagram.
At a positive clock one may play at zero immediately to test this. -/
theorem DynamicEF.atomic {γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (p : DynamicEF γ ι a b) : TupleMatch a b := by
  intro i j
  by_cases hγ : γ = 0
  · rw [DynamicEF] at p
    exact p.1 hγ i j
  · have hpos : 0 < γ := lt_of_le_of_ne zero_le (fun e => hγ e.symm)
    rw [DynamicEF] at p
    obtain ⟨y, q⟩ := (p.2 0 hpos).1 (a i)
    rw [DynamicEF] at q
    exact q.1 rfl (some i) (some j)

/-- A winning continuation may be used at any lower rank without playing. -/
theorem DynamicEF.lowerRank {β γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (h : β ≤ γ) (p : DynamicEF γ ι a b) : DynamicEF β ι a b := by
  have hat := p.atomic
  rw [DynamicEF] at p ⊢
  exact ⟨fun _ => hat, fun δ hd => p.2 δ (hd.trans_le h)⟩

/-- Reversing the roles of the two orders preserves a winning continuation. -/
theorem DynamicEF.symm {γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (p : DynamicEF γ ι a b) : DynamicEF γ ι b a := by
  induction γ using WellFoundedLT.induction generalizing ι with
  | ind γ ih =>
    rw [DynamicEF] at p ⊢
    refine ⟨fun hz => (p.1 hz).symm, fun β h => ⟨?_, ?_⟩⟩
    · intro y
      obtain ⟨x, q⟩ := (p.2 β h).2 y
      exact ⟨x, ih β h q⟩
    · intro x
      obtain ⟨y, q⟩ := (p.2 β h).1 x
      exact ⟨y, ih β h q⟩

/-- The tuple reached by playing every member of a finite list on the left. -/
structure OrderBatch (δ : Ordinal.{u}) (a : ι → A) (b : ι → B) (xs : List A) where
  J : Type u
  l : J → A
  r : J → B
  keep : ι → J
  keepL : ∀ i, l (keep i) = a i
  keepR : ∀ i, r (keep i) = b i
  covers : ∀ x ∈ xs, x ∈ Set.range l
  continuation : DynamicEF δ J l r

/-- Exact finite scheduling: n order moves fit if the old rank is at least δ+n. -/
theorem DynamicEF.playBatch {δ γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (p : DynamicEF γ ι a b) (xs : List A) (h : δ + (xs.length : Ordinal.{u}) ≤ γ) :
    Nonempty (OrderBatch δ a b xs) := by
  induction xs generalizing ι γ with
  | nil =>
    have h' : δ ≤ γ := by simpa using h
    exact ⟨⟨ι, a, b, id, fun _ => rfl, fun _ => rfl,
      fun _ hx => (List.not_mem_nil hx).elim, p.lowerRank h'⟩⟩
  | cons x xs ih =>
    let β := δ + (xs.length : Ordinal.{u})
    have hstep : β < γ := by
      apply (Order.lt_succ β).trans_le
      change Order.succ (δ + (xs.length : Ordinal.{u})) ≤ γ
      simpa [Order.succ_eq_add_one, List.length_cons, Nat.cast_add, add_assoc] using h
    rw [DynamicEF] at p
    obtain ⟨y, q⟩ := (p.2 β hstep).1 x
    obtain ⟨w⟩ := ih q le_rfl
    refine ⟨⟨w.J, w.l, w.r, fun i => w.keep (some i),
      fun i => w.keepL (some i), fun i => w.keepR (some i), ?_, w.continuation⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨w.keep none, w.keepL none⟩
    · exact w.covers z hz

/-- The finite batch fits within the allotted ω-sized rank overhead. -/
theorem DynamicEF.playBatchOmega {β γ : Ordinal.{u}} {a : ι → A} {b : ι → B}
    (p : DynamicEF (ω * γ) ι a b) (h : β < γ) (xs : List A) :
    Nonempty (OrderBatch (ω * β) a b xs) :=
  p.playBatch xs (batch_rank_lt h xs.length).le

end OrderGame

end AFPadding

#print axioms AFPadding.DynamicEF.atomic
#print axioms AFPadding.DynamicEF.symm
#print axioms AFPadding.DynamicEF.playBatch
#print axioms AFPadding.DynamicEF.playBatchOmega
