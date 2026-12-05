import TreeBranch
import TreeSupport
import Mathlib.Order.WellFounded

namespace AFPrimeObstruction
open AFTreeSupport
noncomputable section

variable (α : Type*) [Preorder α]

def descendingGrading : Grading (Node α) where
  depth := level
  parent := pred
  depth_parent v h := by
    change v.val.dropLast.length + 1 = v.val.length
    change 0 < v.val.length at h
    rw [List.length_dropLast]
    omega

/-- Both constructions define the same additive subgroup, not merely equivalent
abstract groups. -/
theorem descending_group_eq (P : PrimeTags) :
    treeGroup (descendingGrading α) P = AFTreeSupport.treeGroup (α := α) P.tag := by
  apply congrArg AddSubgroup.closure
  ext x
  change Atom (descendingGrading α) P x ↔ x ∈ generators P.tag
  constructor
  · intro h
    cases h with
    | vertex v k => exact Or.inl ⟨(v, k), by simp [vertex, descendingGrading, unitFrac]⟩
    | edge v h k => exact Or.inr ⟨(⟨v, h⟩, k), by simp [edge, descendingGrading, unitFrac]⟩
  · rintro (⟨⟨v, k⟩, rfl⟩ | ⟨⟨⟨v, h⟩, k⟩, rfl⟩)
    · simpa [vertex, descendingGrading, unitFrac] using
        (Atom.vertex (T := descendingGrading α) (P := P) v k)
    · simpa [edge, descendingGrading, unitFrac] using
        (Atom.edge (T := descendingGrading α) (P := P) v h k)

private theorem descending_of_path (h : (descendingGrading α).HasPath) :
    ∃ f : ℕ → α, ∀ n, f (n+1) < f n := by
  obtain ⟨b, hd, hp⟩ := h
  have hlen (n : ℕ) : (b n).val.length = n := hd n
  have hne (n : ℕ) : (b (n+1)).val ≠ [] := by
    intro he
    have hh := hlen (n+1)
    rw [he] at hh
    simp at hh
  let f (n : ℕ) := (b (n+1)).val.getLast (hne n)
  refine ⟨f, fun n => ?_⟩
  have hl : (b (n+2)).val.dropLast = (b (n+1)).val := congrArg Subtype.val (hp (n+1))
  have hlist : (b (n+1)).val ++ [f (n+1)] = (b (n+2)).val := by
    simpa only [← hl] using List.dropLast_concat_getLast (hne (n+1))
  have hpairs := (b (n+2)).property
  rw [← hlist, List.pairwise_append] at hpairs
  exact hpairs.2.2 _ (List.getLast_mem (hne n)) _ (by simp)

private theorem path_of_descending (f : ℕ → α) (hf : ∀ n, f (n+1) < f n) :
    (descendingGrading α).HasPath := by
  have ha : StrictAnti f := strictAnti_nat_of_succ_lt hf
  let b (n : ℕ) : Node α := ⟨(List.range n).map f,
    List.pairwise_map.mpr ((@List.pairwise_lt_range n).imp (fun h => ha h))⟩
  refine ⟨b, fun n => ?_, fun n => ?_⟩
  · change ((List.range n).map f).length = n
    simp
  · apply Subtype.ext
    change ((List.range (n+1)).map f).dropLast = (List.range n).map f
    simp [List.range_succ]

theorem descending_path_iff : (descendingGrading α).HasPath ↔ ¬ WellFounded ((· < ·) : α → α → Prop) := by
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := descending_of_path α h
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact path_of_descending α f hf

/-- Intrinsic detection of non-well-foundedness in the very same groups
used by the finite-coordinate EF game. -/
theorem descending_chain_iff (P : PrimeTags) :
    HasChain P (AFTreeSupport.treeGroup (α := α) P.tag) ↔
      ¬ WellFounded ((· < ·) : α → α → Prop) := by
  rw [← descending_group_eq, ← branch_iff_chain, descending_path_iff]

theorem descending_no_injection {β : Type*} [Preorder β] (P : PrimeTags)
    (hα : ¬ WellFounded ((· < ·) : α → α → Prop))
    (hβ : WellFounded ((· < ·) : β → β → Prop))
    (f : AFTreeSupport.treeGroup (α := α) P.tag →+ AFTreeSupport.treeGroup (α := β) P.tag) :
    ¬ Function.Injective f :=
  fun hf => ((descending_chain_iff β P).mp (((descending_chain_iff α P).mpr hα).map f hf)) hβ

end
end AFPrimeObstruction
#print axioms AFPrimeObstruction.descending_group_eq
#print axioms AFPrimeObstruction.descending_path_iff
#print axioms AFPrimeObstruction.descending_chain_iff
#print axioms AFPrimeObstruction.descending_no_injection
