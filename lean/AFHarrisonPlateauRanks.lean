import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Order.WellFoundedSet

/-! The pure order-theoretic step in the Harrison plateau argument.
The effectivity/analytic-boundedness layer supplies the ordinal bound, and the
bounded-test layer admits the exact cut produced here. -/

open Set
open scoped Ordinal
universe u

namespace AFHarrisonPlateauRanks

variable {L : Type u} [LinearOrder L]

/-- Semantically the same boundedness predicate as the closed clipped test. -/
def ClosedBound (a b : L) (δ : Ordinal.{u}) : Prop :=
  Nonempty (((· < ·) : Icc a b → Icc a b → Prop) ↪r
    ((· < ·) : δ.ToType → δ.ToType → Prop))

theorem halfWF {a b : L} (h : (Icc a b).IsWF) : (Ico a b).IsWF :=
  h.mono (fun _ z => ⟨z.1, z.2.le⟩)

/-- Type of the half-open interval, with a proof of well-foundedness of its closure. -/
noncomputable def halfRank (a b : L) (h : (Icc a b).IsWF) : Ordinal.{u} :=
  letI : WellFoundedLT (Ico a b) := halfWF h
  typeLT (Ico a b)

noncomputable def closedRank (a b : L) (h : (Icc a b).IsWF) : Ordinal.{u} :=
  letI : WellFoundedLT (Icc a b) := h
  typeLT (Icc a b)

theorem closedBound_wf {a b : L} {δ : Ordinal.{u}}
    (h : ClosedBound a b δ) : (Icc a b).IsWF := by
  obtain ⟨e⟩ := h
  exact e.wellFounded'

theorem closedBound_iff_rank_le {a b : L} {δ : Ordinal.{u}}
    (h : (Icc a b).IsWF) : ClosedBound a b δ ↔ closedRank a b h ≤ δ := by
  let : WellFoundedLT (Icc a b) := h
  change ClosedBound a b δ ↔ typeLT (Icc a b) ≤ δ
  unfold ClosedBound
  exact (Ordinal.type_le_iff').symm.trans (by rw [Ordinal.type_toType])

private def halfIsoPred {a b : L} (hab : a ≤ b) :
    Ico a b ≃o Iio (⟨b, hab, le_rfl⟩ : Icc a b) where
  toFun x := ⟨⟨x, x.property.1, x.property.2.le⟩, x.property.2⟩
  invFun x := ⟨x.val, x.val.property.1, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem closedRank_eq_succ_halfRank {a b : L} (hab : a ≤ b)
    (h : (Icc a b).IsWF) : closedRank a b h = Order.succ (halfRank a b h) := by
  let : WellFoundedLT (Icc a b) := h
  let : WellFoundedLT (Ico a b) := halfWF h
  let top : Icc a b := ⟨b, hab, le_rfl⟩
  let r : Icc a b → Icc a b → Prop := (· < ·)
  have hr : typeLT (Ico a b) = Ordinal.typein r top :=
    (halfIsoPred hab).ordinalType_congr.trans (Ordinal.type_Iio_lt top)
  change Ordinal.type r = Order.succ (typeLT (Ico a b))
  rw [hr]
  apply le_antisymm
  · apply le_of_not_gt
    intro hs
    obtain ⟨y, hy⟩ := Ordinal.typein_surj r hs
    have hyt : Ordinal.typein r y ≤ Ordinal.typein r top :=
      (Ordinal.typein_le_typein r).2 (not_lt_of_ge y.property.2)
    rw [hy] at hyt
    exact (not_le_of_gt (Order.lt_succ _)) hyt
  · exact Order.succ_le_iff.mpr (Ordinal.typein_lt_type r top)

theorem halfRank_mono_left {a a' b : L} (haa' : a ≤ a')
    (h : (Icc a b).IsWF) (h' : (Icc a' b).IsWF) :
    halfRank a' b h' ≤ halfRank a b h := by
  let : WellFoundedLT (Ico a b) := halfWF h
  let : WellFoundedLT (Ico a' b) := halfWF h'
  change typeLT (Ico a' b) ≤ typeLT (Ico a b)
  apply Ordinal.type_le_iff'.2
  exact ⟨⟨Set.embeddingOfSubset _ _
    (fun _ z => ⟨haa'.trans z.1, z.2⟩), Iff.rfl⟩⟩

/-- A strictly escalating bounded plateau chain yields an exact nonempty
least-free cut defined by a single closed-interval boundedness test. -/
theorem exact_least_free_cut (b : L) (x : ℕ → L)
    (hbelow : ∀ n, x n ≤ b) (hdown : ∀ n, x (n + 1) < x n)
    (hwf : ∀ n, (Icc (x n) b).IsWF)
    (hup : ∀ n, halfRank (x n) b (hwf n) < halfRank (x (n + 1)) b (hwf (n + 1)))
    (β : Ordinal.{u}) (hbound : ∀ n, halfRank (x n) b (hwf n) ≤ β) :
    ∃ δ ≤ β, let S := {c : L | c ≤ b ∧ ClosedBound c b δ}
      S = {c : L | c ≤ b ∧ ∃ n, x n < c} ∧ S.Nonempty ∧ ¬ ∃ c, IsLeast S c := by
  let ρ : ℕ → Ordinal.{u} := fun n => halfRank (x n) b (hwf n)
  let δ := ⨆ n, ρ n
  have hδ : δ ≤ β := Ordinal.iSup_le hbound
  have hstrict (n : ℕ) : ρ n < δ :=
    (hup n).trans_le (Ordinal.le_iSup ρ (n + 1))
  have hcofinal {γ : Ordinal.{u}} (h : γ < δ) : ∃ n, γ < ρ n :=
    Ordinal.lt_iSup_iff.mp h
  let S := {c : L | c ≤ b ∧ ClosedBound c b δ}
  have hs : S = {c : L | c ≤ b ∧ ∃ n, x n < c} := by
    ext c
    change (c ≤ b ∧ ClosedBound c b δ) ↔ (c ≤ b ∧ ∃ n, x n < c)
    constructor
    · rintro ⟨hcb, hboundc⟩
      have hc := closedBound_wf hboundc
      have ht := (closedBound_iff_rank_le hc).1 hboundc
      rw [closedRank_eq_succ_halfRank hcb hc] at ht
      obtain ⟨n, hn⟩ := hcofinal (Order.succ_le_iff.mp ht)
      refine ⟨hcb, n, lt_of_not_ge ?_⟩
      intro hcx
      exact (not_lt_of_ge (halfRank_mono_left hcx hc (hwf n))) hn
    · rintro ⟨hcb, n, hnc⟩
      have hc : (Icc c b).IsWF := (hwf n).mono
        (fun _ z => ⟨hnc.le.trans z.1, z.2⟩)
      refine ⟨hcb, (closedBound_iff_rank_le hc).2 ?_⟩
      rw [closedRank_eq_succ_halfRank hcb hc]
      exact Order.succ_le_iff.mpr ((halfRank_mono_left hnc.le (hwf n) hc).trans_lt
        (hstrict n))
  refine ⟨δ, hδ, hs, ?_, ?_⟩
  · change S.Nonempty
    rw [hs]
    exact ⟨x 0, hbelow 0, 1, hdown 0⟩
  · change ¬ ∃ c, IsLeast S c
    rw [hs]
    rintro ⟨c, ⟨_, n, hnc⟩, hleast⟩
    exact (not_le_of_gt hnc) (hleast (show x n ∈ {c : L | c ≤ b ∧ ∃ k, x k < c}
      from ⟨hbelow n, n + 1, hdown n⟩))

#print axioms exact_least_free_cut

end AFHarrisonPlateauRanks
