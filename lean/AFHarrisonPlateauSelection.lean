import AFHarrisonPlateauRanks

/-! Pure selected step and reserve-class closure. Ill-founded targets in the
strict comparison are allowed; their descending-sequence witnesses are
arithmetical in the presentation. No selection of the whole class is assumed. -/

open Set
open scoped Ordinal
universe u

namespace AFHarrisonPlateauRanks

variable {L : Type u} [LinearOrder L]

/-- A final point of the target past an embedded copy of the source. -/
def StrictCompare (x y b : L) : Prop :=
  ∃ z : Icc y b, Nonempty (((· < ·) : Icc x b → Icc x b → Prop) ↪r
    ((· < ·) : Iio z → Iio z → Prop))

/-- The plateau witness admits a single analytic function code: isomorphisms
for the middle intervals; a descending sequence or a strict embedding on the left. -/
def Step (a b x : L) : Prop :=
  x < a ∧
    (∀ c, x ≤ c → c < a →
      Nonempty (((· < ·) : Icc x b → Icc x b → Prop) ≃r
        ((· < ·) : Icc c b → Icc c b → Prop))) ∧
    (∀ c, c < x → ¬ (Icc c b).IsWF ∨ StrictCompare x c b)

theorem strictCompare_iff {x y b : L} (hx : (Icc x b).IsWF)
    (hy : (Icc y b).IsWF) :
    StrictCompare x y b ↔ closedRank x b hx < closedRank y b hy := by
  let : WellFoundedLT (Icc x b) := hx
  let : WellFoundedLT (Icc y b) := hy
  constructor
  · rintro ⟨z, e⟩
    have he := Ordinal.type_le_iff'.mpr e
    rw [Ordinal.type_Iio_lt] at he
    exact he.trans_lt (Ordinal.typein_lt_type (· < ·) z)
  · intro h
    obtain ⟨e⟩ := Ordinal.type_lt_iff.mp h
    exact ⟨e.top, ⟨e.subrelIso.symm.toRelEmbedding⟩⟩

theorem closedRank_mono_left {x y b : L} (hxy : x ≤ y)
    (hx : (Icc x b).IsWF) (hy : (Icc y b).IsWF) :
    closedRank y b hy ≤ closedRank x b hx := by
  let : WellFoundedLT (Icc x b) := hx
  let : WellFoundedLT (Icc y b) := hy
  apply Ordinal.type_le_iff'.2
  exact ⟨⟨Set.embeddingOfSubset _ _ (fun _ z => ⟨hxy.trans z.1, z.2⟩), Iff.rfl⟩⟩

theorem step_wf {a b x : L} (h : Step a b x)
    (hex : ∃ y < a, (Icc y b).IsWF) : (Icc x b).IsWF := by
  obtain ⟨y, hya, hy⟩ := hex
  rcases le_total x y with hxy | hyx
  · let : WellFoundedLT (Icc y b) := hy
    obtain ⟨e⟩ := h.2.1 y hxy hya
    exact e.toRelEmbedding.wellFounded'
  · exact hy.mono (fun _ z => ⟨hyx.trans z.1, z.2⟩)

theorem step_unique {a b x y : L} (hx : Step a b x) (hy : Step a b y)
    (hex : ∃ z < a, (Icc z b).IsWF) : x = y := by
  have hxf := step_wf hx hex
  have hyf := step_wf hy hex
  have impossible {x y : L} (hx : Step a b x) (hy : Step a b y)
      (hxf : (Icc x b).IsWF) (hyf : (Icc y b).IsWF) (hlt : x < y) : False := by
    obtain ⟨e⟩ := hx.2.1 y hlt.le hy.1
    have hs := (strictCompare_iff hyf hxf).mp ((hy.2.2 x hlt).resolve_left
      (fun h => h hxf))
    let : WellFoundedLT (Icc x b) := hxf
    let : WellFoundedLT (Icc y b) := hyf
    have he : closedRank x b hxf = closedRank y b hyf := e.ordinalType_congr
    exact (ne_of_lt hs) he.symm
  rcases lt_trichotomy x y with h | h | h
  · exact (impossible hx hy hxf hyf h).elim
  · exact h
  · exact (impossible hy hx hyf hxf h).elim

/-- Existence of the selected step uses the least-point premise on just one
bounded test at a time. -/
theorem step_exists {a b : L} {κ : Ordinal.{u}} (hex : ∃ y < a, (Icc y b).IsWF)
    (hsmall : ∀ y < a, ∀ h : (Icc y b).IsWF, closedRank y b h < κ)
    (hleast : ∀ δ : Ordinal.{u}, δ < κ → {x : L | x < a ∧ ClosedBound x b δ}.Nonempty →
      ∃ x, IsLeast {x : L | x < a ∧ ClosedBound x b δ} x) :
    ∃ x, Step a b x := by
  let ranks : Set Ordinal.{u} :=
    {δ | ∃ y < a, ∃ h : (Icc y b).IsWF, closedRank y b h = δ}
  obtain ⟨y, hya, hyf⟩ := hex
  have hne : ranks.Nonempty := ⟨closedRank y b hyf, y, hya, hyf, rfl⟩
  have hfw : ranks.IsWF := Set.IsWF.of_wellFoundedLT ranks
  let δ := hfw.min hne
  obtain ⟨z, hza, hzf, hz⟩ := hfw.min_mem hne
  have hδκ : δ < κ := by
    rw [show δ = closedRank z b hzf from hz.symm]
    exact hsmall z hza hzf
  obtain ⟨x, hxl⟩ := hleast δ hδκ
    ⟨z, hza, (closedBound_iff_rank_le hzf).2 hz.le⟩
  obtain ⟨hxa, hxb⟩ := hxl.1
  have hxf := closedBound_wf hxb
  have hlower (c : L) (hca : c < a) (hcf : (Icc c b).IsWF) :
      δ ≤ closedRank c b hcf :=
    hfw.min_le hne (show closedRank c b hcf ∈ ranks from ⟨c, hca, hcf, rfl⟩)
  have hδx : closedRank x b hxf = δ :=
    le_antisymm ((closedBound_iff_rank_le hxf).mp hxb) (hlower x hxa hxf)
  refine ⟨x, hxa, ?_, ?_⟩
  · intro c hxc hca
    have hcf : (Icc c b).IsWF :=
      hxf.mono (fun _ z' => ⟨hxc.trans z'.1, z'.2⟩)
    have hcδ : closedRank c b hcf = δ := le_antisymm
      ((closedRank_mono_left hxc hxf hcf).trans hδx.le) (hlower c hca hcf)
    let : WellFoundedLT (Icc x b) := hxf
    let : WellFoundedLT (Icc c b) := hcf
    exact Ordinal.type_eq.mp (hδx.trans hcδ.symm)
  · intro c hcx
    by_cases hcf : (Icc c b).IsWF
    · have hca := hcx.trans hxa
      have hcδ : δ < closedRank c b hcf := by
        apply lt_of_not_ge
        intro hc
        exact (not_le_of_gt hcx) (hxl.2 (show c < a ∧ ClosedBound c b δ
          from ⟨hca, (closedBound_iff_rank_le hcf).2 hc⟩))
      exact Or.inr ((strictCompare_iff hxf hcf).mpr (hδx.trans_lt hcδ))
    · exact Or.inl hcf

#print axioms strictCompare_iff
#print axioms step_exists
#print axioms step_unique

end AFHarrisonPlateauRanks
