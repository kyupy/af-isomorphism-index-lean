import RecoveredUniformFamily
import PaddedIsoReduction
import CompletedRankIso

/-! The fixed-target classification on actual completed outputs. The
core proof isolates rank reflection so that the independent analytic
converse may be imported without rebuilding this layer. -/
namespace AFRecoveredFixedTarget

open AFRecoveredUniformFamily AFScheduledMatrix
open AFPrimeObstruction AFPrimeObstruction.PaddedIsoReduction
open AFPrimeObstruction.QuotientRankIntertwining AFPrimeObstruction.ScaledRankBatch
open AFPrimeObstruction.FiniteStageExtraction AFTraceKernel
open scoped Matrix.Norms.L2Operator

noncomputable section

variable (F : Family)
abbrev Kernel (e : ℕ) := AFBasisAvailability.Kernel (Pad F e) labels
abbrev R (e : ℕ) := computedRankSystem (Pad F e) labels
abbrev I (e : ℕ) := computedIdentification (Pad F e) labels

def tags : PrimeTags :=
  ⟨labels, AFEffectiveTree.primeLabels_isPrime, AFEffectiveTree.primeLabels_strictMono.injective⟩

/-- The exact supplied tree-to-order specification. In particular an
ill-founded reference and common order type of the positive inputs are
premises, not facts deduced from a decision procedure. -/
def HasBranch (T : List ℕ → Bool) : Prop :=
  ∃ x : ℕ → ℕ, ∀ n, T ((List.range n).map x) = true

structure SourceSpec (trees : ℕ → List ℕ → Bool) (r : ℕ) : Prop where
  ref_branch : HasBranch (trees r)
  wf_exact (e : ℕ) : WellFounded ((· < ·) : Input F e → Input F e → Prop) ↔
    ¬HasBranch (trees e)
  positive_iso (e : ℕ) : HasBranch (trees e) → Nonempty (Input F e ≃o Input F r)

private theorem pad_wf (e : ℕ) :
    WellFounded ((· < ·) : Pad F e → Pad F e → Prop) ↔
      WellFounded ((· < ·) : Input F e → Input F e → Prop) :=
  AFEffectivePadding.padded_wf_iff (Input F e)

theorem scaled_exact {trees : ℕ → List ℕ → Bool} {r : ℕ}
    (h : SourceSpec F trees r) (e : ℕ) :
    Nonempty (ScaledIso (Kernel F e) (Kernel F r)) ↔ HasBranch (trees e) := by
  classical
  constructor
  · intro hi
    by_contra hn
    exact scaledIso_separates tags ((pad_wf F e).mpr ((h.wf_exact e).mpr hn))
      (fun hwf ↦ (h.wf_exact r).mp ((pad_wf F r).mp hwf) h.ref_branch) hi
  · intro hb
    obtain ⟨E⟩ := h.positive_iso e hb
    exact ⟨ScaledIso.fromKernel (treeGroupOfOrderIso labels (AFEffectivePadding.paddedCongr E))⟩

private theorem pos_of_sub {H : Type*} [AddCommGroup H] (x y : AFTraceKernel.Group H) :
    Le x y ↔ Pos (y-x) := by
  simp only [Le, Pos, map_zero, map_sub, sub_pos]
  exact or_congr ⟨fun h ↦ (sub_eq_zero.mpr h.symm).symm,
    fun h ↦ (sub_eq_zero.mp h.symm).symm⟩ Iff.rfl

def liftRank {e r : ℕ} (S : ScaledIso (Kernel F e) (Kernel F r)) : ConeUnitIso (R F e) (R F r) where
  equiv := (I F e).equiv.trans (S.equiv.trans (I F r).equiv.symm)
  map_unit := by
    change (I F r).equiv.symm (S.equiv ((I F e).equiv (rankUnit (R F e)))) = _
    rw [(I F e).unit_eq, S.map_unit, ← (I F r).unit_eq, AddEquiv.symm_apply_apply]
  cone_iff x := by
    rw [(I F e).cone_iff, (I F r).cone_iff]
    change Pos ((I F e).equiv x) ↔
      Pos ((I F r).equiv ((I F r).equiv.symm (S.equiv ((I F e).equiv x))))
    rw [AddEquiv.apply_symm_apply]
    simpa only [Pos, map_zero] using (S.map_le 0 ((I F e).equiv x)).symm

def reflectRank {e r : ℕ} (S : ConeUnitIso (R F e) (R F r)) :
    ScaledIso (Kernel F e) (Kernel F r) where
  equiv := (I F e).equiv.symm.trans (S.equiv.trans (I F r).equiv)
  map_unit := by
    change (I F r).equiv (S.equiv ((I F e).equiv.symm unit)) = _
    rw [← (I F e).unit_eq, AddEquiv.symm_apply_apply, S.map_unit, (I F r).unit_eq]
  map_le x y := by
    let E := (I F e).equiv.symm.trans (S.equiv.trans (I F r).equiv)
    change Le (E x) (E y) ↔ Le x y
    rw [pos_of_sub, pos_of_sub, ← map_sub]
    let z := (I F e).equiv.symm (y-x)
    have hz : (I F e).equiv z = y-x := AddEquiv.apply_symm_apply _ _
    have hh := (((I F e).cone_iff z).symm.trans (S.cone_iff z)).trans
      ((I F r).cone_iff (S.equiv z))
    rw [hz] at hh
    exact hh.symm

theorem quotient_exact {trees : ℕ → List ℕ → Bool} {r : ℕ}
    (h : SourceSpec F trees r) (e : ℕ) :
    Nonempty (ConeUnitIso (R F e) (R F r)) ↔ HasBranch (trees e) := by
  rw [← scaled_exact F h e]
  exact ⟨fun ⟨S⟩ ↦ ⟨reflectRank F S⟩, fun ⟨S⟩ ↦ ⟨liftRank F S⟩⟩

theorem fixed_target_of_reflection {trees : ℕ → List ℕ → Bool} {r : ℕ}
    (h : SourceSpec F trees r) (e : ℕ)
    (reflects : Nonempty (Algebra F e ≃⋆ₐ[ℂ] Algebra F r) →
      Nonempty (ConeUnitIso (R F e) (R F r))) :
    Nonempty (Algebra F e ≃⋆ₐ[ℂ] Algebra F r) ↔ HasBranch (trees e) := by
  rw [← quotient_exact F h e]
  refine ⟨reflects, ?_⟩
  rintro ⟨S⟩
  obtain ⟨E,_⟩ := completed_star_iso_of_rank_iso S (computedAFPresentation (Pad F e) labels)
      (computedAFPresentation (Pad F r) labels)
  exact ⟨E⟩

end
end AFRecoveredFixedTarget

#print axioms AFRecoveredFixedTarget.scaled_exact
#print axioms AFRecoveredFixedTarget.quotient_exact
#print axioms AFRecoveredFixedTarget.fixed_target_of_reflection
