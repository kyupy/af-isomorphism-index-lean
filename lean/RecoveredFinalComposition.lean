import RecoveredFixedTheory
import RecoveredFixedTarget
import StableRankRealization
import ScheduledSimpleMonotracial

/-! Final replacement composition. The source specification remains a
hypothesis; constructing its programs and extracting TM indices are
outside this module. -/
namespace AFRecoveredFinalComposition

open AFRecoveredUniformFamily AFRecoveredFixedTheory AFRecoveredFixedTarget
open AFScheduledMatrix AFContinuousGame AFPrimeObstruction
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem fixed_target_iff_branch (F : Family) {trees : ℕ → List ℕ → Bool} {r : ℕ}
    (h : SourceSpec F trees r) (e : ℕ) :
    Nonempty (Algebra F e ≃⋆ₐ[ℂ] Algebra F r) ↔ HasBranch (trees e) :=
  fixed_target_of_reflection F h e
    (StableRankRealization.ambient_starIso_iff_rankIso
      (computedAFPresentation (Pad F e) labels)
      (computedAFPresentation (Pad F r) labels)).mp

/-- The actual coded output is simple monotracial, has the same named
finite tracial theory as the fixed output, and is isomorphic to that
fixed output exactly when the source tree has an infinite branch. -/
theorem tree_family_end_to_end (F : Family) {trees : ℕ → List ℕ → Bool} {r : ℕ}
    (h : SourceSpec F trees r) (e : ℕ) :
    IsSimpleRing (Algebra F e) ∧
    (∃! σ : Algebra F e →L[ℂ] ℂ,
      AFTracialStage.Cyclic σ.toLinearMap ∧ (∀ x, 0 ≤ σ (star x * x)) ∧ σ 1 = 1) ∧
    (∀ (k : ℕ) (φ : Sentence TracialLanguage k),
      φ.eval (model F e) (model F e).emptyEnv =
        φ.eval (model F r) (model F r).emptyEnv) ∧
    (Nonempty (Algebra F e ≃⋆ₐ[ℂ] Algebra F r) ↔ HasBranch (trees e)) :=
  ⟨computedAF_isSimpleRing (Pad F e) labels, computedAF_unique_tracial_state (Pad F e) labels,
    fun _ φ ↦ same_named_tracial_theory F e r φ, fixed_target_iff_branch F h e⟩

end AFRecoveredFinalComposition

#print axioms AFRecoveredFinalComposition.fixed_target_iff_branch
#print axioms AFRecoveredFinalComposition.tree_family_end_to_end
