import AFRecoveredReserveDescent
import AFRecoveredOmegaSourceSpec

/-! Exact staged source for the recovered AF construction. Positive abstract
Harrison classification is exposed separately from the executable names and
from the checked reserve-class obstruction. -/
namespace AFReserveRecoveredStage

open AFKleeneBrouwer AFRecoveredUniformFamily AFRecoveredOmegaKB
open AFReserveSyntheticKB AFReservedHierarchyClosure
open AFRecoveredOmegaSourceSpec
open scoped Matrix.Norms.L2Operator

abbrev shifted (trees : ℕ → Tree) : ℕ → Tree :=
  AFSynchronizedTrees.withReference fullTree trees

noncomputable abbrev productTree (trees : ℕ → Tree) (i : ℕ) : Tree :=
  AFSyntheticKBOrder.syntheticTree (shifted trees i) fixedTree

noncomputable abbrev recovered (trees : ℕ → Tree) : Family :=
  AFRecoveredReserveDescent.actualFamily trees

private theorem shifted_primrec {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    Primrec₂ (fun i s => (shifted trees i).accepts s) := by
  change Primrec (fun p : ℕ × List ℕ => (shifted trees p.1).accepts p.2)
  have hP : Primrec (fun p : ℕ × List ℕ =>
      if p.1 = 0 then true else (trees p.1.pred).accepts p.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const true)
      (h.comp (Primrec.pred.comp Primrec.fst) Primrec.snd)
  apply hP.of_eq
  rintro ⟨i, s⟩
  cases i <;> simp [shifted, AFSynchronizedTrees.withReference, fullTree]

theorem recovered_domain_primrec {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    Primrec₂ (fun i a => ((recovered trees).program i).accepts a) :=
  (withReference_domain_primrec h).comp₂ Primrec₂.left
    ((Primrec.snd.comp Primrec.unpair).comp₂ Primrec₂.right)

theorem recovered_comparison_primrec (trees : ℕ → Tree) :
    Primrec (fun p : ℕ × ℕ × ℕ => ((recovered trees).program p.1).before p.2.1 p.2.2) := by
  let hA : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
  let hB : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)
  have h₁ := Primrec.fst.comp hA
  have h₂ := Primrec.fst.comp hB
  have hOrder := (actual_comparison_primrec fullTree).comp
    (Primrec.snd.comp hA) (Primrec.snd.comp hB)
  exact Primrec.or.comp ((Primrec.nat_lt.comp h₁ h₂).decide)
    (Primrec.and.comp ((Primrec.eq.comp h₁ h₂).decide) hOrder)

theorem reference_branch (trees : ℕ → Tree) : HasBranch (shifted trees 0) :=
  ⟨fun _ => 0, fun _ => rfl⟩

theorem recovered_wf_exact (trees : ℕ → Tree) (i : ℕ) :
    WellFounded ((· < ·) : Input (recovered trees) i → Input (recovered trees) i → Prop) ↔
      ¬ HasBranch (shifted trees i) :=
  family_wf_exact fixedTree (shifted trees) fixedTree_hasBranch i

theorem reference_not_wf (trees : ℕ → Tree) :
    ¬ WellFounded ((· < ·) : Input (recovered trees) 0 → Input (recovered trees) 0 → Prop) :=
  fun h => (recovered_wf_exact trees 0).1 h (reference_branch trees)

theorem recovered_succ_wf_exact (trees : ℕ → Tree) (i : ℕ) :
    WellFounded ((· < ·) : Input (recovered trees) (i + 1) → Input (recovered trees) (i + 1) → Prop) ↔
      ¬ HasBranch (trees i) :=
  recovered_wf_exact trees (i + 1)

/-- Exact positive classifier inputs. The effectivity and the two exclusions
concern the existing Boolean program, with canonical natural word names. -/
structure PositiveInput (S : Tree) : Prop where
  branch : HasBranch S
  recursiveTree : Primrec S.accepts
  noReserveBranch : ∀ z : ℕ → ℕ,
    (∀ n, S.accepts (wordPrefix z n) = true) → ¬ InClass z
  noReserveDescent : ∀ g : ℕ → AFSyntheticKBOrder.Point (AFSyntheticKBOrder.codeTree S),
    (∀ n, AFSyntheticKBOrder.Before (AFSyntheticKBOrder.codeTree S) (g (n + 1)) (g n)) →
      ¬ InClass (fun n => (g n).val)

theorem positive_input {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s)) (i : ℕ)
    (hp : HasBranch (shifted trees i)) : PositiveInput (productTree trees i) where
  branch := (AFSyntheticKBOrder.synthetic_hasBranch_iff _ _).2 ⟨hp, fixedTree_hasBranch⟩
  recursiveTree := (sync_membership_primrec (shifted_primrec h)).comp
    (Primrec.const i) Primrec.id
  noReserveBranch := fun _ => sync_excludes (shifted trees i)
  noReserveDescent := actual_no_class_descent (shifted trees i)

/-- Everything preceding positive classification, for the actual recovered
family. The Boolean algorithms compute membership and comparisons; this
certificate does not assert that well-foundedness itself is decidable. -/
structure Staged (trees : ℕ → Tree) : Prop where
  domain : Primrec₂ (fun i a => ((recovered trees).program i).accepts a)
  before : Primrec (fun p : ℕ × ℕ × ℕ => ((recovered trees).program p.1).before p.2.1 p.2.2)
  referenceBranch : HasBranch (shifted trees 0)
  referenceNotWF :
    ¬ WellFounded ((· < ·) : Input (recovered trees) 0 → Input (recovered trees) 0 → Prop)
  wfShifted : ∀ i,
    WellFounded ((· < ·) : Input (recovered trees) (i + 1) → Input (recovered trees) (i + 1) → Prop) ↔
      ¬ HasBranch (trees i)
  noReserveDescent : ∀ (i) (g : ℕ → Input (recovered trees) i),
    (∀ n, g (n + 1) < g n) → ¬ InClass (fun n => (g n).index)
  positiveInput : ∀ i, HasBranch (shifted trees i) → PositiveInput (productTree trees i)

theorem staged {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s)) : Staged trees where
  domain := recovered_domain_primrec h
  before := recovered_comparison_primrec trees
  referenceBranch := reference_branch trees
  referenceNotWF := reference_not_wf trees
  wfShifted := recovered_succ_wf_exact trees
  noReserveDescent := AFRecoveredReserveDescent.actualFamily_no_class_descent trees
  positiveInput := positive_input h

/-- The outstanding one-sided classifier, specialized to the actual
synchronized trees (including the reference). No claim about negative
input order types or equivalence of this class with standard HYP. -/
def PositiveClassifier (trees : ℕ → Tree) (κ : Ordinal.{0}) : Prop :=
  ∀ i, PositiveInput (productTree trees i) → KBHarrisonTail κ (productTree trees i)

theorem conditional_source {trees : ℕ → Tree} {κ : Ordinal.{0}}
    (h : Primrec₂ (fun i s => (trees i).accepts s))
    (hκ : ∀ ⦃a b : Ordinal.{0}⦄, a < κ → b < κ → a + b < κ)
    (classifier : PositiveClassifier trees κ) :
    AFRecoveredFixedTarget.SourceSpec (recovered trees) (sourceTrees (shifted trees)) 0 :=
  sourceSpec_of_harrison_tails fixedTree (shifted trees) 0 fixedTree_hasBranch
    (reference_branch trees) hκ (fun i hi => classifier i ((staged h).positiveInput i hi))

/-- One conditional checkpoint, on the actual recovered family, from the
checked source through the existing rank transport at every shifted index. -/
theorem conditional_rank_checkpoint {trees : ℕ → Tree} {κ : Ordinal.{0}}
    (h : Primrec₂ (fun i s => (trees i).accepts s))
    (hκ : ∀ ⦃a b : Ordinal.{0}⦄, a < κ → b < κ → a + b < κ)
    (classifier : PositiveClassifier trees κ) :
    Staged trees ∧
    AFRecoveredFixedTarget.SourceSpec (recovered trees) (sourceTrees (shifted trees)) 0 ∧
    ∀ i, Nonempty (AFPrimeObstruction.QuotientRankIntertwining.ConeUnitIso
      (AFRecoveredFixedTarget.R (recovered trees) (i + 1))
      (AFRecoveredFixedTarget.R (recovered trees) 0)) ↔ HasBranch (trees i) := by
  let spec := conditional_source h hκ classifier
  exact ⟨staged h, spec, fun i => AFRecoveredFixedTarget.quotient_exact (recovered trees) spec (i + 1)⟩

end AFReserveRecoveredStage
