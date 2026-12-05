import RecoveredFixedTarget
import AFRecoveredOmegaKB
import AFHarrisonTail

/-! Finish the source interface once the positive synchronized KB orders
have been classified. No such classification is proved here. -/
namespace AFRecoveredOmegaSourceSpec

open AFRecoveredUniformFamily AFRecoveredOmegaKB
open AFKleeneBrouwer

variable (K : Tree) (trees : ℕ → Tree) (r : ℕ)

abbrev sourceTrees : ℕ → List ℕ → Bool := fun e => (trees e).accepts

/-- Supply exactly the remaining positive-order transport, with no
assumption needed on negative-input order types. -/
theorem sourceSpec_of_positive_iso
    (hK : HasBranch K) (hr : HasBranch (trees r))
    (positive : ∀ e, HasBranch (trees e) →
      Nonempty (Input (family K trees) e ≃o Input (family K trees) r)) :
    AFRecoveredFixedTarget.SourceSpec (family K trees) (sourceTrees trees) r where
  ref_branch := hr
  wf_exact e := family_wf_exact K trees hK e
  positive_iso := positive

/-- It suffices to transport each positive input to a common linear order.
The reference has a positive transport because its branch is supplied. -/
theorem sourceSpec_of_common_order
    {M : Type*} [LinearOrder M]
    (hK : HasBranch K) (hr : HasBranch (trees r))
    (positive : ∀ e, HasBranch (trees e) → Nonempty (Input (family K trees) e ≃o M)) :
    AFRecoveredFixedTarget.SourceSpec (family K trees) (sourceTrees trees) r := by
  apply sourceSpec_of_positive_iso K trees r hK hr
  intro e he
  obtain ⟨Er⟩ := positive r hr
  obtain ⟨Ee⟩ := positive e he
  exact ⟨Ee.trans Er.symm⟩

/-- The one-sided classification output required for a synchronized KB
order. The witnesses are abstract order isomorphisms, with no effectivity
assertion. The small ordinal tail may depend on the tree. -/
def KBHarrisonTail (κ : Ordinal.{0}) (S : Tree) : Prop :=
  ∃ γ : Ordinal.{0}, γ < κ ∧ Nonempty
    ((fun a b : Node S => Lt a.val b.val) ≃r
      (fun a b : AFHarrisonTail.HarrisonCells κ ℚ ⊕ₗ γ.ToType => a < b))

/-- Decode the natural base names, then use their ω-sum iso and abstract
tail absorption. The resulting common order has no ordinal tail. -/
theorem common_harrison_of_kb_tail (T : Tree) {κ : Ordinal.{0}}
    (hκ : ∀ ⦃a b : Ordinal.{0}⦄, a < κ → b < κ → a + b < κ)
    (tail : KBHarrisonTail κ (AFSyntheticKBOrder.syntheticTree T K)) :
    letI : Fact (Correct (program T K)) := ⟨program_correct T K⟩
    Nonempty (Point (program T K) ≃o AFHarrisonTail.HarrisonCells κ ℚ) := by
  let _ : Fact (Correct (program T K)) := ⟨program_correct T K⟩
  let _ : Fact (Correct (baseProgram T K)) := ⟨base_correct T K⟩
  obtain ⟨γ, hγ, ⟨classify⟩⟩ := tail
  obtain ⟨absorb⟩ := AFHarrisonTail.rat_harrison_tail_orderIso hγ hκ
  let baseIso : Point (baseProgram T K) ≃o
      (AFHarrisonTail.HarrisonCells κ ℚ ⊕ₗ γ.ToType) :=
    OrderIso.ofRelIsoLT ((baseNodeRelIso T K).trans classify)
  let sumIso := Prod.Lex.prodLexCongr (OrderIso.refl ℕ) baseIso
  exact ⟨(programOrderIso T K).trans (sumIso.trans absorb)⟩

/-- Harrison-shaped outputs for positive inputs alone, with a common κ,
provide all of the positive transports needed by SourceSpec. -/
theorem sourceSpec_of_harrison_tails {κ : Ordinal.{0}}
    (hK : HasBranch K) (hr : HasBranch (trees r))
    (hκ : ∀ ⦃a b : Ordinal.{0}⦄, a < κ → b < κ → a + b < κ)
    (classify : ∀ e, HasBranch (trees e) →
      KBHarrisonTail κ (AFSyntheticKBOrder.syntheticTree (trees e) K)) :
    AFRecoveredFixedTarget.SourceSpec (family K trees) (sourceTrees trees) r :=
  sourceSpec_of_common_order K trees r hK hr
    (fun e he => common_harrison_of_kb_tail K (trees e) hκ (classify e he))

/-- Separate checking the classifier's eligibility condition from the
one-sided classification theorem itself. The synchronized branch is
constructed by the known product equivalence; neither hypothesis here
asserts anything about well-founded inputs. -/
theorem sourceSpec_of_one_sided_classification {κ : Ordinal.{0}}
    {Eligible : Tree → Prop}
    (hK : HasBranch K) (hr : HasBranch (trees r))
    (hκ : ∀ ⦃a b : Ordinal.{0}⦄, a < κ → b < κ → a + b < κ)
    (classify : ∀ S, HasBranch S → Eligible S → KBHarrisonTail κ S)
    (eligible : ∀ e, HasBranch (trees e) → Eligible (AFSyntheticKBOrder.syntheticTree (trees e) K)) :
    AFRecoveredFixedTarget.SourceSpec (family K trees) (sourceTrees trees) r :=
  sourceSpec_of_harrison_tails K trees r hK hr hκ (fun e he =>
    classify _ ((AFSyntheticKBOrder.synthetic_hasBranch_iff (trees e) K).mpr ⟨he, hK⟩)
      (eligible e he))

end AFRecoveredOmegaSourceSpec

#print axioms AFRecoveredOmegaSourceSpec.sourceSpec_of_positive_iso
#print axioms AFRecoveredOmegaSourceSpec.sourceSpec_of_common_order
#print axioms AFRecoveredOmegaSourceSpec.common_harrison_of_kb_tail
#print axioms AFRecoveredOmegaSourceSpec.sourceSpec_of_harrison_tails
#print axioms AFRecoveredOmegaSourceSpec.sourceSpec_of_one_sided_classification
