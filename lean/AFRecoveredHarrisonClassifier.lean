import AFReserveRecoveredStage
import AFHarrisonReserveClassifier
import AFHarrisonAllBlocks
import AFChurchKleeneSum

/-! Finish the one-sided classifier on the actual synchronized accepted names. -/
namespace AFRecoveredHarrisonClassifier

open AFKleeneBrouwer AFReserveRecoveredStage AFHarrisonReserveClassifier AFRecoveredUniformFamily

theorem positiveClassifier {trees : ℕ → Tree}
    (_h : Primrec₂ (fun i s => (trees i).accepts s)) :
    PositiveClassifier trees AFChurchKleene.omegaCK := by
  intro i input
  let S := productTree trees i
  have hb : Primrec₂ (AFSyntheticKBOrder.codeTree S).before :=
    AFReserveSyntheticKB.codeComparison_primrec S
  let M := kbPresentation S input.recursiveTree hb
  have noDesc := kbNoClassDescent S input.noReserveDescent
  have allWF := AFHarrisonPlateauWitness.all_blocks_wf M noDesc
  exact canonicalRawTailOfAllWF S input.recursiveTree hb input.branch input.noReserveDescent allWF

/-- Every positive recovered program has exactly the ordinary Harrison
order type on its accepted natural names; the isomorphism is abstract. -/
theorem recovered_orderType {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s))
    (i : ℕ) (hi : HasBranch (shifted trees i)) :
    Nonempty (Input (recovered trees) i ≃o AFHarrisonTail.HarrisonCells AFChurchKleene.omegaCK ℚ) := by
  have hTail := positiveClassifier h i (positive_input h i hi)
  exact AFRecoveredOmegaSourceSpec.common_harrison_of_kb_tail AFReserveSyntheticKB.fixedTree
    (shifted trees i) (fun {_ _} ha hb => AFChurchKleeneSum.add_lt_omegaCK ha hb) hTail

end AFRecoveredHarrisonClassifier

#print axioms AFRecoveredHarrisonClassifier.positiveClassifier

#print axioms AFRecoveredHarrisonClassifier.recovered_orderType
