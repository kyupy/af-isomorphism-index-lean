import AFCompiledComputableMembership

namespace AFCompiledFamilySuccessor
open AFActualUniformScalars AFRecoveredUniformFamily AFCompiledCandidate AFCandidateVerifier AFCandidatePrefix
open AFEffectiveTree

theorem stage_of_decoder (F : Family) {G : ℕ → ℕ → Option ℕ} (hg : Computable₂ G)
    (ha : GeneratorAgreement (Pad F) G) : Computable₂ (stage F) := by
  have h : Computable (fun z : ℕ × ℕ => projected (Pad F z.1) labels z.2) :=
    (prefix_pr (scalarPrograms_c (Pad F) G hg ha)).of_eq_tot
      (fun z => (prefix_exact (Pad F z.1) labels z.2).symm ▸ Part.mem_some _)
  exact (Computable.fst.comp h).to₂

theorem actualStage_computable_membership (F : Family)
    (hm : Computable₂ (fun e n => (F.program e).accepts n))
    (hl : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Computable₂ (stage F) :=
  stage_of_decoder F (generator_c F hm hl) (generatorRecode_exact F)

theorem actualStage (F : Family)
    (hm : Primrec₂ (fun e n => (F.program e).accepts n))
    (hl : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Computable₂ (stage F) := actualStage_computable_membership F hm.to_comp hl

#print axioms actualStage_computable_membership
end AFCompiledFamilySuccessor
