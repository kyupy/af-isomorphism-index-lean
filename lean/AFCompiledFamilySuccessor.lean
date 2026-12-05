import AFActualUniformScalars
import AFCompiledCandidate
import AFScheduledNumericStepActual

namespace AFCompiledFamilySuccessor
open AFRecoveredUniformFamily AFCompiledCandidate AFCandidatePrefix AFEffectiveTree
open AFDenseStageCode AFDenseEqualityActual AFScheduledNumericStep

theorem agrees (F : Family) (e n k : ℕ) :
    test (Pad F) (Nat.pair e n) k = AFSchedulerSearch.tryLayout (Pad F e) labels n k :=
  test_at (Pad F) e n k

theorem actualProgram (F : Family)
    (hM : Primrec₂ (fun e n => (F.program e).accepts n))
    (hL : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    ∃ idx : ℕ → ℕ, Primrec idx ∧
      ∀ e, ImplementsStep (Pad F e) labels (fun i n => (Denumerable.ofNat Nat.Partrec.Code (idx i)).eval n) e := by
  let G := AFActualUniformScalars.generatorRecode F
  have hG : Primrec₂ G := AFActualUniformScalars.generatorRecode_primrec F hM hL
  have ha : GeneratorAgreement (Pad F) G := AFActualUniformScalars.generatorRecode_exact F
  obtain ⟨c,hc,he⟩ := issue_of_generator (Pad F) G hG.to_comp ha (Encodable.encode (0 : QI))
  refine ⟨fun e => Encodable.encode (c.curry e),hc,?_⟩
  intro e i x
  exact (he e (symbolCode (Pad F e) labels ⟨i,x⟩)).trans
    (implements_of_agreement F (test (Pad F)) (agrees F) e i x)

#print axioms actualProgram
end AFCompiledFamilySuccessor
