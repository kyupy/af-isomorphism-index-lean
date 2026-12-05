import AFArithmeticDispatcher
import AFCompiledFamilyStage

namespace AFArithmeticDispatcher
open AFProgramIndex AFRecoveredUniformFamily AFCompiledFamilySuccessor AFCompiledCandidate
open AFActualUniformScalars AFCandidatePrefix AFEffectiveTree AFDenseEqualityActual AFDenseStageCode

/-- Contract on genuine generated names. No claim is made about malformed operands. -/
structure CanonicalArithmetic (F : Family) (run : ℕ → Part ℕ) : Prop where
  add : ∀ e (x y : Name F e),
    run (input e (mkQuery 0 (encode F e x) (encode F e y))) =
      Part.some (semanticEval (AFActualProgramQueries.operations F)
        (input e (mkQuery 0 (encode F e x) (encode F e y))))
  mul : ∀ e (x y : Name F e),
    run (input e (mkQuery 1 (encode F e x) (encode F e y))) =
      Part.some (semanticEval (AFActualProgramQueries.operations F)
        (input e (mkQuery 1 (encode F e x) (encode F e y))))
  star : ∀ e (x : Name F e) b,
    run (input e (mkQuery 2 (encode F e x) b)) =
      Part.some (semanticEval (AFActualProgramQueries.operations F) (input e (mkQuery 2 (encode F e x) b)))
  scale : ∀ e (q : QI) (x : Name F e),
    run (input e (mkQuery 3 (Encodable.encode q) (encode F e x))) =
      Part.some (semanticEval (AFActualProgramQueries.operations F)
        (input e (mkQuery 3 (Encodable.encode q) (encode F e x))))
  zero : ∀ e a b,
    run (input e (mkQuery 7 a b)) =
      Part.some (semanticEval (AFActualProgramQueries.operations F) (input e (mkQuery 7 a b)))
  one : ∀ e a b,
    run (input e (mkQuery 8 a b)) =
      Part.some (semanticEval (AFActualProgramQueries.operations F) (input e (mkQuery 8 a b)))

theorem canonical_of_step (F : Family) (step : Step)
    (hs : ∀ e, ImplementsStep (Pad F e) labels step e) :
    CanonicalArithmetic F (run (actualDims F) step) where
  add e x y := (add_exact F step e (hs e) x y).trans (congrArg Part.some (semanticEval_input _ _ _).symm)
  mul e x y := (mul_exact F step e (hs e) x y).trans (congrArg Part.some (semanticEval_input _ _ _).symm)
  star e x b := (star_exact F step e x b).trans (congrArg Part.some (semanticEval_input _ _ _).symm)
  scale e q x := (scale_exact F step e q x).trans (congrArg Part.some (semanticEval_input _ _ _).symm)
  zero e a b := (zero_exact F step e a b).trans (congrArg Part.some (semanticEval_input _ _ _).symm)
  one e a b := (one_exact F step e a b).trans (congrArg Part.some (semanticEval_input _ _ _).symm)

def actualRun (F : Family) : ℕ → Part ℕ :=
  run (actualDims F) (rawRun (Pad F) (Encodable.encode (0 : QI)))

theorem actualRun_canonical (F : Family) : CanonicalArithmetic F (actualRun F) :=
  canonical_of_step F _ (AFScheduledNumericStep.implements_of_agreement F (test (Pad F)) (agrees F))

theorem actualRun_partrec (F : Family)
    (hm : Computable₂ (fun e n => (F.program e).accepts n))
    (hl : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Nat.Partrec (actualRun F) := by
  have hS := scalarPrograms_c (Pad F) (generatorRecode F) (generator_c F hm hl) (generatorRecode_exact F)
  exact run_partrec (actualDims_c F (actualStage_computable_membership F hm hl))
    (rawRun_partrec_of_scalars (Pad F) hS (Encodable.encode (0 : QI)))

theorem actualIndex (F : Family)
    (hm : Computable₂ (fun e n => (F.program e).accepts n))
    (hl : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    ∃ idx : ℕ → ℕ, Primrec idx ∧
      ∀ e q, (Denumerable.ofNat Code (idx e)).eval q = actualRun F (input e q) :=
  specialize (actualRun_partrec F hm hl)

#print axioms actualRun_canonical
#print axioms actualIndex
end AFArithmeticDispatcher
