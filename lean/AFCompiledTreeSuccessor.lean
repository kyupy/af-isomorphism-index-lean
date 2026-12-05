import AFCompiledFamilyStage
import AFOmegaSourceIndex
import AFReserveRecoveredStage

namespace AFCompiledTreeSuccessor
open AFKleeneBrouwer AFRecoveredUniformFamily AFDenseEqualityActual
open AFCompiledFamilySuccessor AFOmegaSourceIndex
abbrev StepIndex (F : Family) (idx : ℕ → ℕ) : Prop :=
  ∀ e, ImplementsStep (Pad F e) labels (fun i n => (Denumerable.ofNat Nat.Partrec.Code (idx i)).eval n) e

theorem reserve {trees : ℕ → Tree} (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    Computable₂ (stage (AFReserveRecoveredStage.recovered trees)) ∧
    ∃ idx : ℕ → ℕ, Primrec idx ∧ StepIndex (AFReserveRecoveredStage.recovered trees) idx := by
  let hs := AFReserveRecoveredStage.staged h
  exact ⟨actualStage _ hs.domain hs.before, actualProgram _ hs.domain hs.before⟩

theorem source_before (K R : Tree) (F : ℕ → Tree) :
    Primrec (fun q : ℕ × ℕ × ℕ => ((source K R F).program q.1).before q.2.1 q.2.2) := by
  have hh : Primrec (fun q : ℕ × ℕ × ℕ => (AFRecoveredOmegaKB.program R K).before q.2.1 q.2.2) :=
    (program_before_primrec R K).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact hh.of_eq (fun _ => rfl)

theorem omega (K R : Tree) (F : ℕ → Tree) (hK : Computable K.accepts)
    (hR : Computable R.accepts) (hF : Computable₂ fun i s => (F i).accepts s) :
    Computable₂ (stage (source K R F)) ∧
    ∃ idx : ℕ → ℕ, Primrec idx ∧ StepIndex (source K R F) idx := by
  let hm := source_accepts_computable K R F hK hR hF
  let hl := source_before K R F
  exact ⟨actualStage_computable_membership _ hm hl, actualProgram_computable_membership _ hm hl⟩

#print axioms reserve
#print axioms omega
end AFCompiledTreeSuccessor
