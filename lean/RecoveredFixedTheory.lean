import RecoveredUniformFamily
import PaddedMatrixTheory
import PaddedIsoReduction

/-! Relabel the actually computed ordinal-code completion into the
least-bearing ordinal cells used in the checked finite tracial game.
No replacement of completed algebras or named traces is necessary. -/
namespace AFRecoveredFixedTheory

open AFRecoveredUniformFamily AFScheduledMatrix AFContinuousGame
open AFPrimeObstruction AFPrimeObstruction.ScaledRankBatch
open AFPrimeObstruction.FiniteStageExtraction AFPadding AFTraceKernel
open scoped Ordinal Matrix.Norms.L2Operator

noncomputable section

abbrev cellRank : Ordinal.{0} := Ordinal.omega0 * (Ordinal.omega0 * Ordinal.omega0)
abbrev Index (F : Family) (e : ℕ) := Unit ⊕ₗ Input F e
abbrev OrdinalPad (F : Family) (e : ℕ) := AFPadding.Blocks (Index F e) cellRank

private theorem cap_eq : AFEffectivePadding.cap = cellRank := by
  simp [cellRank, pow_succ, mul_assoc]

def relabelOrder (F : Family) (e : ℕ) : Pad F e ≃o OrdinalPad F e := by
  refine Prod.Lex.prodLexCongr (OrderIso.refl (Index F e)) ?_
  have h : AFEffectivePadding.Code ≃o (Ordinal.omega0 ^ AFEffectivePadding.cap).ToType :=
    AFEffectivePadding.codeOrderIso.trans Ordinal.ToType.mk
  exact cap_eq ▸ h

theorem leastIndex (F : Family) (e : ℕ) : HasLeastIndex (Index F e) := by
  refine ⟨toLex (Sum.inl ()), fun q ↦ ?_⟩
  rcases q with q | q
  · cases q
    exact le_rfl
  · exact Sum.Lex.inl_le_inr _ _

abbrev OrdinaryKernel (F : Family) (e : ℕ) :=
  ↥(AFTreeSupport.treeGroup (α := OrdinalPad F e) labels)

def relabelScale (F : Family) (e : ℕ) :
    ScaledIso (AFBasisAvailability.Kernel (Pad F e) labels) (OrdinaryKernel F e) :=
  ScaledIso.fromKernel (PaddedIsoReduction.treeGroupOfOrderIso labels (relabelOrder F e))

def relabelIdentification (F : Family) (e : ℕ) :
    QuotientIdentification (computedRankSystem (Pad F e) labels) (OrdinaryKernel F e) where
  equiv := (computedIdentification (Pad F e) labels).equiv.trans (relabelScale F e).equiv
  unit_eq := (congrArg (relabelScale F e).equiv
    (computedIdentification (Pad F e) labels).unit_eq).trans (relabelScale F e).map_unit
  cone_iff x := by
    rw [(computedIdentification (Pad F e) labels).cone_iff]
    let S := relabelScale F e
    let y := (computedIdentification (Pad F e) labels).equiv x
    change Pos y ↔ Pos (S.equiv y)
    simpa only [Pos, map_zero] using (S.map_le 0 y).symm

@[simp] theorem relabel_trace (F : Family) (e : ℕ) :
    (relabelIdentification F e).trace = (computedIdentification (Pad F e) labels).trace := rfl

abbrev model (F : Family) (e : ℕ) :=
  tracialModel (Algebra F e) (computedAFTrace (Pad F e) labels).toLinearMap
    (concrete_atom_moduli (computedAFTrace (Pad F e) labels))

theorem same_named_tracial_theory (F : Family) (e r : ℕ) {k : ℕ}
    (φ : Sentence TracialLanguage k) :
    φ.eval (model F e) (model F e).emptyEnv =
      φ.eval (model F r) (model F r).emptyEnv :=
  PaddedMatrixTheory.padded_matrix_sentence_values_eq (X := Index F e) (Y := Index F r)
    labels (leastIndex F e) (leastIndex F r) (relabelIdentification F e)
    (relabelIdentification F r) (computedAFPresentation (Pad F e) labels)
    (computedAFPresentation (Pad F r) labels) φ

end
end AFRecoveredFixedTheory

#print axioms AFRecoveredFixedTheory.relabel_trace
#print axioms AFRecoveredFixedTheory.same_named_tracial_theory
