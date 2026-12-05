import AFScheduledNumericStep
import AFSchedulerSearchActual
import AFSchedulerLayoutActual
import AFCanonicalNumericTransport
import AFDenseEqualityActual

namespace AFScheduledNumericStep

open AFNumericTransport AFSchedulerLayout AFSchedulerSearch
open AFRecoveredUniformFamily AFDenseEqualityActual AFDenseStageCode AFActualNumericTransport

/-- Agreement of the finite tester at numerical stage keys supplies the
one-step hypothesis of the actual cross-stage dense comparison. -/
theorem implements_of_agreement (F : Family) (test : ℕ → ℕ → Option RawLayout)
    (h : ∀ e n k, test (Nat.pair e n) k = tryLayout (Pad F e) labels n k)
    (e : ℕ) :
    ImplementsStep (Pad F e) labels (run test (Encodable.encode (0 : QI))) e := by
  intro i x
  have hkey : request e (symbolCode (Pad F e) labels ⟨i,x⟩) = Nat.pair e i := by
    exact congrArg (Nat.pair e) (symbol_stage (Pad F e) labels ⟨i,x⟩)
  unfold run
  rw [hkey, funext (h e i), family_layout_search, Part.map_some]
  simp only [build, projectedPacket, computed_packetLayout]
  exact congrArg Part.some (computed_oneStepCode (Pad F e) labels ⟨i,x⟩)

#print axioms implements_of_agreement

end AFScheduledNumericStep
