import RecoveredAmbientNames
import EffectiveStageNorm

/-! Exact numerical enclosures for the denotations of the executable
natural-index names in the actual canonical C*-completion. -/
namespace AFRecoveredAmbientNorm

open AFDenseStageCode AFRecoveredAmbientNames AFEffectiveStageNorm
open scoped Matrix.Norms.L2Operator

variable (α : Type) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
variable (p : ℕ → ℕ)

theorem denote_bracket (x : Symbol α p) (k : ℕ) :
    let b := stageBracket x.2 k
    (b.1 : ℝ) ≤ ‖denote α p x‖ ∧ ‖denote α p x‖ ≤ (b.2 : ℝ) ∧
      b.2 - b.1 ≤ 1/(2^k : ℚ) := by
  simpa only [denote_norm] using stageBracket_correct x.2 k

theorem decoded_bracket (n k : ℕ) (z : AFScheduledMatrix.ComputedAF α p)
    (h : decode α p n = some z) :
    ∃ b : ℚ × ℚ, symbolBracket α p n k = some b ∧
      (b.1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ 1/(2^k : ℚ) := by
  cases hx : parseSymbol α p n with
  | none => simp [decode, hx] at h
  | some x =>
    have he : denote α p x = z := by simpa [decode, hx] using h
    exact ⟨stageBracket x.2 k, by simp only [symbolBracket, hx, Option.map_some],
      he ▸ denote_bracket α p x k⟩

theorem invalid_bracket_iff (n k : ℕ) :
    symbolBracket α p n k = none ↔ decode α p n = none := by
  cases hx : parseSymbol α p n <;> simp [symbolBracket, decode, hx]

end AFRecoveredAmbientNorm

#print axioms AFRecoveredAmbientNorm.decoded_bracket
#print axioms AFRecoveredAmbientNorm.invalid_bracket_iff
