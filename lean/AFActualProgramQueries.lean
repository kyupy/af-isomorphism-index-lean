import AFProgramProtocol
import DenseSymbolArithmetic
import DenseSymbolTrace
import RecoveredAmbientNorm
import RecoveredUniformFamily

/-! The numeric protocol uses the exact existing AF operations: no
alternative norm or invented numbering is used. -/

namespace AFActualProgramQueries

open AFProgramIndex AFRecoveredUniformFamily
open AFDenseStageCode AFDenseSymbolArithmetic AFDenseSymbolTrace AFEffectiveStageNorm
open scoped Matrix.Norms.L2Operator

variable (F : Family)

/-- Supply the concrete supported-tag values from the canonical
completion's executable presentation. The second field of a norm query
is precision; the first field of a scale query is a coded Gaussian rational. -/
def operations (e : ℕ) : Operations where
  add := rawAdd (Pad F e) labels
  mul := rawMul (Pad F e) labels
  adjoint := rawStar (Pad F e) labels
  scale a b := (Encodable.decode (α := QI) a).bind fun q => rawScale (Pad F e) labels q b
  equal a b := (compare F e a b).map Encodable.encode
  norm a b := (symbolBracket (Pad F e) labels a b).map Encodable.encode
  trace a := (rawTrace (Pad F e) labels a).map Encodable.encode
  zero := rawZero (Pad F e) labels
  one := rawOne (Pad F e) labels

theorem response_add (e a b : ℕ) :
    (operations F e).response (mkQuery 0 a b) = rawAdd (Pad F e) labels a b := by
  simp [Operations.response, operations]

theorem response_compare (e a b : ℕ) :
    (operations F e).response (mkQuery 4 a b) = (compare F e a b).map Encodable.encode := by
  simp [Operations.response, operations]

theorem response_norm (e a k : ℕ) :
    (operations F e).response (mkQuery 5 a k) =
      (symbolBracket (Pad F e) labels a k).map Encodable.encode := by
  simp [Operations.response, operations]

theorem response_trace (e a : ℕ) :
    (operations F e).response (mkQuery 6 a 0) =
      (rawTrace (Pad F e) labels a).map Encodable.encode := by
  simp [Operations.response, operations]

/-- A valid tagged norm reply brackets the actual operator norm in the
named AF completion at the requested precision. -/
theorem norm_reply_correct (e a k : ℕ) (z : Algebra F e)
    (h : decodeValue F e a = some z) :
    ∃ b : ℚ × ℚ,
      replyDecode (semanticEval (operations F) (input e (mkQuery 5 a k))) =
        some (Encodable.encode b) ∧
      (b.1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ 1/(2^k : ℚ) := by
  obtain ⟨b,hb,hlo,hhi,hw⟩ :=
    AFRecoveredAmbientNorm.decoded_bracket (Pad F e) labels a k z h
  refine ⟨b, ?_, hlo, hhi, hw⟩
  rw [semanticEval_input, replyDecode_code, response_norm, hb, Option.map_some]

/-- Malformed scalar codes have an ordinary invalid response, unlike
divergence of a program whose supported implementation was not provided. -/
theorem scale_bad_encoding (e a b : ℕ) (h : Encodable.decode (α := QI) a = none) :
    semanticEval (operations F) (input e (mkQuery 3 a b)) = 0 := by
  have he : (operations F e).response (mkQuery 3 a b) =
      (Encodable.decode (α := QI) a).bind (fun q => rawScale (Pad F e) labels q b) := by
    simp only [Operations.response, tag_mkQuery, argA_mkQuery, argB_mkQuery, operations]
  rw [semanticEval_input, he, h]
  rfl

#print axioms response_compare
#print axioms norm_reply_correct
#print axioms scale_bad_encoding

end AFActualProgramQueries
