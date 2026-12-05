import AFTermPostfixLower
import DenseSymbolArithmetic
import RecoveredUniformFamily

/-! Instantiate postfix lowering by the real Gaussian-rational dense symbols.
The machine obligation only concerns canonical inputs; malformed symbol numbers
are deliberately excluded. -/
namespace AFActualTermArithmetic

open AFProgramIndex AFRecoveredUniformFamily AFDenseStageCode AFDenseSymbolArithmetic
open AFRecoveredAmbientNames
open scoped Matrix.Norms.L2Operator

abbrev Mach := AFTermPostfixLower.Dispatch

variable (F : Family) (e : ℕ)

noncomputable def canonicalValue (n : ℕ) : Option (Algebra F e) :=
  (parse F e n).bind fun x =>
    if encode F e x = n then some (denote (Pad F e) labels x) else none

theorem canonicalValue_encode (x : Name F e) :
    canonicalValue F e (encode F e x) = some (denote (Pad F e) labels x) := by
  have hp : parse F e (encode F e x) = some x := parse_symbol (Pad F e) labels x
  simp [canonicalValue, hp]

theorem canonicalValue_witness {n : ℕ} {z : Algebra F e}
    (h : canonicalValue F e n = some z) :
    ∃ x : Name F e, encode F e x = n ∧ denote (Pad F e) labels x = z := by
  unfold canonicalValue at h
  cases hp : parse F e n with
  | none => simp [hp] at h
  | some x =>
    by_cases hx : encode F e x = n
    · exact ⟨x, hx, by simpa [hp, hx] using h⟩
    · simp [hp, hx] at h

theorem canonicalValue_decode {n : ℕ} {z : Algebra F e}
    (h : canonicalValue F e n = some z) :
    decodeValue F e n = some z := by
  obtain ⟨x, hx, hr⟩ := canonicalValue_witness F e h
  rw [← hx, AFRecoveredUniformFamily.decode_roundtrip, hr]

/-- Dispatcher equations on the genuine tag layouts and canonical names.
The returned code is still wrapped in the protocol successor here. -/
structure CanonicalReplies (d : Mach) : Prop where
  zero : d (input e (mkQuery 7 0 0)) = Part.some (rawZero (Pad F e) labels + 1)
  one : d (input e (mkQuery 8 0 0)) = Part.some (rawOne (Pad F e) labels + 1)
  add : ∀ x y : Name F e,
    d (input e (mkQuery 0 (encode F e x) (encode F e y))) =
      Part.some (encode F e (addSymbol (Pad F e) labels x y) + 1)
  mul : ∀ x y : Name F e,
    d (input e (mkQuery 1 (encode F e x) (encode F e y))) =
      Part.some (encode F e (mulSymbol (Pad F e) labels x y) + 1)
  adjoint : ∀ x : Name F e,
    d (input e (mkQuery 2 (encode F e x) 0)) =
      Part.some (encode F e (starSymbol (Pad F e) labels x) + 1)
  scale : ∀ (q : QI) (x : Name F e),
    d (input e (mkQuery 3 (Encodable.encode q) (encode F e x))) =
      Part.some (encode F e (scaleSymbol (Pad F e) labels q x) + 1)

theorem canonicalHandlers {d : Mach} (h : CanonicalReplies F e d) :
    AFTermPostfixLower.ValidHandlers d e (canonicalValue F e) := by
  constructor
  · refine ⟨rawZero (Pad F e) labels, h.zero, ?_⟩
    exact (canonicalValue_encode F e (zeroSymbol (Pad F e) labels)).trans
      (congrArg some (denote_zero (Pad F e) labels))
  · refine ⟨rawOne (Pad F e) labels, h.one, ?_⟩
    exact (canonicalValue_encode F e (oneSymbol (Pad F e) labels)).trans
      (congrArg some (denote_one (Pad F e) labels))
  · intro a b z w ha hb
    obtain ⟨x, rfl, rfl⟩ := canonicalValue_witness F e ha
    obtain ⟨y, rfl, rfl⟩ := canonicalValue_witness F e hb
    exact ⟨_, h.add x y, (canonicalValue_encode F e _).trans
      (congrArg some (denote_add (Pad F e) labels x y))⟩
  · intro a b z w ha hb
    obtain ⟨x, rfl, rfl⟩ := canonicalValue_witness F e ha
    obtain ⟨y, rfl, rfl⟩ := canonicalValue_witness F e hb
    exact ⟨_, h.mul x y, (canonicalValue_encode F e _).trans
      (congrArg some (denote_mul (Pad F e) labels x y))⟩
  · intro a z ha
    obtain ⟨x, rfl, rfl⟩ := canonicalValue_witness F e ha
    exact ⟨_, h.adjoint x, (canonicalValue_encode F e _).trans
      (congrArg some (denote_star (Pad F e) labels x))⟩
  · intro q a z ha
    obtain ⟨x, rfl, rfl⟩ := canonicalValue_witness F e ha
    exact ⟨_, h.scale q x, (canonicalValue_encode F e _).trans
      (congrArg some (denote_scale (Pad F e) labels q x))⟩

theorem lower_actual {d : Mach} (h : CanonicalReplies F e d)
    {t : AFTermPostfixLower.Term} {v : Algebra F e}
    (ht : AFTermPostfixLower.HasValue (canonicalValue F e) t v) :
    ∃ k, AFTermPostfixLower.lower d (input e t.numeral) = Part.some k ∧
      canonicalValue F e k = some v ∧ decodeValue F e k = some v := by
  obtain ⟨k, hk, hv⟩ := AFTermPostfixLower.lower_sound (canonicalHandlers F e h) ht
  exact ⟨k, hk, hv, canonicalValue_decode F e hv⟩

#print axioms canonicalHandlers
#print axioms lower_actual

end AFActualTermArithmetic
