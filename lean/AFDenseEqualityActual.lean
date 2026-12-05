import AFDenseEqualityAlgorithm
import RecoveredUniformFamily

/-! The bounded numerical equality algorithm agrees with the genuine
dense-name equality of the computed AF algebras. -/

namespace AFDenseEqualityActual

open AFProgramIndex AFDenseEqualityIndex AFDenseStageCode
open AFExecutablePresentation AFRecoveredAmbientNames AFRecoveredUniformFamily
open scoped Matrix.Norms.L2Operator

variable (α : Type) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
  (p : ℕ → ℕ)

theorem symbol_stage (x : Symbol α p) :
    stageOf (symbolCode α p x) = x.1 := by
  obtain ⟨i,x⟩ := x
  change (Nat.pair i (Encodable.encode x)).unpair.1 = i
  rw [Nat.unpair_pair]

theorem compareToken_same_chart (i : ℕ) (x y : Dense (dimension α p i)) :
    compareToken (symbolCode α p ⟨i,x⟩) (symbolCode α p ⟨i,y⟩) =
      replyCode (some (Encodable.encode (denseEq x y))) := by
  have he : symbolCode α p ⟨i,x⟩ = symbolCode α p ⟨i,y⟩ ↔ x = y := by
    constructor
    · intro h
      have hh : (⟨i,x⟩ : Symbol α p) = ⟨i,y⟩ := Encodable.encode_injective h
      simpa using hh
    · rintro rfl
      rfl
  simp [compareToken, denseEq, he]

/-- Exact successor behavior needed only on the valid source-stage names. -/
def ImplementsStep (step : ℕ → ℕ → Part ℕ) (e : ℕ) : Prop :=
  ∀ i (x : Dense (dimension α p i)),
    step e (symbolCode α p ⟨i,x⟩) =
      Part.some (symbolCode α p ⟨i+1, computedTransport α p i x⟩)

theorem advance_actual (step : ℕ → ℕ → Part ℕ) (e : ℕ)
    (hs : ImplementsStep α p step e) {i j : ℕ} (h : i ≤ j)
    (x : Dense (dimension α p i)) :
    advance step e (symbolCode α p ⟨i,x⟩) (j-i) =
      Part.some (symbolCode α p ⟨j, computedMove α p h x⟩) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, advance, computedMove_refl]
  | succ j hj ih =>
    rw [show j+1-i = (j-i)+1 by omega, advance, ih, Part.bind_some, hs,
      computedMove_succ]

/-- The computed bounded control flow uses the actual consecutive link
maps and gives the genuine equality answer on every pair of valid names. -/
theorem comparePacked_on_names (step : ℕ → ℕ → Part ℕ) (e : ℕ)
    (hs : ImplementsStep α p step e) (x y : Symbol α p) :
    comparePacked step (input e (mkQuery 4 (symbolCode α p x) (symbolCode α p y))) =
      Part.some (replyCode (some (Encodable.encode (symbolEq α p x y)))) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  unfold comparePacked target left right
  simp only [query_input, argA_mkQuery, argB_mkQuery, source_input, symbol_stage]
  rw [advance_actual α p step e hs (Nat.le_max_left i j) x,
    advance_actual α p step e hs (Nat.le_max_right i j) y, Part.bind_some, Part.map_some]
  rw [compareToken_same_chart]
  rfl

/-- When both valid operands are already in one stage, raw Gödel-number
equality is genuine equality in the completed AF algebra, without invoking
a source decision procedure or even a transport program. -/
theorem fastEq_same_chart (e i : ℕ) (x y : Dense (dimension α p i)) :
    fastEqPacked (input e (mkQuery 4 (symbolCode α p ⟨i,x⟩) (symbolCode α p ⟨i,y⟩))) =
      replyCode (some (Encodable.encode (denseEq x y))) := by
  simpa only [fastEqPacked, left, right, query_input, argA_mkQuery, argB_mkQuery] using
    compareToken_same_chart α p i x y

theorem sameChart_eq_iff_denote (i : ℕ) (x y : Dense (dimension α p i)) :
    symbolCode α p ⟨i,x⟩ = symbolCode α p ⟨i,y⟩ ↔
      denote α p ⟨i,x⟩ = denote α p ⟨i,y⟩ := by
  constructor
  · intro h
    exact congrArg (denote α p) (Encodable.encode_injective h)
  · intro h
    let L := (Seq α p).completedLeg i
    let E := permute (ordering α p i)
    change L (E (interpret x)) = L (E (interpret y)) at h
    have he := interpret_injective (E.injective (((Seq α p).completedLeg_isometry i).injective h))
    rw [he]

/-- The raw comparison routine supplied by the actual recovered family,
on the valid-name part of its domain. -/
theorem recovered_compare_on_valid (F : Family) (step : ℕ → ℕ → Part ℕ) (e : ℕ)
    (hs : ImplementsStep (Pad F e) labels step e) (x y : Name F e) :
    comparePacked step (input e (mkQuery 4 (encode F e x) (encode F e y))) =
      Part.some (replyCode ((compare F e (encode F e x) (encode F e y)).map Encodable.encode)) := by
  have hx : parse F e (encode F e x) = some x := parse_symbol _ _ _
  have hy : parse F e (encode F e y) = some y := parse_symbol _ _ _
  unfold AFRecoveredUniformFamily.compare
  rw [hx, hy, Option.bind_some, Option.map_some, Option.map_some]
  exact comparePacked_on_names (Pad F e) labels step e hs x y

/-- The exact primitive needed by the bounded alignment interpreter:
parse the actual name, compute one actual link, and re-encode. -/
def sourceSuccessor (F : Family) (e c : ℕ) : Option ℕ :=
  (parse F e c).map fun x =>
    encode F e ⟨x.1 + 1, computedTransport (Pad F e) labels x.1 x.2⟩

theorem sourceSuccessor_on_valid (F : Family) (e : ℕ) (x : Name F e) :
    sourceSuccessor F e (encode F e x) =
      some (encode F e ⟨x.1 + 1, computedTransport (Pad F e) labels x.1 x.2⟩) := by
  have hx : parse F e (encode F e x) = some x := parse_symbol _ _ _
  rw [sourceSuccessor, hx, Option.map_some]

theorem sourceSuccessor_implements (F : Family) (e : ℕ) :
    ImplementsStep (Pad F e) labels (fun e n => Part.ofOption (sourceSuccessor F e n)) e := by
  intro i x
  exact congrArg Part.ofOption (sourceSuccessor_on_valid F e ⟨i,x⟩)

#print axioms sourceSuccessor_implements
#print axioms symbol_stage
#print axioms comparePacked_on_names
#print axioms fastEq_same_chart
#print axioms sameChart_eq_iff_denote
#print axioms recovered_compare_on_valid

end AFDenseEqualityActual
