import AFProgramProtocol
import Mathlib.Data.Part
import Mathlib.Logic.Encodable.Basic

/-! Exact numerical dense-equality control flow. -/

namespace AFDenseEqualityIndex

open AFProgramIndex Encodable

def stageOf (a : ℕ) : ℕ := a.unpair.1

def left (n : ℕ) : ℕ := argA (queryOf n)
def right (n : ℕ) : ℕ := argB (queryOf n)

def target (n : ℕ) : ℕ := max (stageOf (left n)) (stageOf (right n))

def compareToken (a b : ℕ) : ℕ := replyCode (some (encode (decide (a = b))))

/-- Execute exactly k successor transports, forwarding divergence. In
particular a same-stage equality query does not evaluate the transport. -/
def advance (step : ℕ → ℕ → Part ℕ) (e c : ℕ) : ℕ → Part ℕ
  | 0 => Part.some c
  | k + 1 => (advance step e c k).bind (step e)

def comparePacked (step : ℕ → ℕ → Part ℕ) (n : ℕ) : Part ℕ :=
  let j := target n
  (advance step (sourceOf n) (left n) (j - stageOf (left n))).bind fun a =>
    (advance step (sourceOf n) (right n) (j - stageOf (right n))).map (compareToken a)

/-- Actual executable same-stage fast path; never consults source programs. -/
def fastEqPacked (n : ℕ) : ℕ := compareToken (left n) (right n)

theorem comparePacked_of_equal_stage (step : ℕ → ℕ → Part ℕ) (e a b : ℕ)
    (h : stageOf a = stageOf b) :
    comparePacked step (input e (mkQuery 4 a b)) = Part.some (compareToken a b) := by
  unfold comparePacked target left right
  simp only [query_input, argA_mkQuery, argB_mkQuery, h, max_self, Nat.sub_self,
    advance, Part.bind_some, Part.map_some]

end AFDenseEqualityIndex
