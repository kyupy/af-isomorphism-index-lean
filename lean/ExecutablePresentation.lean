import BasisAvailability

/-! Exact finite arithmetic packets for the computed Bratteli presentation.
All packet fields are executable; the proofs refer to the checked scheduler,
not to an externally supplied or existential stage enumeration. -/
namespace AFExecutablePresentation

open AFStageExtension AFEffectiveScaled AFBasisAvailability
open Matrix

variable (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
variable (p : ℕ → ℕ)

/-- Number of simple summands at the indexed, actually computed stage. -/
abbrev blocks (n : ℕ) : ℕ := ((chain α p).stage n).length

def dimension (n : ℕ) (i : Fin (blocks α p n)) : ℕ :=
  dims (computedStage α p n) i

def className (n : ℕ) (i : Fin (blocks α p n)) : ℕ :=
  names (computedStage α p n) i

/-- Trace of a rank-one projection, rather than the trace of the block identity. -/
def weight (n : ℕ) (i : Fin (blocks α p n)) : ℚ :=
  traceCode α (className α p n i)

/-- Multiplicities have target row and source column. -/
def incidence (n : ℕ) : Matrix (Fin (blocks α p (n+1))) (Fin (blocks α p n)) ℕ :=
  computedMatrix α p n

structure BlockData where
  dim : ℕ
  rankName : ℕ
  weight : ℚ
  deriving Repr, DecidableEq

/-- Nondependent serialization; target rows are explicit lists of source-column entries. -/
structure Packet where
  source : List BlockData
  target : List BlockData
  rows : List (List ℕ)
  deriving Repr, DecidableEq

def blockData (n : ℕ) (i : Fin (blocks α p n)) : BlockData :=
  ⟨dimension α p n i, className α p n i, weight α p n i⟩

def packet (n : ℕ) : Packet :=
  ⟨List.ofFn (blockData α p n), List.ofFn (blockData α p (n+1)),
    List.ofFn fun j ↦ List.ofFn fun i ↦ incidence α p n j i⟩

theorem packet_dimensions (n : ℕ) :
    (packet α p n).source.length = blocks α p n ∧
    (packet α p n).target.length = blocks α p (n+1) ∧
    (packet α p n).rows.length = blocks α p (n+1) := by
  simp [packet]

theorem packet_overlap (n : ℕ) : (packet α p n).target = (packet α p (n+1)).source := rfl

theorem packet_coefficient (n : ℕ) (j : Fin (blocks α p (n+1)))
    (i : Fin (blocks α p n)) :
    ((packet α p n).rows[j.val]? >>= fun row ↦ row[i.val]?) =
      some (incidence α p n j i) := by
  simp [packet]

theorem packet_source_at (n : ℕ) (i : Fin (blocks α p n)) :
    (packet α p n).source[i.val]? = some (blockData α p n i) := by
  simp [packet]

theorem packet_target_at (n : ℕ) (j : Fin (blocks α p (n+1))) :
    (packet α p n).target[j.val]? = some (blockData α p (n+1) j) := by
  simp [packet]

theorem dimension_pos (n : ℕ) (i : Fin (blocks α p n)) :
    0 < dimension α p n i :=
  ((chain α p).stageOK n |>.1 i).1

theorem weight_pos (n : ℕ) (i : Fin (blocks α p n)) :
    0 < weight α p n i := by
  exact ((chain α p).stageOK n |>.1 i).2

theorem weight_exact (n : ℕ) (i : Fin (blocks α p n)) :
    weight α p n i = AFTraceKernel.traceQ (value α p (className α p n i)) :=
  trace_correct α p _

theorem unit_normalized (n : ℕ) :
    ∑ i, (dimension α p n i : ℚ) * weight α p n i = 1 := by
  have h := congrArg AFTraceKernel.traceQ ((chain α p).stageOK n).2
  simp only [map_sum, map_nsmul, nsmul_eq_mul, AFTraceKernel.traceQ_unit] at h
  exact h

theorem unit_dimensions (n : ℕ) :
    AFBratteli.UnitalDims (dimension α p n) (dimension α p (n+1)) (incidence α p n) :=
  (chain α p).linkOK n |>.1.1

theorem weight_pullback (n : ℕ) :
    AFBratteli.pullWeights (incidence α p n) (weight α p (n+1)) = weight α p n :=
  (chain α p).linkOK n |>.1.2.1

theorem column_covered (n : ℕ) (i : Fin (blocks α p n)) :
    ∃ j, 0 < incidence α p n j i :=
  (chain α p).linkOK n |>.1.2.2.2 i

theorem named_column (n : ℕ) (i : Fin (blocks α p n)) :
    (∑ j, incidence α p n j i • value α p (className α p (n+1) j)) =
      value α p (className α p n i) :=
  (chain α p).linkOK n |>.2 i

/-- Integer rank vectors also have an executable exact trace, including negative ranks. -/
def rankTrace (n : ℕ) (x : Fin (blocks α p n) → ℤ) : ℚ :=
  ∑ i, (x i : ℚ) * weight α p n i

theorem rankTrace_exact (n : ℕ) (x : Fin (blocks α p n) → ℤ) :
    rankTrace α p n x = AFTraceKernel.traceQ (AFSchedulerLimit.evaluate (chain α p) n x) := by
  rw [AFSchedulerLimit.evaluate_at (chain α p) n x]
  simp only [rankTrace, weight_exact, map_sum, map_zsmul, zsmul_eq_mul]
  rfl

theorem rankTrace_transition (i j : ℕ) (h : i ≤ j) (x : Fin (blocks α p i) → ℤ) :
    rankTrace α p j (AFSchedulerLimit.transition (chain α p) i j h x) = rankTrace α p i x := by
  rw [rankTrace_exact α p j, rankTrace_exact α p i, AFSchedulerLimit.evaluate_transition]

-- This runs the actual certified scheduler at index zero, not a mock stage.
#guard (List.ofFn (blockData ℕ AFEffectiveTree.primeLabels 0)).map (fun b ↦ (b.dim,b.weight)) ==
  [(1,1)]

#print axioms packet
#print axioms packet_dimensions
#print axioms packet_overlap
#print axioms packet_coefficient
#print axioms packet_source_at
#print axioms packet_target_at
#print axioms dimension_pos
#print axioms weight_pos
#print axioms weight_exact
#print axioms unit_normalized
#print axioms unit_dimensions
#print axioms weight_pullback
#print axioms column_covered
#print axioms named_column
#print axioms rankTrace_exact
#print axioms rankTrace_transition

end AFExecutablePresentation
