import AFNumericTransport
import DenseStageCode

/-! Exact source of the numerical copy plan for the matrix coordinates in
the real executable one-step Bratteli stage transport. -/

namespace AFActualNumericTransport

open AFNumericTransport AFDenseStageCode Matrix Encodable

variable {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ} {m : Matrix (Fin s) (Fin r) ℕ}

/-- Packet entries are the existing Gaussian-rational canonical numerals. -/
def serialize (x : Dense a) : Packet :=
  List.ofFn fun j => List.ofFn fun u => List.ofFn fun v => encode (x j u v)

theorem indexed_serialize (x : Dense a) (i : Fin r) (u v : Fin (a i)) :
    indexed (serialize x) (i.val,u.val,v.val) = some (encode (x i u v)) := by
  simp [indexed, serialize, i.isLt, u.isLt, v.isLt]

def slot {j : Fin s} (u v : AFBratteli.CopyIndex a m j) : Option Coord :=
  if u.1 = v.1 then some (u.1.1.val,u.2.val,v.2.val) else none

/-- The actual chart uses the executable numbering, not an arbitrary
choice of a cardinality equivalence. -/
def actualPlan (h : AFBratteli.UnitalDims a b m) : Plan :=
  List.ofFn fun j => List.ofFn fun u => List.ofFn fun v =>
    slot ((numbering h j).symm u) ((numbering h j).symm v)

theorem pull_slot (x : Dense a) (j : Fin s) (u v : AFBratteli.CopyIndex a m j) :
    pull (encode (0 : QI)) (serialize x) (slot u v) =
      encode (Matrix.blockDiagonal' (fun k : AFBratteli.Copies m j => x k.1) u v) := by
  obtain ⟨i,u⟩ := u
  obtain ⟨k,v⟩ := v
  by_cases h : i = k
  · subst k
    simp [slot, pull, indexed_serialize, Matrix.blockDiagonal'_apply_eq]
  · simp only [slot, ite_eq_right h, pull, Option.bind_none, Option.getD_none,
      Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- The primitive-recursive numerical copy on the explicit layout is the
existing one-step AF transport, entry for entry, including off-copy zeros. -/
theorem copyPacket_transport (h : AFBratteli.UnitalDims a b m) (x : Dense a) :
    copyPacket (encode (0 : QI)) (serialize x) (actualPlan h) = serialize (transport h x) := by
  simp only [copyPacket, actualPlan, serialize, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, List.map_ofFn]
  apply congrArg List.ofFn
  funext u
  simp only [Function.comp_apply, List.map_ofFn]
  apply congrArg List.ofFn
  funext v
  simpa only [Function.comp_apply, serialize, transport, Matrix.reindex_apply, Matrix.submatrix_apply] using
    pull_slot x j ((numbering h j).symm u) ((numbering h j).symm v)

#print axioms indexed_serialize
#print axioms pull_slot
#print axioms copyPacket_transport

end AFActualNumericTransport
