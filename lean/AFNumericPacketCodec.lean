import AFNumericTransport
import Mathlib.Logic.Equiv.List

/-! Repack the numerical entry table into the existing dependent AF
code shape: lists of tuples consisting of a block index and a row code. -/

namespace AFNumericTransport

open Encodable Denumerable

def tagList (x : List ℕ) : List ℕ :=
  (List.range x.length).map fun i => Nat.pair i ((x[i]?).getD 0)

def packRow (r : List ℕ) : ℕ := encode (tagList r)

def unpackRow (n : ℕ) : List ℕ :=
  (ofNat (List ℕ) n).map (fun k => k.unpair.2)

def packBlock (b : Rows) : ℕ := packRow (b.map packRow)

def unpackBlock (n : ℕ) : Rows := (unpackRow n).map unpackRow

def pack (p : Packet) : ℕ := packRow (p.map packBlock)

def unpack (n : ℕ) : Packet := (unpackRow n).map unpackBlock

theorem tagList_ofFn {d : ℕ} (f : Fin d → ℕ) :
    tagList (List.ofFn f) = List.ofFn (fun i => Nat.pair i.val (f i)) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < d <;> simp [tagList, h, List.getElem_range]

@[simp] theorem unpackRow_packRow (r : List ℕ) : unpackRow (packRow r) = r := by
  unfold unpackRow packRow tagList
  rw [Denumerable.ofNat_encode, List.map_map]
  apply List.ext_getElem?
  intro i
  by_cases h : i < r.length <;> simp [h, Function.comp_def]

@[simp] theorem unpackBlock_packBlock (b : Rows) : unpackBlock (packBlock b) = b := by
  unfold unpackBlock packBlock
  rw [unpackRow_packRow, List.map_map]
  have he : unpackRow ∘ packRow = id := funext unpackRow_packRow
  rw [he, List.map_id]

theorem unpack_pack (p : Packet) : unpack (pack p) = p := by
  unfold unpack pack
  rw [unpackRow_packRow, List.map_map]
  have he : unpackBlock ∘ packBlock = id := funext unpackBlock_packBlock
  rw [he, List.map_id]

/-- The outer Sigma name consists of stage number and matrix payload.
The successor adds one to the stage and re-encodes the copied payload. -/
def oneStepCode (zeroCode : ℕ) (plan : Plan) (n : ℕ) : ℕ :=
  Nat.pair (n.unpair.1 + 1) (pack (copyPacket zeroCode (unpack n.unpair.2) plan))

end AFNumericTransport
