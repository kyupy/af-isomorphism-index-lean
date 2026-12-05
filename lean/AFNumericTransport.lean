import Mathlib.Logic.Encodable.Basic

/-! Numeric dense AF transport is a copy operation. A target slot either
names an exact source block, row and column, or is an off-copy zero. -/

namespace AFNumericTransport

abbrev Coord := ℕ × ℕ × ℕ
abbrev Rows := List (List ℕ)
abbrev Packet := List Rows
abbrev Plan := List (List (List (Option Coord)))

def indexed (x : Packet) (c : Coord) : Option ℕ :=
  (x[c.1]?).bind fun b => (b[c.2.1]?).bind fun r => r[c.2.2]?

def pull (zeroCode : ℕ) (x : Packet) (c : Option Coord) : ℕ :=
  (c.bind (indexed x)).getD zeroCode

def copyPacket (zeroCode : ℕ) (x : Packet) (p : Plan) : Packet :=
  p.map fun b => b.map fun r => r.map (pull zeroCode x)

end AFNumericTransport
