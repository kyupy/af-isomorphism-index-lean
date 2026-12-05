import AFNumericTransport

/-! Exact finite layout from source dimensions, target dimensions, and
multiplicity rows. No order comparisons, rank conditions, or unbounded
search occur in this transformation. -/

namespace AFSchedulerLayout

open AFNumericTransport

abbrev Counts := List ℕ × List ℕ
abbrev Origin := ℕ × ℕ × ℕ

def atNat (xs : List ℕ) (i : ℕ) : ℕ := (xs[i]?).getD 0

def blockWidth (d : Counts) (i : ℕ) : ℕ := atNat d.2 i * atNat d.1 i

def prefixWidth (d : Counts) (i : ℕ) : ℕ :=
  ((List.range i).map (blockWidth d)).sum

def position (d : Counts) (x : Origin) : ℕ :=
  prefixWidth d x.1 + (x.2.2 + atNat d.1 x.1 * x.2.1)

def fromCopy (i c width : ℕ) : List Origin :=
  (List.range width).map fun u => (i,c,u)

def fromBlock (d : Counts) (i : ℕ) : List Origin :=
  (List.range (atNat d.2 i)).flatMap fun c => fromCopy i c (atNat d.1 i)

def candidates (d : Counts) : List Origin :=
  (List.range d.1.length).flatMap (fromBlock d)

theorem mem_candidates (d : Counts) (i c u : ℕ) :
    (i,c,u) ∈ candidates d ↔ i < d.1.length ∧ c < atNat d.2 i ∧ u < atNat d.1 i := by
  simp [candidates, fromBlock, fromCopy, List.mem_flatMap, List.mem_map,
    Prod.mk.injEq, eq_comm]

/-- Unique origin of an output index for an actual consistent packet.
On arbitrary malformed packets the first matching origin is used. -/
def originAt (d : Counts) (u : ℕ) : Option Origin :=
  ((candidates d).filter fun x => position d x = u).head?

def slotOf (x y : Option Origin) : Option Coord := do
  let x ← x
  let y ← y
  if (x.1,x.2.1) = (y.1,y.2.1) then some (x.1,x.2.2,y.2.2) else none

def originList (d : Counts) (size : ℕ) : List (Option Origin) :=
  (List.range size).map (originAt d)

def rowLayout (d : Counts) (size : ℕ) : List (List (Option Coord)) :=
  let os := originList d size
  os.map fun x => os.map (slotOf x)

/-- Row j of the multiplicity array describes target block j. -/
def packetLayout (source target : List ℕ) (rows : List (List ℕ)) : Plan :=
  (List.range target.length).map fun j =>
    rowLayout (source,(rows[j]?).getD []) (atNat target j)

end AFSchedulerLayout
