import AFHarrisonQuery
import AFReserveJumpHierarchy

/-! Actual numeric clauses for a candidate selected endpoint. The first
track records a chain, the second an index where the requested endpoint
occurs. Per-step auxiliary tracks witness middle isomorphisms, and on the
left either descent or a strict embedding below a specified target point. -/

namespace AFHarrisonPlateauWitness

open AFHarrisonQuery AFReserveJumpHierarchy

private def loc (tag i c j : ℕ) : ℕ :=
  Nat.pair tag (Nat.pair i (Nat.pair c j))

def chain (oracle : ℕ → ℕ) (i : ℕ) : ℕ := oracle (loc 0 i 0 0)
def chosenIndex (oracle : ℕ → ℕ) : ℕ := oracle (loc 1 0 0 0)
def forward (oracle : ℕ → ℕ) (i c u : ℕ) : ℕ := oracle (loc 2 i c u)
def backward (oracle : ℕ → ℕ) (i c u : ℕ) : ℕ := oracle (loc 3 i c u)
def choice (oracle : ℕ → ℕ) (i c : ℕ) : ℕ := oracle (loc 4 i c 0)
def descending (oracle : ℕ → ℕ) (i c u : ℕ) : ℕ := oracle (loc 5 i c u)
def target (oracle : ℕ → ℕ) (i c : ℕ) : ℕ := oracle (loc 6 i c 0)
def strictForward (oracle : ℕ → ℕ) (i c u : ℕ) : ℕ := oracle (loc 7 i c u)

def inClip (P : OrderCode) (b x u : ℕ) : Bool :=
  P.accepts u && !P.before u x && !P.before b u

/-- An exhaustive tuple-indexed Boolean check. In the consequent of each
guard, all order comparisons involve points already certified to lie in
the relevant clips. -/
def totalCheck (P : OrderCode) (b e : ℕ) (oracle : ℕ → ℕ) (i c u v : ℕ) : Bool :=
  let x := chain oracle i
  let a := if i = 0 then b else chain oracle (i - 1)
  let A := inClip P b x
  let B := inClip P b c
  let f := forward oracle i c
  let g := backward oracle i c
  let j := chosenIndex oracle
  let k := strictForward oracle i c
  let z := target oracle i c
  let d := descending oracle i c
  P.accepts b && P.accepts x && P.before x a && (chain oracle j == e) &&
  (if P.accepts c && !P.before c x && P.before c a then
    (!A u || (B (f u) && (g (f u) == u))) &&
    (!B u || (A (g u) && (f (g u) == u))) &&
    (!(A u && A v) || (P.before (f u) (f v) == P.before u v))
  else if P.accepts c && P.before c x then
    if choice oracle i c == 0 then B (d u) && B (d (u + 1)) && P.before (d (u + 1)) (d u)
    else
      B z &&
      (!A u || (B (k u) && P.before (k u) z)) &&
      (!(A u && A v) ||
        ((P.before (k u) (k v) == P.before u v) && (!(k u == k v) || (u == v))))
  else true)

/-- All reads, including inverse lookups at previously obtained values,
are executed against the same finite prefix. Irrelevant reads do no harm:
for every fixed total run there are only finitely many of them. -/
def scriptTuple (P : OrderCode) (b e i c u v : ℕ) : Query :=
  .read (loc 0 i 0 0) fun x =>
  .read (loc 0 (i - 1) 0 0) fun previous =>
  .read (loc 1 0 0 0) fun j =>
  .read (loc 0 j 0 0) fun chosen =>
  .read (loc 2 i c u) fun fu =>
  .read (loc 2 i c v) fun fv =>
  .read (loc 3 i c u) fun gu =>
  .read (loc 3 i c fu) fun gfu =>
  .read (loc 2 i c gu) fun fgu =>
  .read (loc 4 i c 0) fun side =>
  .read (loc 5 i c u) fun du =>
  .read (loc 5 i c (u + 1)) fun ds =>
  .read (loc 6 i c 0) fun z =>
  .read (loc 7 i c u) fun ku =>
  .read (loc 7 i c v) fun kv =>
  let a := if i = 0 then b else previous
  let A := inClip P b x
  let B := inClip P b c
  .stop <| P.accepts b && P.accepts x && P.before x a && (chosen == e) &&
    (if P.accepts c && !P.before c x && P.before c a then
      (!A u || (B fu && (gfu == u))) &&
      (!B u || (A gu && (fgu == u))) &&
      (!(A u && A v) || (P.before fu fv == P.before u v))
    else if P.accepts c && P.before c x then
      if side == 0 then B du && B ds && P.before ds du
      else B z && (!A u || (B ku && P.before ku z)) &&
        (!(A u && A v) || ((P.before ku kv == P.before u v) && (!(ku == kv) || (u == v))))
    else true)

theorem run_scriptTuple (P : OrderCode) (b e i c u v : ℕ) (oracle : ℕ → ℕ) :
    (scriptTuple P b e i c u v).run oracle = totalCheck P b e oracle i c u v := rfl

def script (P : OrderCode) (b e q : ℕ) : Query :=
  let (i, rem) := Nat.unpair q
  let (c, rem) := Nat.unpair rem
  let (u, v) := Nat.unpair rem
  scriptTuple P b e i c u v

def verify (P : OrderCode) (b e : ℕ) (s : List ℕ) : Bool :=
  verifier (script P b e) s

theorem verify_prefixClosed (P : OrderCode) (b e : ℕ) (s t : List ℕ) :
    verify P b e (s ++ t) = true → verify P b e s = true :=
  verifier_prefixClosed _ _ _

theorem branch_iff_all_checks (P : OrderCode) (b e : ℕ) (oracle : ℕ → ℕ) :
    (∀ n, verify P b e (AFAnalyticPrefix.initial oracle n) = true) ↔
      ∀ i c u v, totalCheck P b e oracle i c u v = true := by
  rw [show (∀ n, verify P b e (AFAnalyticPrefix.initial oracle n) = true) ↔
    ∀ q, (script P b e q).run oracle = true from branch_iff_total_script _ _]
  constructor
  · intro h i c u v
    simpa only [script, Nat.unpair_pair, run_scriptTuple] using
      h (Nat.pair i (Nat.pair c (Nat.pair u v)))
  · intro h q
    simpa only [script, run_scriptTuple] using h (Nat.unpair q).1 (Nat.unpair (Nat.unpair q).2).1
      (Nat.unpair (Nat.unpair (Nat.unpair q).2).2).1 (Nat.unpair (Nat.unpair (Nat.unpair q).2).2).2

#print axioms verify_prefixClosed
#print axioms branch_iff_all_checks

end AFHarrisonPlateauWitness
