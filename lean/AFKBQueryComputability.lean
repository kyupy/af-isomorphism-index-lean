import AFKBBranchGraph
import Mathlib.Computability.RecursiveIn

/-! A relative first-jump seam with exactly the halting bits queried by
the branch algorithm. It does not identify an oracle numbering or prove
hyperarithmetic closure. -/
namespace AFKBQueryComputability

open AFKleeneBrouwer AFKBBranchGraph

abbrev asOracle (f : ℕ → ℕ) : ℕ →. ℕ := fun n => Part.some (f n)

private theorem oracle_comp {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (asOracle f)) (hg : Nat.RecursiveIn O (asOracle g)) :
    Nat.RecursiveIn O (asOracle (fun n => f (g n))) := by
  apply (hf.comp hg).of_eq
  intro n
  change (Part.some (g n)).bind (asOracle f) = Part.some (f (g n))
  exact Part.bind_some _ _

private theorem pair_some (a b : ℕ) :
    (Part.some (Nat.pair a) <*> Part.some b : Part ℕ) = Part.some (Nat.pair a b) := by
  change (pure (Nat.pair a) <*> pure b : Part ℕ) = Part.some (Nat.pair a b)
  rw [pure_seq]
  rfl

private theorem oracle_pair {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (asOracle f)) (hg : Nat.RecursiveIn O (asOracle g)) :
    Nat.RecursiveIn O (asOracle (fun n => Nat.pair (f n) (g n))) := by
  apply (hf.pair hg).of_eq
  intro n
  change (Part.some (Nat.pair (f n)) <*> Part.some (g n) : Part ℕ) = _
  exact pair_some _ _

private theorem of_primrec {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (h : Primrec f) :
    Nat.RecursiveIn O (asOracle f) :=
  (Primrec.nat_iff.mp h).recursiveIn

private def kOf (a : ℕ) : ℕ := (Nat.unpair (Nat.unpair a).1).1
private def nOf (a : ℕ) : ℕ := (Nat.unpair (Nat.unpair a).1).2
private def tOf (a : ℕ) : ℕ := (Nat.unpair a).2

private theorem kOf_primrec : Primrec kOf :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
private theorem nOf_primrec : Primrec nOf :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
private theorem tOf_primrec : Primrec tOf :=
  Primrec.snd.comp Primrec.unpair

private def compareCode (a : ℕ) : ℕ :=
  let new := (Nat.unpair a).1
  let old := (Nat.unpair (Nat.unpair a).2).1
  let k := (Nat.unpair (Nat.unpair a).2).2
  if lookup new k = lookup old k then 1 else 0

private theorem compareCode_primrec : Primrec compareCode := by
  unfold compareCode
  let kn := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact Primrec.ite (Primrec.eq.comp
    (lookup_primrec.comp (Primrec.fst.comp Primrec.unpair) kn)
    (lookup_primrec.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))) kn))
      (Primrec.const 1) (Primrec.const 0)

private def changeBit (D : ℕ → ℕ) (a : ℕ) : ℕ :=
  compareCode (Nat.pair (D (nOf a + tOf a)) (Nat.pair (D (nOf a)) (kOf a)))

private theorem changeBit_recursive (D : ℕ → ℕ) :
    Nat.RecursiveIn {asOracle D} (asOracle (changeBit D)) := by
  have hD : Nat.RecursiveIn {asOracle D} (asOracle D) := .oracle _ (by simp)
  unfold changeBit
  exact oracle_comp (of_primrec compareCode_primrec)
    (oracle_pair
      (oracle_comp hD (of_primrec (Primrec.nat_add.comp nOf_primrec tOf_primrec)))
      (oracle_pair (oracle_comp hD (of_primrec nOf_primrec)) (of_primrec kOf_primrec)))

/-- On input ⟨k,N⟩, wait for a later word whose kth wrapped coordinate
differs from the kth wrapped coordinate at stage N. -/
def counterexampleSearch (D : ℕ → ℕ) (q : ℕ) : Part ℕ :=
  Nat.rfind fun t => (fun (v : ℕ) => v = 0) <$> asOracle (changeBit D) (Nat.pair q t)

theorem counterexample_recursive (D : ℕ → ℕ) :
    Nat.RecursiveIn {asOracle D} (counterexampleSearch D) :=
  .rfind (changeBit_recursive D)

theorem counterexample_dom_iff (D : ℕ → ℕ) (k N : ℕ) :
    (counterexampleSearch D (Nat.pair k N)).Dom ↔ ¬ StableAt D k N := by
  rw [stableAt_iff_no_change,not_not]
  let q : ℕ →. Bool := fun t => Part.some (decide
    (changeBit D (Nat.pair (Nat.pair k N) t) = 0))
  change (Nat.rfind q).Dom ↔ _
  refine (Nat.rfind_dom (p := q)).trans ?_
  simp [q,changeBit,compareCode,kOf,nOf,tOf,Nat.unpair_pair,ite_eq_right_iff]

private def firstStable (J : ℕ → ℕ) (k : ℕ) : Part ℕ :=
  Nat.rfind fun N => (fun (v : ℕ) => v = 0) <$> asOracle J (Nat.pair k N)

private def readPair (a : ℕ) : ℕ :=
  (lookup (Nat.unpair a).1 (Nat.unpair a).2).getD 0

private theorem readPair_primrec : Primrec readPair :=
  Primrec.option_getD.comp ((Primrec₂.unpaired).mpr lookup_primrec) (Primrec.const 0)

/-- Given the coded tape as an oracle, and the halting answer for the
specific tape-relative counterexample search, extract the branch by a
search for the first negative answer and one final coded tape read.

J returns 0 for a negative answer. This explicitly assumes the required
halting answer; it does not use a general universal oracle jump code. -/
theorem branch_computable_from_query (d : Descending) (J : ℕ → ℕ)
    (hJ : ∀ k N, J (Nat.pair k N) = 0 ↔
      ¬ (counterexampleSearch (wordName d) (Nat.pair k N)).Dom) :
    ComputableIn {asOracle (wordName d), asOracle J} (branch d) := by
  change RecursiveIn {asOracle (wordName d), asOracle J} (asOracle (branch d))
  apply RecursiveIn.iff_nat.mpr
  let O : Set (ℕ →. ℕ) := {asOracle (wordName d), asOracle J}
  have hd : Nat.RecursiveIn O (asOracle (wordName d)) := .oracle _ (by simp [O])
  have hj : Nat.RecursiveIn O (asOracle J) := .oracle _ (by simp [O])
  have hfind : Nat.RecursiveIn O (firstStable J) := .rfind hj
  have hid : Nat.RecursiveIn O (asOracle (fun n => n)) := of_primrec Primrec.id
  have hread : Nat.RecursiveIn O (asOracle readPair) := of_primrec readPair_primrec
  apply (hread.comp ((hd.comp hfind).pair hid)).of_eq_tot
  intro k
  have stable (N : ℕ) : J (Nat.pair k N) = 0 ↔ StableAt (wordName d) k N := by
    rw [hJ,counterexample_dom_iff,not_not]
  have hdom : (firstStable J k).Dom := by
    obtain ⟨N,hN⟩ := stableAt_exists d k
    have hzero := (stable N).mpr hN
    refine Nat.rfind_dom.mpr ⟨N,?_,fun {_} _ => trivial⟩
    change true ∈ (Part.some (decide (J (Nat.pair k N) = 0)) : Part Bool)
    exact Part.mem_some_iff.mpr (by simp [hzero])
  obtain ⟨N,hN⟩ := Part.dom_iff_mem.mp hdom
  have hzero : J (Nat.pair k N) = 0 := by
    have ht := Nat.rfind_spec hN
    change true ∈ (Part.some (decide (J (Nat.pair k N) = 0)) : Part Bool) at ht
    exact of_decide_eq_true (Part.mem_some_iff.mp ht).symm
  have hcoordinate := coordinate_at_stable d k N ((stable N).mp hzero)
  change branch d k ∈
    ((Nat.pair <$> (firstStable J k >>= asOracle (wordName d)) <*> asOracle id k)
      >>= asOracle readPair)
  rw [Part.eq_some_iff.mpr hN]
  change branch d k ∈
    (Part.map Nat.pair ((Part.some N).bind (fun n => Part.some (wordName d n)))
      <*> Part.some k).bind (fun n => Part.some (readPair n))
  rw [Part.bind_some,Part.map_some,pair_some,Part.bind_some]
  exact Part.mem_some_iff.mpr (by simp [readPair,Nat.unpair_pair,hcoordinate])

end AFKBQueryComputability

#print axioms AFKBQueryComputability.counterexample_recursive
#print axioms AFKBQueryComputability.counterexample_dom_iff
#print axioms AFKBQueryComputability.branch_computable_from_query
