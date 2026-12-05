import AFKBQueryComputability

/-! A universal relative semidecision oracle supplies exactly the concrete
KB branch queries. Instantiating the universal premise by a canonical
oracle-program numbering is outside this module. -/
namespace AFKBUniversalDecision

open AFKleeneBrouwer AFKBBranchGraph AFKBQueryComputability

/-- Completeness for domains of partial functions recursive in D, with the
convention U(code) = 0 for a negative halting answer. For the standard
first jump the reduction is obtained by fixing an oracle-program index
and pairing it with the query. No such indexing is assumed in the type. -/
structure UniversalSigmaOne (D U : ℕ → ℕ) : Prop where
  reduce (f : ℕ →. ℕ) (hf : Nat.RecursiveIn {asOracle D} f) :
    ∃ encodeQuery : ℕ → ℕ, Computable encodeQuery ∧
      ∀ n, U (encodeQuery n) = 0 ↔ ¬ (f n).Dom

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

private theorem of_computable {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Computable f) :
    Nat.RecursiveIn O (asOracle f) :=
  RecursiveIn.iff_nat.mp (hf.computableIn.recursiveIn)

private def eqBit (n : ℕ) : ℕ :=
  if (Nat.unpair n).1 = (Nat.unpair n).2 then 0 else 1

private theorem eqBit_primrec : Primrec eqBit :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0) (Primrec.const 1)

private def graphBit (D : ℕ → ℕ) (n : ℕ) : ℕ :=
  eqBit (Nat.pair (D (Nat.unpair n).1) (Nat.unpair n).2)

private theorem graphBit_recursive (D : ℕ → ℕ) :
    Nat.RecursiveIn {asOracle D} (asOracle (graphBit D)) := by
  have hD : Nat.RecursiveIn {asOracle D} (asOracle D) := .oracle _ (by simp)
  unfold graphBit
  exact oracle_comp (of_primrec eqBit_primrec)
    (oracle_pair (oracle_comp hD (of_primrec (Primrec.fst.comp Primrec.unpair)))
      (of_primrec (Primrec.snd.comp Primrec.unpair)))

private def graphSearch (D : ℕ → ℕ) (n : ℕ) : Part ℕ :=
  Nat.rfind fun t => (fun (v : ℕ) => v = 0) <$>
    asOracle (fun p => graphBit D (Nat.unpair p).1) (Nat.pair n t)

private theorem graphSearch_recursive (D : ℕ → ℕ) :
    Nat.RecursiveIn {asOracle D} (graphSearch D) :=
  .rfind (oracle_comp (graphBit_recursive D) (of_primrec (Primrec.fst.comp Primrec.unpair)))

private theorem graphSearch_dom_iff (D : ℕ → ℕ) (n v : ℕ) :
    (graphSearch D (Nat.pair n v)).Dom ↔ D n = v := by
  let q : ℕ →. Bool := fun _ => Part.some (decide (graphBit D (Nat.pair n v) = 0))
  have he : graphSearch D (Nat.pair n v) = Nat.rfind q := by
    unfold graphSearch
    apply congrArg Nat.rfind
    funext t
    simp [q,Nat.unpair_pair]
  rw [he]
  refine (Nat.rfind_dom (p := q)).trans ?_
  simp [q,graphBit,eqBit,Nat.unpair_pair,ite_eq_left_iff]

private def negateZero (n : ℕ) : ℕ := if n = 0 then 1 else 0

private theorem negateZero_primrec : Primrec negateZero :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)

/-- Recover a total function from a zero-test for its exact graph. -/
private theorem rec_of_graph {O : Set (ℕ →. ℕ)} {f G : ℕ → ℕ}
    (hG : Nat.RecursiveIn O (asOracle G))
    (h : ∀ n v, G (Nat.pair n v) = 0 ↔ f n = v) :
    Nat.RecursiveIn O (asOracle f) := by
  apply (Nat.RecursiveIn.rfind hG).of_eq_tot
  intro n
  refine Nat.mem_rfind.mpr ⟨?_,?_⟩
  · change true ∈ (Part.some (decide (G (Nat.pair n (f n)) = 0)) : Part Bool)
    have hz := (h n (f n)).mpr rfl
    exact Part.mem_some_iff.mpr (by simp [hz])
  · intro m hm
    change false ∈ (Part.some (decide (G (Nat.pair n m) = 0)) : Part Bool)
    have hn : G (Nat.pair n m) ≠ 0 :=
      fun hz => (Nat.ne_of_lt hm) ((h n m).mp hz).symm
    exact Part.mem_some_iff.mpr (by simp [hn])

/-- In this completeness convention the jump already computes its tape.
The proof searches for the unique value with a positive graph answer. -/
theorem tape_computable_from_universal (D U : ℕ → ℕ) (hU : UniversalSigmaOne D U) :
    ComputableIn {asOracle U} D := by
  change RecursiveIn {asOracle U} (asOracle D)
  apply RecursiveIn.iff_nat.mpr
  obtain ⟨q,hq,hanswer⟩ := hU.reduce (graphSearch D) (graphSearch_recursive D)
  have hu : Nat.RecursiveIn {asOracle U} (asOracle U) := .oracle _ (by simp)
  let G (a : ℕ) := negateZero (U (q a))
  have hG : Nat.RecursiveIn {asOracle U} (asOracle G) :=
    oracle_comp (of_primrec negateZero_primrec) (oracle_comp hu (of_computable hq))
  apply rec_of_graph hG
  intro n v
  change negateZero (U (q (Nat.pair n v))) = 0 ↔ D n = v
  simp [negateZero,hanswer,graphSearch_dom_iff]

/-- The exact branch is computable from any complete oracle for relative
semidecision in its coded tape, with no separate access to that tape. -/
theorem branch_computable_from_universal (d : Descending) (U : ℕ → ℕ)
    (hU : UniversalSigmaOne (wordName d) U) :
    ComputableIn {asOracle U} (branch d) := by
  obtain ⟨q,hq,hanswer⟩ := hU.reduce _ (counterexample_recursive (wordName d))
  let J := fun n => U (q n)
  have hbranch := branch_computable_from_query d J (fun k N => hanswer (Nat.pair k N))
  have hd : RecursiveIn {asOracle U} (asOracle (wordName d)) :=
    (tape_computable_from_universal _ _ hU).recursiveIn
  have hu : Nat.RecursiveIn {asOracle U} (asOracle U) := .oracle _ (by simp)
  have hj : RecursiveIn {asOracle U} (asOracle J) :=
    RecursiveIn.iff_nat.mpr (oracle_comp hu (of_computable hq))
  change RecursiveIn {asOracle U} (asOracle (branch d))
  exact hbranch.recursiveIn.subst (by
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hd
    · exact hj)

/-- An abstract class with exactly the two closure facts needed later.
This does not assert that a particular definition of hyperarithmeticity
has either field. -/
structure ClosedClass (H : (ℕ → ℕ) → Prop) : Prop where
  complete (D : ℕ → ℕ) : H D → ∃ U, H U ∧ UniversalSigmaOne D U
  down (U f : ℕ → ℕ) : H U → ComputableIn {asOracle U} f → H f

theorem branch_in_closed_class (H : (ℕ → ℕ) → Prop) (h : ClosedClass H) (d : Descending)
    (hd : H (wordName d)) : H (branch d) := by
  obtain ⟨U,hU,hc⟩ := h.complete _ hd
  exact h.down _ _ hU (branch_computable_from_universal d U hc)

end AFKBUniversalDecision

#print axioms AFKBUniversalDecision.tape_computable_from_universal
#print axioms AFKBUniversalDecision.branch_computable_from_universal
#print axioms AFKBUniversalDecision.branch_in_closed_class
