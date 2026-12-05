import AFReserveEffectivePrefix

/-! The actual fixed reserve countertree is the second component of the
existing synthetic KB construction. All class claims use exactly the
reserved hierarchy class, with no Harrison-type or full HYP assumption. -/
namespace AFReserveSyntheticKB

open AFKleeneBrouwer AFReserveEffectivePrefix
open AFReservedHierarchyClosure AFKBQueryComputability

/-- The checked effective countertree, with the KB prefix-closure convention. -/
noncomputable def fixedTree : Tree where
  accepts := fixedCountertree.accept
  prefix_closed s t h := by
    simpa only [List.take_left] using fixedCountertree.closed (s ++ t) h s.length

theorem fixedTree_primrec : Primrec fixedTree.accepts := fixedCountertree.primrec

theorem fixedTree_hasBranch : HasBranch fixedTree := fixed_nonempty

theorem fixedTree_excludes {z : ℕ → ℕ}
    (hz : ∀ n, fixedTree.accepts (wordPrefix z n) = true) : ¬ InClass z :=
  fixed_excludes z hz

/-- The coordinate projections are postcomposition on values, not reindexing
of oracle addresses. The existing class is closed under both operations. -/
theorem class_comp_value {z p : ℕ → ℕ} (hp : Primrec p) (hz : InClass z) :
    InClass (p ∘ z) := by
  obtain ⟨w⟩ := hz
  refine ⟨w.lower ?_⟩
  change RecursiveIn {asOracle z} (asOracle (p ∘ z))
  apply RecursiveIn.iff_nat.mpr
  have hZ : Nat.RecursiveIn {asOracle z} (asOracle z) := .oracle _ (by simp)
  exact ((Primrec.nat_iff.mp hp).recursiveIn.comp hZ).of_eq
    (fun n => by simp [asOracle])

def leftBranch (z : ℕ → ℕ) : ℕ → ℕ := fun n => (Nat.unpair (z n)).1

def rightBranch (z : ℕ → ℕ) : ℕ → ℕ := fun n => (Nat.unpair (z n)).2

theorem class_leftBranch {z : ℕ → ℕ} (hz : InClass z) : InClass (leftBranch z) :=
  class_comp_value (Primrec.fst.comp Primrec.unpair) hz

theorem class_rightBranch {z : ℕ → ℕ} (hz : InClass z) : InClass (rightBranch z) :=
  class_comp_value (Primrec.snd.comp Primrec.unpair) hz

theorem sync_project (T K : Tree) (z : ℕ → ℕ)
    (h : ∀ n, (AFSyntheticKBOrder.syntheticTree T K).accepts (wordPrefix z n) = true) :
    (∀ n, T.accepts (wordPrefix (leftBranch z) n) = true) ∧
    (∀ n, K.accepts (wordPrefix (rightBranch z) n) = true) := by
  have hk (n : ℕ) :
      T.accepts (wordPrefix (leftBranch z) n) = true ∧
      K.accepts (wordPrefix (rightBranch z) n) = true := by
    change T.accepts (wordPrefix (fun i => (Nat.unpair (z i)).1) n) = true ∧
      K.accepts (wordPrefix (fun i => (Nat.unpair (z i)).2) n) = true
    simpa [AFSyntheticKBOrder.syntheticTree, AFSynchronizedTrees.sync,
      AFSynchronizedTrees.leftCode, AFSynchronizedTrees.rightCode, wordPrefix,
      List.map_map, Function.comp_def] using h n
  exact ⟨fun n => (hk n).1, fun n => (hk n).2⟩

noncomputable def actualProgram (T : Tree) : AFSyntheticKBOrder.Program :=
  AFSyntheticKBOrder.program T fixedTree

theorem actual_correct (T : Tree) : AFSyntheticKBOrder.Correct (actualProgram T) :=
  AFSyntheticKBOrder.program_correct T fixedTree

theorem actual_wf_exact (T : Tree) :
    WellFounded (AFSyntheticKBOrder.Before (actualProgram T)) ↔ ¬ HasBranch T :=
  AFSyntheticKBOrder.wf_exact T fixedTree fixedTree_hasBranch

theorem sync_excludes (T : Tree) {z : ℕ → ℕ}
    (h : ∀ n, (AFSyntheticKBOrder.syntheticTree T fixedTree).accepts (wordPrefix z n) = true) :
    ¬ InClass z := fun hz =>
  fixedTree_excludes (sync_project T fixedTree z h).2 (class_rightBranch hz)

private noncomputable def decodeDescent (T : Tree) (g : ℕ → AFSyntheticKBOrder.Point (actualProgram T))
    (hg : ∀ n, AFSyntheticKBOrder.Before (actualProgram T) (g (n + 1)) (g n)) :
    Descending where
  nodes n := (AFSyntheticKBOrder.toNode (AFSyntheticKBOrder.syntheticTree T fixedTree) (g n)).val
  step n := (AFSyntheticKBOrder.before_iff _ _ _).1 (hg n)

private theorem decodeDescent_name (T : Tree)
    (g : ℕ → AFSyntheticKBOrder.Point (actualProgram T))
    (hg : ∀ n, AFSyntheticKBOrder.Before (actualProgram T) (g (n + 1)) (g n)) :
    AFKBBranchGraph.wordName (decodeDescent T g hg) = fun n => (g n).val := by
  funext n
  exact congrArg Subtype.val (AFSyntheticKBOrder.of_to
    (AFSyntheticKBOrder.syntheticTree T fixedTree) (g n))

/-- Exact no-descent statement on the existing program's natural names.
Class membership applies to those names, not to a separately chosen coding. -/
theorem actual_no_class_descent (T : Tree)
    (g : ℕ → AFSyntheticKBOrder.Point (actualProgram T))
    (hg : ∀ n, AFSyntheticKBOrder.Before (actualProgram T) (g (n + 1)) (g n)) :
    ¬ InClass (fun n => (g n).val) := by
  intro hClass
  let d := decodeDescent T g hg
  have hc : InClass (AFKBBranchGraph.wordName d) := by
    simpa only [d, decodeDescent_name] using hClass
  apply sync_excludes T (z := branch d) _ (branch_in_class d hc)
  intro n
  let S := AFSyntheticKBOrder.syntheticTree T fixedTree
  have h : S.accepts (d.nodes (start d n + 0)) = true :=
    (AFSyntheticKBOrder.toNode S (g (start d n + 0))).property
  rw [exact_prefix_at d n 0] at h
  exact S.prefix_closed _ _ h

/-- User-facing raw-data form, with no subtype sequence provided separately. -/
theorem no_class_raw_descent (T : Tree) (a : ℕ → ℕ)
    (hd : ∀ n, (actualProgram T).accepts (a n) = true)
    (hs : ∀ n, (actualProgram T).before (a (n + 1)) (a n) = true) :
    ¬ InClass a :=
  actual_no_class_descent T (fun n => ⟨a n, hd n⟩) hs

noncomputable def actualFamily (trees : ℕ → Tree) (i : ℕ) : AFSyntheticKBOrder.Program :=
  AFSyntheticKBOrder.family fixedTree trees i

theorem actualFamily_wf_exact (trees : ℕ → Tree) (i : ℕ) :
    WellFounded (AFSyntheticKBOrder.Before (actualFamily trees i)) ↔ ¬ HasBranch (trees i) :=
  actual_wf_exact (trees i)

/-- The full first component gives an explicitly ill-founded reference
while the second component still excludes every class descent. -/
def fullTree : Tree := ⟨fun _ => true, fun _ _ _ => rfl⟩

theorem fullTree_not_wellFounded :
    ¬ WellFounded (AFSyntheticKBOrder.Before (actualProgram fullTree)) := by
  intro h
  exact (actual_wf_exact fullTree).1 h ⟨fun _ => 0, fun _ => rfl⟩

/-! No second decision procedure or alternative list encoding is needed:
the imported executable KB comparison itself is primitive recursive. -/
private abbrev WordPair := List ℕ × List ℕ

private def beforeDeps (p : WordPair) : List WordPair :=
  if p.1 = [] then [] else if p.2 = [] then [] else [(p.1.tail, p.2.tail)]

private def beforeStep (p : WordPair × List Bool) : Option Bool :=
  some (if p.1.1 = [] then false else if p.1.2 = [] then true else
    decide (p.1.1.headI < p.1.2.headI) ||
      (decide (p.1.1.headI = p.1.2.headI) && p.2.headI))

theorem before_primrec : Primrec₂ AFKleeneBrouwer.before := by
  change Primrec (fun p : WordPair => AFKleeneBrouwer.before p.1 p.2)
  apply Primrec.nat_omega_rec' (m := fun p : WordPair => p.1.length)
    (l := beforeDeps) (g := fun p l => beforeStep (p, l))
  · exact Primrec.list_length.comp Primrec.fst
  · exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const [])) (Primrec.const [])
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) (Primrec.const [])
        (Primrec.list_cons.comp (Primrec₂.pair.comp
          (Primrec.list_tail.comp Primrec.fst) (Primrec.list_tail.comp Primrec.snd))
          (Primrec.const [])))
  · change Primrec beforeStep
    have hL : Primrec (fun p : WordPair × List Bool => p.1.1) := Primrec.fst.comp Primrec.fst
    have hR : Primrec (fun p : WordPair × List Bool => p.1.2) := Primrec.snd.comp Primrec.fst
    have hLH := Primrec.list_headI.comp hL
    have hRH := Primrec.list_headI.comp hR
    exact Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp hL (Primrec.const [])) (Primrec.const false)
        (Primrec.ite (Primrec.eq.comp hR (Primrec.const [])) (Primrec.const true)
          (Primrec.or.comp ((Primrec.nat_lt.comp hLH hRH).decide)
            (Primrec.and.comp ((Primrec.eq.comp hLH hRH).decide)
              (Primrec.list_headI.comp Primrec.snd)))))
  · rintro ⟨s, t⟩ q hq
    cases s <;> cases t <;> simp [beforeDeps] at hq
    rcases hq with rfl
    simp
  · rintro ⟨s, t⟩
    cases s <;> cases t <;> rfl

theorem codeComparison_primrec (T : Tree) :
    Primrec₂ (AFSyntheticKBOrder.codeTree T).before := by
  change Primrec (fun p : ℕ × ℕ => (AFSyntheticKBOrder.codeTree T).before p.1 p.2)
  have hL : Primrec (fun p : ℕ × ℕ => AFSyntheticKBOrder.decodeWord p.1) :=
    Primrec.decode₂.comp Primrec.fst
  have hR : Primrec (fun p : ℕ × ℕ => AFSyntheticKBOrder.decodeWord p.2) :=
    Primrec.decode₂.comp Primrec.snd
  have hPure : Primrec₂ (fun p : ℕ × ℕ => fun s : List ℕ =>
      Option.casesOn (motive := fun _ => Bool) (AFSyntheticKBOrder.decodeWord p.2)
        false (AFKleeneBrouwer.before s)) := by
    change Primrec (fun p : (ℕ × ℕ) × List ℕ =>
      Option.casesOn (motive := fun _ => Bool) (AFSyntheticKBOrder.decodeWord p.1.2)
        false (AFKleeneBrouwer.before p.2))
    exact Primrec.option_casesOn (hR.comp Primrec.fst) (Primrec.const false)
      (before_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  apply (Primrec.option_casesOn hL (Primrec.const false) hPure).of_eq
  rintro ⟨a, b⟩
  cases ha : AFSyntheticKBOrder.decodeWord a <;>
    cases hb : AFSyntheticKBOrder.decodeWord b <;>
      simp [AFSyntheticKBOrder.codeTree, ha, hb]

theorem sync_membership_primrec {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    Primrec₂ (fun i s => (AFSyntheticKBOrder.syntheticTree (trees i) fixedTree).accepts s) := by
  change Primrec (fun p : ℕ × List ℕ =>
    (AFSyntheticKBOrder.syntheticTree (trees p.1) fixedTree).accepts p.2)
  have hLeft : Primrec AFSynchronizedTrees.leftCode :=
    Primrec.list_map Primrec.id
      ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).to₂
  have hRight : Primrec AFSynchronizedTrees.rightCode :=
    Primrec.list_map Primrec.id
      ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd).to₂
  exact Primrec.and.comp (h.comp Primrec.fst (hLeft.comp Primrec.snd))
    (fixedTree_primrec.comp (hRight.comp Primrec.snd))

theorem actualFamily_domain_primrec {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    Primrec₂ (fun i a => (actualFamily trees i).accepts a) := by
  change Primrec (fun p : ℕ × ℕ => (actualFamily trees p.1).accepts p.2)
  have hDecode : Primrec (fun p : ℕ × ℕ => AFSyntheticKBOrder.decodeWord p.2) :=
    Primrec.decode₂.comp Primrec.snd
  apply (Primrec.option_casesOn hDecode (Primrec.const false)
    ((sync_membership_primrec h).comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      Primrec₂.right)).of_eq
  rintro ⟨i, a⟩
  cases ha : AFSyntheticKBOrder.decodeWord a <;>
    simp [actualFamily, AFSyntheticKBOrder.family, AFSyntheticKBOrder.program,
      AFSyntheticKBOrder.codeTree, ha]

theorem actual_comparison_primrec (T : Tree) :
    Primrec₂ (actualProgram T).before :=
  codeComparison_primrec _

/-- The inputs are shifted by one and the full-component reference is fixed at zero. -/
noncomputable def withReference (trees : ℕ → Tree) : ℕ → AFSyntheticKBOrder.Program :=
  actualFamily (AFSynchronizedTrees.withReference fullTree trees)

theorem reference_not_wellFounded (trees : ℕ → Tree) :
    ¬ WellFounded (AFSyntheticKBOrder.Before (withReference trees 0)) :=
  fullTree_not_wellFounded

theorem shifted_wf_exact (trees : ℕ → Tree) (i : ℕ) :
    WellFounded (AFSyntheticKBOrder.Before (withReference trees (i + 1))) ↔
      ¬ HasBranch (trees i) :=
  actual_wf_exact (trees i)

theorem referenceFamily_no_class_descent (trees : ℕ → Tree) (i : ℕ) (a : ℕ → ℕ)
    (hd : ∀ n, (withReference trees i).accepts (a n) = true)
    (hs : ∀ n, (withReference trees i).before (a (n + 1)) (a n) = true) :
    ¬ InClass a :=
  no_class_raw_descent (AFSynchronizedTrees.withReference fullTree trees i) a hd hs

theorem withReference_domain_primrec {trees : ℕ → Tree}
    (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    Primrec₂ (fun i a => (withReference trees i).accepts a) := by
  apply actualFamily_domain_primrec
  change Primrec (fun p : ℕ × List ℕ =>
    (AFSynchronizedTrees.withReference fullTree trees p.1).accepts p.2)
  have hTest : Primrec (fun p : ℕ × List ℕ =>
      if p.1 = 0 then true else (trees p.1.pred).accepts p.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const true)
      (h.comp (Primrec.pred.comp Primrec.fst) Primrec.snd)
  apply hTest.of_eq
  rintro ⟨i, s⟩
  cases i <;> simp [AFSynchronizedTrees.withReference, fullTree]

theorem withReference_comparison_primrec (trees : ℕ → Tree) (i : ℕ) :
    Primrec₂ (withReference trees i).before :=
  actual_comparison_primrec _

end AFReserveSyntheticKB
