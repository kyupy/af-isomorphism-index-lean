import AFEffectiveSkolem
import AFAnalyticComplement
import AFReserveTraceFormula

/-! A fixed primitive-recursive prefix tree for the actual reserved
hierarchy complement, obtained without embedding arbitrary PR atoms
into the small fixed arithmetic gate set. -/

namespace AFReserveEffectivePrefix

open AFEffectiveOracleEval AFEffectiveSkolem AFNumericSkolem
open AFReserveDescriptionFormula AFReservedHierarchyIndexed AFReserveTraceFormula
open AFOracleTracePacketAccess AFOracleTraceAggregate

private theorem constArg (n : Nat) : Primrec (fun _ : List Nat => n) := Primrec.const n

private theorem pairArg' {a b : Arg} (ha : Primrec a) (hb : Primrec b) :
    Primrec (pairArg a b) := pairArg_prim ha hb

private theorem fieldDom {a : Arg} (ha : Primrec a) : Primrec (field Index.domain a) :=
  unpackFields_prim.1.comp ha

private theorem fieldBefore {a : Arg} (ha : Primrec a) : Primrec (field Index.before a) :=
  unpackFields_prim.2.1.comp ha

private theorem fieldReserve {a : Arg} (ha : Primrec a) : Primrec (field Index.reserve a) :=
  unpackFields_prim.2.2.1.comp ha

private theorem fieldBase {a : Arg} (ha : Primrec a) : Primrec (field Index.base a) :=
  unpackFields_prim.2.2.2.1.comp ha

private theorem fieldSelected {a : Arg} (ha : Primrec a) : Primrec (field Index.selected a) :=
  unpackFields_prim.2.2.2.2.1.comp ha

private theorem fieldReader {a : Arg} (ha : Primrec a) : Primrec (field Index.reader a) :=
  unpackFields_prim.2.2.2.2.2.comp ha

private theorem tail_prim : Primrec (@List.tail Nat) := Primrec.list_tail

private theorem efEq {a b : Arg} (ha : Primrec a) (hb : Primrec b) :
    Effective (AFReserveDescriptionFormula.eq a b) :=
  ⟨Decides.pure ((Primrec.eq.comp ha hb).decide) (fun _ _ => decide_eq_true_iff)⟩

private theorem efBit {a : Arg} (ha : Primrec a) : Effective (bitArg a) :=
  ⟨efEq ha (constArg 0), efEq ha (constArg 1)⟩

private theorem efRuns {p a v : Arg} (hp : Primrec p) (ha : Primrec a) (hv : Primrec v) :
    Effective (runs p a v) :=
  ⟨Decides.pure (bounded_comp_prim (hp.comp tail_prim) (ha.comp tail_prim) (hv.comp tail_prim)
    (var_prim 0)) (fun _ _ => Iff.rfl)⟩

private theorem efDom {i a : Arg} (hi : Primrec i) (ha : Primrec a) : Effective (dom i a) :=
  efRuns (fieldDom hi) ha (constArg 1)

private theorem efBefore {i a b : Arg} (hi : Primrec i) (ha : Primrec a) (hb : Primrec b) :
    Effective (before i a b) :=
  efRuns (fieldBefore hi) (pairArg' ha hb) (constArg 1)

private theorem efRel {i a b : Arg} (hi : Primrec i) (ha : Primrec a) (hb : Primrec b) :
    Effective (rel i a b) :=
  ⟨efDom hi ha, efDom hi hb, efBefore hi ha hb⟩

private theorem efGoodFormula : Effective goodFormula := by
  change Effective domainTotal ∧ Effective beforeTotal ∧ Effective reserveTotal ∧
    Effective reserveInjective ∧ Effective reserveFresh ∧ Effective irrefl ∧
    Effective transitive ∧ Effective linearTotal ∧ Effective least ∧
    Effective (dom (var 0) (field Index.selected (var 0))) ∧
    Nonempty (Decides (fun _ (_ : List Nat) => True))
  let h (n : Nat) := var_prim n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    efDom (h 0) (fieldSelected (h 0)), ⟨Decides.pure (Primrec.const true) (by simp)⟩⟩
  · exact ⟨efBit (h 0), efRuns (fieldDom (h 2)) (h 1) (h 0)⟩
  · exact ⟨efBit (h 0), efRuns (fieldBefore (h 3)) (pairArg' (h 2) (h 1)) (h 0)⟩
  · exact efRuns (fieldReserve (h 2)) (h 1) (h 0)
  · exact ⟨⟨efRuns (fieldReserve (h 3)) (h 2) (h 0),
      efRuns (fieldReserve (h 3)) (h 1) (h 0)⟩, efEq (h 2) (h 1)⟩
  · exact ⟨efRuns (fieldReserve (h 2)) (h 1) (h 0), efDom (h 2) (h 0)⟩
  · exact efRel (h 1) (h 0) (h 0)
  · exact ⟨⟨efRel (h 3) (h 2) (h 1), efRel (h 3) (h 1) (h 0)⟩,
      efRel (h 3) (h 2) (h 0)⟩
  · exact ⟨⟨efDom (h 2) (h 1), efDom (h 2) (h 0), efEq (h 1) (h 0)⟩,
      ⟨efRel (h 2) (h 1) (h 0), efRel (h 2) (h 0) (h 1)⟩⟩
  · exact ⟨efDom (h 0) (fieldBase (h 0)),
      ⟨⟨efDom (h 1) (h 0), efEq (h 0) (fieldBase (h 1))⟩,
        efRel (h 1) (fieldBase (h 1)) (h 0)⟩⟩

private theorem efOracleRuns {p : Arg} {a v : OArg} (hp : Primrec p)
    (ea : Eval a) (ev : Eval v) : Effective (oracleRuns p a v) := by
  let rest := (ea.pre tail_prim).pair ((ev.pre tail_prim).pair (Eval.pure (var_prim 0)))
  let packet := (Eval.pure (hp.comp tail_prim)).pair rest
  exact ⟨Decides.ofEval (packet.map bounded_prim)⟩

private def track1Arg {a : Arg} (ha : Primrec a) :
    Eval (fun D xs => hierarchyTape D (a xs)) :=
  Eval.read.pre (Primrec₂.natPair.comp (constArg 1)
    (Primrec₂.natPair.comp (constArg 1) ha))

private def descendingArg {a : Arg} (ha : Primrec a) :
    Eval (fun D xs => descendingTape D (a xs)) :=
  Eval.read.pre (Primrec₂.natPair.comp (constArg 1)
    (Primrec₂.natPair.comp (constArg 0) ha))

private theorem efDesc : Effective descFormula := by
  have h1 := descendingArg (Primrec.succ.comp (var_prim 0))
  have h0 := descendingArg (var_prim 0)
  have one : Eval (fun (_ : Oracle) (_ : List Nat) => (1 : Nat)) := Eval.pure (constArg 1)
  exact ⟨efOracleRuns (fieldDom (var_prim 1)) h1 one,
    efOracleRuns (fieldDom (var_prim 1)) h0 one,
    efOracleRuns (fieldBefore (var_prim 1)) ((h1.pair h0).map Primrec₂.natPair) one⟩

private def readEq {a b : OArg} (r : Eval a) (s : Eval b) :
    Decides (fun D xs => a D xs = b D xs) where
  check D xs := a D xs == b D xs
  eval := (r.pair s).map Primrec.beq
  correct := fun _ _ => beq_iff_eq

private theorem efRowEq {a q v : Arg} (ha : Primrec a) (hq : Primrec q) (hv : Primrec v) :
    Effective (rowEq a q v) :=
  ⟨readEq (track1Arg (pairArg' ha hq)) (Eval.pure hv)⟩

private theorem efTapeEq (s : Site) {i a address value : Arg} (hi : Primrec i) (ha : Primrec a)
    (hd : Primrec address) (hv : Primrec value) : Effective (tapeEq s i a address value) := by
  cases s with
  | selected => exact ⟨readEq (track1Arg (pairArg' (fieldSelected hi) hd)) (Eval.pure hv)⟩
  | predecessor =>
    have hRow : Primrec (fun xs => (address xs).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hd)
    have hGate := And.intro (efDom hi hRow) (efBefore hi hRow ha)
    exact ⟨⟨hGate, ⟨readEq (track1Arg hd) (Eval.pure hv)⟩⟩,
      ⟨hGate, efEq (constArg 0) hv⟩⟩

private theorem efLength {p n : Arg} (hp : Primrec p) (hn : Primrec n) :
    Effective (answerLength p n) :=
  ⟨Decides.pure (answerLengthEq_primrec.comp (hp.pair hn)) (fun _ _ => Iff.rfl)⟩

private theorem efAnswerAt {p pos v : Arg} (hp : Primrec p) (hj : Primrec pos) (hv : Primrec v) :
    Effective (answerAt p pos v) :=
  ⟨Decides.pure (answerAtEq_primrec.comp (hp.pair (hj.pair hv))) (fun _ _ => Iff.rfl)⟩

private theorem efRequestNone {n z pos : Arg} (hn : Primrec n) (hz : Primrec z) (hj : Primrec pos) :
    Effective (requestNo n z pos) :=
  ⟨Decides.pure (requestNone_primrec.comp (hn.pair (hz.pair hj))) (fun _ _ => Iff.rfl)⟩

private theorem efRequestSome {n z pos address : Arg} (hn : Primrec n) (hz : Primrec z)
    (hj : Primrec pos) (hd : Primrec address) : Effective (requestAt n z pos address) :=
  ⟨Decides.pure (requestSome_primrec.comp (hn.pair (hz.pair (hj.pair hd)))) (fun _ _ => Iff.rfl)⟩

private theorem efBelow {n pos : Arg} (hn : Primrec n) (hj : Primrec pos) :
    Effective (below pos n) :=
  ⟨Decides.pure ((Primrec.nat_lt.comp hj hn).decide) (fun _ _ => decide_eq_true_iff)⟩

private theorem efAnswers (s : Site) {i a n z p : Arg} (hi : Primrec i) (ha : Primrec a)
    (hn : Primrec n) (hz : Primrec z) (hp : Primrec p) :
    Effective (answersFormula s i a n z p) := by
  let h := var_prim
  exact ⟨efLength hp hn, efBelow (lift_prim 1 hn) (h 0),
    ⟨efRequestNone (lift_prim 1 hn) (lift_prim 1 hz) (h 0),
      efAnswerAt (lift_prim 1 hp) (h 0) (constArg 0)⟩,
    ⟨efRequestSome (lift_prim 3 hn) (lift_prim 3 hz) (h 2) (h 1),
      efAnswerAt (lift_prim 3 hp) (h 2) (h 0),
      efTapeEq s (lift_prim 3 hi) (lift_prim 3 ha) (h 1) (h 0)⟩⟩

private theorem efAggregate {q v : OArg} {n z p : Arg} (hq : Eval q) (hn : Primrec n)
    (hv : Eval v) (hz : Primrec z) (hp : Primrec p) : Effective (aggregateAtom q n v z p) := by
  let rest := (Eval.pure hn).pair (hv.pair ((Eval.pure hz).pair (Eval.pure hp)))
  exact ⟨Decides.ofEval ((hq.pair rest).map encodedCheck_primrec)⟩

private theorem efTrace (s : Site) {i a n z : Arg} {q v : OArg}
    (hi : Primrec i) (ha : Primrec a) (hq : Eval q) (hn : Primrec n) (hv : Eval v) (hz : Primrec z) :
    Effective (traceFormula s i a q n v z) := by
  have hp : Primrec (fun l : List Nat => l.drop 1) :=
    Primrec.list_drop.comp (Primrec.const 1) Primrec.id
  exact ⟨efAnswers s (lift_prim 1 hi) (lift_prim 1 ha) (lift_prim 1 hn) (lift_prim 1 hz)
    (var_prim 0), efAggregate (hq.pre hp) (lift_prim 1 hn) (hv.pre hp) (lift_prim 1 hz)
    (var_prim 0)⟩

private theorem efPredecessor : Effective predecessorFormula :=
  efTrace .predecessor (var_prim 5) (var_prim 4) (Eval.pure (var_prim 3)) (var_prim 2)
    (Eval.pure (var_prim 1)) (var_prim 0)

private theorem efSelected : Effective selectedFormula :=
  efTrace .selected (var_prim 3) (constArg 0)
    (Eval.pure (pairArg' (fieldReader (var_prim 3)) (var_prim 2))) (var_prim 1)
    (Eval.read.pre (Primrec₂.natPair.comp (constArg 0) (var_prim 2))) (var_prim 0)

private theorem efHierarchy : Effective (hierarchyFormula realization) :=
  ⟨efRowEq (fieldBase (var_prim 1)) (var_prim 0) (constArg 0),
    ⟨efDom (var_prim 2) (var_prim 1), efEq (var_prim 1) (fieldBase (var_prim 2))⟩,
    ⟨efRowEq (var_prim 1) (var_prim 0) (constArg 0), efPredecessor⟩,
    ⟨efRowEq (var_prim 1) (var_prim 0) (constArg 1), efPredecessor⟩⟩

theorem concrete_effective : Effective concreteDescription :=
  ⟨efGoodFormula, efDesc, efHierarchy, efSelected⟩

/-- The nested complement oracle is just one fixed address reindexing. -/
def localAddress (k j : Nat) : Nat :=
  if j.unpair.1 = 0 then
    if j.unpair.2.unpair.1 = 0 then Nat.pair 0 j.unpair.2.unpair.2
    else Nat.pair 1 (Nat.pair 0 (Nat.pair k.unpair.1 j.unpair.2.unpair.2))
  else Nat.pair 1 (Nat.pair 1 (Nat.pair k.unpair.1 j.unpair.2))

set_option maxHeartbeats 500000 in
theorem localAddress_prim : Primrec₂ localAddress := by
  change Primrec (fun x : Nat × Nat => localAddress x.1 x.2)
  have hk : Primrec (fun x : Nat × Nat => x.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hj : Primrec (fun x : Nat × Nat => x.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hv : Primrec (fun x : Nat × Nat => x.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hTag : Primrec (fun x : Nat × Nat => x.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hv)
  have hVal : Primrec (fun x : Nat × Nat => x.2.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hv)
  exact Primrec.ite (Primrec.eq.comp hj (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp hTag (Primrec.const 0))
      (Primrec₂.natPair.comp (Primrec.const 0) hVal)
      (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp (Primrec.const 0)
        (Primrec₂.natPair.comp hk hVal))))
    (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp hk hv)))

theorem localOracle_eq (D : Oracle) (k : Nat) :
    AFAnalyticComplement.localOracle D k.unpair.1 = fun j => D (localAddress k j) := by
  funext j
  by_cases h : j.unpair.1 = 0 <;> by_cases h' : j.unpair.2.unpair.1 = 0 <;>
    simp [AFAnalyticComplement.localOracle, AFAnalyticComplement.source,
      AFAnalyticComplement.realCounterexample, AFAnalyticComplement.skolemChoices,
      localAddress, join, track, h, h']

theorem concrete_test_decides :
    Nonempty (Decides (fun D k => AFAnalyticComplement.test concreteDescription D k)) := by
  obtain ⟨r⟩ := skolem_test_effective (.not concreteDescription) concrete_effective
  refine ⟨((r.pre Primrec.unpair).reindex localAddress_prim).congr ?_⟩
  intro D k
  rw [← localOracle_eq]
  rfl

def HasPath (accept : List Nat → Bool) (z : Oracle) : Prop :=
  ∀ k, accept (AFAnalyticPrefix.initial z k) = true

/-- A single tree package; its name does not assume that the reserved
hierarchy class has already been identified with unrestricted HYP. -/
structure Countertree where
  accept : List Nat → Bool
  primrec : Primrec accept
  closed : ∀ s, accept s = true → ∀ k, accept (s.take k) = true
  projected : ∀ f, ¬ AFReservedHierarchyClosure.InClass f ↔
    ∃ z, AFAnalyticComplement.source z = f ∧ HasPath accept z
  nonempty : ∃ z, HasPath accept z
  excludes : ∀ z, HasPath accept z → ¬ AFReservedHierarchyClosure.InClass z

/-- No arithmetic realization, effective index family or relative
interpreter is hypothesized at the terminal. -/
theorem countertree_exists : Nonempty Countertree := by
  obtain ⟨d⟩ := concrete_test_decides
  let r := reject d.eval
  have hClass (f : Oracle) :
      AFAnalyticComplement.InClass concreteDescription f ↔ AFReservedHierarchyClosure.InClass f :=
    (inClass_iff_concrete f).symm
  have hTest (z : Oracle) :
      HasPath (AFAnalyticPrefix.accept r) z ↔ ∀ k, AFAnalyticComplement.test concreteDescription z k :=
    (branch_iff_eval d.eval z).trans (forall_congr' (d.correct z))
  have hProj (f : Oracle) : ¬ AFReservedHierarchyClosure.InClass f ↔
      ∃ z, AFAnalyticComplement.source z = f ∧ HasPath (AFAnalyticPrefix.accept r) z := by
    exact (not_congr (hClass f).symm).trans
      ((AFAnalyticComplement.not_class_iff_test concreteDescription f).trans
        (exists_congr fun z => and_congr Iff.rfl (hTest z).symm))
  refine ⟨⟨AFAnalyticPrefix.accept r, tree_prim d.eval,
    fun s hs k => AFAnalyticPrefix.accept_take r hs k, hProj, ?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := AFAnalyticComplement.exists_off_countable_unique AtIndex index_unique
    have hOff : ¬ AFReservedHierarchyClosure.InClass f := fun hc =>
      let ⟨n, hn⟩ := (inClass_iff_exists_index f).1 hc
      hf n hn
    obtain ⟨z, _, hz⟩ := (hProj f).1 hOff
    exact ⟨z, hz⟩
  · intro z hz hc
    have hOff := (hProj (AFAnalyticComplement.source z)).2 ⟨z, rfl, hz⟩
    exact hOff (inClass_source z hc)

noncomputable def fixedCountertree : Countertree := Classical.choice countertree_exists

theorem fixed_computable : Computable fixedCountertree.accept := fixedCountertree.primrec.to_comp

theorem fixed_nonempty : ∃ z, HasPath fixedCountertree.accept z := fixedCountertree.nonempty

theorem fixed_excludes (z : Oracle) (h : HasPath fixedCountertree.accept z) :
    ¬ AFReservedHierarchyClosure.InClass z := fixedCountertree.excludes z h

end AFReserveEffectivePrefix
