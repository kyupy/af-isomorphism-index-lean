import AFReserveBoundedIntervals
import AFHarrisonPlateauClosure

/-! Actual reserve-admissibility inputs for the Harrison block and
plateau lemmas.  This module leaves all-block well-foundedness and
the selected-chain analytic bound as separate inputs. -/
namespace AFHarrisonReserveInputs

open scoped Ordinal
open Set AFReserveJumpHierarchy AFKBQueryComputability AFRelativeJump
open AFReservedHierarchyClosure AFChurchKleene AFHarrisonBlockLength
open AFReservedPhaseIssued AFReservedPhaseLayout AFReservedHierarchyIndexed
open AFHarrisonIntervalCore AFHarrisonBoundTest
open AFReserveLeast AFReserveBoundedIntervals

private def noStages : OrderCode := ⟨fun _ => false,fun _ _ => false⟩

private theorem noStages_linear : noStages.StrictLinear where
  irrefl := by simp [noStages,OrderCode.Rel]
  trans := by simp [noStages,OrderCode.Rel]
  total := by simp [noStages]

private theorem noStages_wf : WellFounded noStages.Rel :=
  ⟨fun a => Acc.intro a (by simp [noStages,OrderCode.Rel])⟩

/-- An actual indexed witness exists already for an empty stage
order. Every ordinary computable tape lowers to its terminal tape. -/
theorem computable_inClass {D : AFReserveJumpHierarchy.Tape} (hD : Computable D) : InClass D := by
  obtain ⟨i,H,hi,hH,_⟩ := issued_hierarchy_exists noStages 2
    (Computable.const false) (Computable.const false) noStages_linear noStages_wf
  obtain ⟨w⟩ := hi.terminal_inClass hH
  have hRead : ComputableIn {asOracle (rowsOf H (terminal 2))} D :=
    hD.computableIn
  exact ⟨w.lower hRead⟩

def boolTape (g : ℕ → Bool) (n : ℕ) : ℕ := cond (g n) 1 0

theorem boolTape_comp {g : ℕ → Bool} (hg : Computable g) : Computable (boolTape g) :=
  Computable.cond hg (Computable.const 1) (Computable.const 0)

@[simp] theorem boolTape_one (g : ℕ → Bool) (n : ℕ) :
    boolTape g n = 1 ↔ g n = true := by
  cases h : g n <;> simp [boolTape,h]

theorem classSet_of_boolean {α : Type} [LinearOrder α] (M : Presentation α)
    (g : ℕ → Bool) (hg : Computable g) :
    ClassSet M {x | g (M.names x).val = true} := by
  let test := fun n => M.code.accepts n && g n
  have ht := (Primrec₂.to_comp Primrec.and).comp M.accepts hg
  refine ⟨boolTape test,computable_inClass (boolTape_comp ht),?_,?_⟩
  · intro n hn
    exact ((Bool.and_eq_true _ _).mp ((boolTape_one _ _).mp hn)).1
  · intro x
    rw [boolTape_one]
    simp [test,(M.names x).property]

theorem classSet_univ {α : Type} [LinearOrder α] (M : Presentation α) :
    ClassSet M (Set.univ : Set α) := by
  simpa using classSet_of_boolean M (fun _ => true) (Computable.const true)

/-- The least original accepted natural point, not an ordinal-index
assumption. The membership tape is literally the Boolean domain. -/
theorem exists_least_accepted {P : OrderCode} (he : EffectiveOrder P) (hL : P.StrictLinear)
    (hNo : ¬ HasClassDescent P) (hN : ∃ n, P.accepts n = true) :
    ∃ n, P.IsLeast n := by
  obtain ⟨n,hn,hmin⟩ := class_least he hL hNo
    (computable_inClass (boolTape_comp he.accepts))
    (fun n hn => (boolTape_one P.accepts n).mp hn)
    (by simpa only [boolTape_one] using hN)
  refine ⟨n,(boolTape_one _ _).mp hn,fun a ha hne => ?_⟩
  exact (hmin a ((boolTape_one _ _).mpr ha)).resolve_left (Ne.symm hne)

theorem exists_least_point {α : Type} [LinearOrder α] (M : Presentation α)
    (hNo : ¬ HasClassDescent M.code) (hN : Nonempty α) :
    ∃ a : α, ∀ x : α, a ≤ x := by
  obtain ⟨x⟩ := hN
  obtain ⟨a,ha⟩ := effectiveLeast_of_noClassDescent M hNo _ (classSet_univ M)
    ⟨x,Set.mem_univ x⟩
  exact ⟨a,fun b => ha.2 (Set.mem_univ b)⟩

/-- Ordinary acceptance guards preserve reserve-class admission,
without closure under a second unrelated oracle. -/
theorem classSet_guard {α : Type} [LinearOrder α] (M : Presentation α) {A : Set α}
    (hA : ClassSet M A) (g : ℕ → Bool) (hg : Computable g) :
    ClassSet M {x | g (M.names x).val = true ∧ x ∈ A} := by
  classical
  obtain ⟨U,⟨w⟩,_,hU⟩ := classSet_compl M hA
  let guard := fun n => M.code.accepts n && g n
  let D := maskNeg U guard id
  have hGuard := (Primrec₂.to_comp Primrec.and).comp M.accepts hg
  refine ⟨D,⟨w.lower (maskNeg_relative U guard id hGuard Computable.id)⟩,?_,?_⟩
  · intro n hn
    exact ((Bool.and_eq_true _ _).mp ((maskNeg_one _ _ _ n).mp hn).1).1
  · intro x
    change maskNeg U guard id (M.names x).val = 1 ↔ g (M.names x).val = true ∧ x ∈ A
    rw [maskNeg_one]
    simp [guard,(M.names x).property,hU x]

theorem before_exact {α : Type} [LinearOrder α] (M : Presentation α) (a b : α) :
    M.code.before (M.names a).val (M.names b).val = true ↔ a < b :=
  ⟨fun h => M.names.map_rel_iff.mp ⟨(M.names a).property,(M.names b).property,h⟩,
    fun h => (M.names.map_rel_iff.mpr h).2.2⟩

theorem classSet_guard_lt {α : Type} [LinearOrder α] (M : Presentation α) {A : Set α}
    (hA : ClassSet M A) (a : α) : ClassSet M {x | x < a ∧ x ∈ A} := by
  let g := fun n => M.code.before n (M.names a).val
  have hg : Computable g := M.before.comp Computable.id (Computable.const _)
  have h := classSet_guard M hA g hg
  have he : {x | g (M.names x).val = true ∧ x ∈ A} =
      {x | x < a ∧ x ∈ A} := by
    ext x
    exact and_congr (before_exact M x a) Iff.rfl
  rwa [he] at h

theorem classSet_guard_le {α : Type} [LinearOrder α] (M : Presentation α) {A : Set α}
    (hA : ClassSet M A) (a : α) : ClassSet M {x | x ≤ a ∧ x ∈ A} := by
  let g := fun n => !M.code.before (M.names a).val n
  have hg : Computable g := Primrec.not.to_comp.comp
    (M.before.comp (Computable.const _) Computable.id)
  have h := classSet_guard M hA g hg
  have he : {x | g (M.names x).val = true ∧ x ∈ A} =
      {x | x ≤ a ∧ x ∈ A} := by
    ext x
    apply and_congr _ Iff.rfl
    change (!M.code.before (M.names a).val (M.names x).val) = true ↔ x ≤ a
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact (not_congr (before_exact M a x)).trans not_lt
  rwa [he] at h

private theorem leftQuery_comp (p c t z : ℕ) :
    Computable (fun n => AFRemovalPhaseZero.bitIndex p c t z n) :=
  (Primrec₂.natPair.comp (Primrec.const p)
    (Primrec₂.natPair.comp (Primrec.const c) (Primrec₂.natPair.comp (Primrec.const t)
      (Primrec₂.natPair.comp (Primrec.const z) Primrec.id)))).to_comp

private theorem leftFamily_domain {α : Type} [LinearOrder α] (M : Presentation α) (b : α) :
    Computable₂ (fun x z => (clipCode M.code x (M.names b).val).accepts z) := by
  let b0 := (M.names b).val
  have hg : Computable (fun p : ℕ × ℕ => ((p.1,b0),p.2)) :=
    (Computable.fst.pair (Computable.const b0)).pair Computable.snd
  exact Computable.comp
    (f := fun v : (ℕ × ℕ) × ℕ => (clipCode M.code v.1.1 v.1.2).accepts v.2)
    (g := fun p : ℕ × ℕ => ((p.1,b0),p.2))
    (clipCode_domain_computable M.code M.accepts M.before) hg

private theorem leftFamily_before {α : Type} [LinearOrder α] (M : Presentation α) (b : α) :
    AFRemovalPhaseOne.BeforeComputable (fun x => clipCode M.code x (M.names b).val) := by
  exact Computable.comp
    (f := fun w : ℕ × ℕ => M.code.before w.1 w.2)
    (g := fun v : (ℕ × ℕ) × ℕ => (v.1.2,v.2))
    M.before ((Computable.snd.comp Computable.fst).pair Computable.snd)

private theorem bounded_reverse {α : Type} [LinearOrder α] {x b : α}
    (h : b < x) (δ : Ordinal.{0}) : BoundedInterval x b δ := by
  have hEmpty : IsEmpty (Set.Icc x b) := ⟨fun y => h.not_ge (y.property.1.trans y.property.2)⟩
  exact ⟨{
    toEmbedding := {
      toFun := fun a => (hEmpty.false a).elim
      inj' := fun a _ _ => (hEmpty.false a).elim }
    map_rel_iff' := fun {a} => (hEmpty.false a).elim }⟩

/-- Uniform in the LEFT endpoint: the clip varies and the selected
greatest point of every nonempty clipped order has the same raw name. -/
theorem bounded_left_classSet {α : Type} [LinearOrder α] (M : Presentation α) (b : α)
    (δ : Ordinal.{0}) (hδ : δ < omegaCK) :
    ClassSet M {x | BoundedInterval x b δ} := by
  classical
  obtain ⟨S,hS⟩ := (lt_omegaCK_iff δ).mp hδ
  let B := fun x => clipCode M.code x (M.names b).val
  obtain ⟨i,H,hi,hH,_⟩ := issued_hierarchy_exists S.code 2
    S.accepts_computable S.before_computable S.strictLinear S.wf
  obtain ⟨K0⟩ := AFRemovalPhaseZero.inputs_exist S.code phase1
    S.accepts_computable S.before_computable phase1_primrec.to_comp
  obtain ⟨K1⟩ := AFRemovalPhaseOne.inputs_exist B phase0
    (leftFamily_domain M b) (leftFamily_before M b) phase0_primrec.to_comp
  obtain ⟨KT⟩ := AFRemovalPhaseOne.terminal_inputs_exist S.code phase1
    S.accepts_computable phase1_primrec.to_comp
  let c := AFRemovalPhaseOne.templatePair K0 K1
  let q := fun n => AFRemovalPhaseZero.phaseZeroIndex KT c 0 (M.names b).val n
  let U := rowsOf H (terminal 2)
  have hq : Computable q := leftQuery_comp _ c 0 _
  let leGuard := fun n => !M.code.before (M.names b).val n
  have hl : Computable leGuard := Primrec.not.to_comp.comp
    (M.before.comp (Computable.const _) Computable.id)
  let g := fun n => M.code.accepts n && leGuard n
  have hg : Computable g := (Primrec₂.to_comp Primrec.and).comp M.accepts hl
  let D := maskNeg U g q
  obtain ⟨w⟩ := hi.terminal_inClass hH
  have hL : AFRemovalPhaseOne.Layout S.code (layout S.code 2) base phase0 phase1 :=
    ⟨fun _ hn => phase0_valid S.code hn,fun _ hn => phase1_valid S.code hn,
      fun n _ => own_before S.code n,fun _ _ h => earlier_before S.code h⟩
  obtain ⟨ht,hBase⟩ := terminal_valid S.code 2
  have hNeg : ClassSet M {x | x ≤ b ∧ ¬ BoundedInterval x b δ} := by
    refine ⟨D,⟨w.lower (maskNeg_relative U g q hg hq)⟩,fun n hn => ?_,fun x => ?_⟩
    · exact ((Bool.and_eq_true _ _).mp ((maskNeg_one _ _ _ n).mp hn).1).1
    · change maskNeg U g q (M.names x).val = 1 ↔ x ≤ b ∧ ¬ BoundedInterval x b δ
      rw [maskNeg_one]
      have hgx : g (M.names x).val = true ↔ x ≤ b := by
        simp only [g,(M.names x).property,Bool.true_and,leGuard,
          Bool.not_eq_true',Bool.eq_false_iff]
        exact (not_congr (before_exact M b x)).trans not_lt
      rw [hgx]
      apply and_congr_right
      intro hxb
      have he : U (q (M.names x).val) = 1 ↔ BoundedInterval x b δ := by
        rw [← hS]
        exact AFRemovalPhaseOne.terminal_closed_bound S K0 K1 KT (hi.on_layout hH)
          hL (terminal 2) (M.names x).val ht hBase
          (fun u hu => phase1_before_terminal S.code hu) hxb
            (restrictRelIso M (Set.Icc x b) (closedTest M x b) (closedTest_exact M x b))
      exact not_congr he
  have hp := classSet_compl M hNeg
  have he : ({x | x ≤ b ∧ ¬ BoundedInterval x b δ} : Set α)ᶜ =
      {x | BoundedInterval x b δ} := by
    ext x
    change ¬ (x ≤ b ∧ ¬ BoundedInterval x b δ) ↔ BoundedInterval x b δ
    by_cases hx : x ≤ b
    · simp [hx]
    · simp [hx,bounded_reverse (lt_of_not_ge hx) δ]
  rwa [he] at hp

/-- The first exact plateau guard supplied to the pure closure proof. -/
theorem plateau_strict_guard {α : Type} [LinearOrder α] (M : Presentation α)
    (a b : α) (δ : Ordinal.{0}) (hδ : δ < omegaCK) :
    ClassSet M {x | x < a ∧ BoundedInterval x b δ} :=
  classSet_guard_lt M (bounded_left_classSet M b δ hδ) a

/-- The second exact plateau guard supplied to the pure closure proof. -/
theorem plateau_nonstrict_guard {α : Type} [LinearOrder α] (M : Presentation α)
    (b : α) (δ : Ordinal.{0}) (hδ : δ < omegaCK) :
    ClassSet M {x | x ≤ b ∧ BoundedInterval x b δ} :=
  classSet_guard_le M (bounded_left_classSet M b δ hδ) b

/-- Pointwise well-founded closed intervals have their ACTUAL rank
below CK, by executable clipping of the original presentation. -/
theorem wf_interval_type_lt_omegaCK {α : Type} [LinearOrder α] (M : Presentation α)
    (a b : α) (hw : (Set.Icc a b).IsWF) :
    let _ : WellFoundedLT (Set.Icc a b) := hw
    typeLT (Set.Icc a b) < omegaCK := by
  let _ : WellFoundedLT (Set.Icc a b) := hw
  let P := restrictWellOrder M (Set.Icc a b) (closedTest M a b)
    (closedTest_computable M a b) (closedTest_exact M a b) hw
  exact type_lt_omegaCK_of_presentation P
    (restrictRelIso M (Set.Icc a b) (closedTest M a b) (closedTest_exact M a b))

/-- Exact effective inputs of the block-length module, independently
of the proof that the blocks are well-founded. -/
theorem block_effective_inputs {α : Type} [LinearOrder α] (M : Presentation α)
    (hNo : ¬ HasClassDescent M.code) :
    EffectiveLeast (ClassSet M) ∧
      ∀ m : α, (∀ x ∈ block m, m ≤ x) → ∀ δ < omegaCK, ClassSet M (TooLong m δ) :=
  ⟨effectiveLeast_of_noClassDescent M hNo,fun m _ δ hδ => tooLong_classSet M m δ hδ⟩

/-- Actual effective long-block conclusion, conditional only on
all-block WF and the given minimum/nonterminal facts. -/
theorem nonterminal_type_eq_of_noClassDescent {α : Type} [LinearOrder α]
    (M : Presentation α) (hNo : ¬ HasClassDescent M.code) (m : α)
    (hAll : ∀ a : α, (block a).IsWF) (hMin : ∀ x ∈ block m, m ≤ x)
    (hLater : (Later m).Nonempty) : blockType m (hAll m) = omegaCK :=
  nonterminal_type_eq_omegaCK M m hAll hMin hLater
    (effectiveLeast_of_noClassDescent M hNo) (tooLong_classSet M m)

/-- Plug in the EXACT checked plateau hypotheses: ordinary clip
smallness, both guarded least-point properties, and only the analytic
bound on the selected chain left as an input. -/
theorem class_isWF_of_selected_bound {α : Type} [LinearOrder α]
    (M : Presentation α) (hNo : ¬ HasClassDescent M.code) (b : α)
    (hCommon : ∀ x : ℕ → α, AFHarrisonPlateauRanks.SelectedChain b x →
      ∀ hwf : ∀ n, (Icc (x n) b).IsWF,
        ∃ β < omegaCK, ∀ n, AFHarrisonPlateauRanks.closedRank (x n) b (hwf n) ≤ β) :
    (block b).IsWF := by
  have hLeast := effectiveLeast_of_noClassDescent M hNo
  exact AFHarrisonPlateauRanks.interval_class_isWF_of_selected_rank_bound b omegaCK
    (fun y h => wf_interval_type_lt_omegaCK M y b h)
    (fun a δ hδ hN => hLeast _ (plateau_strict_guard M a b δ hδ) hN)
    (fun δ hδ hN => hLeast _ (plateau_nonstrict_guard M b δ hδ) hN)
    hCommon

end AFHarrisonReserveInputs

#print axioms AFHarrisonReserveInputs.exists_least_accepted
#print axioms AFHarrisonReserveInputs.exists_least_point
#print axioms AFHarrisonReserveInputs.bounded_left_classSet
#print axioms AFHarrisonReserveInputs.plateau_strict_guard
#print axioms AFHarrisonReserveInputs.plateau_nonstrict_guard
#print axioms AFHarrisonReserveInputs.wf_interval_type_lt_omegaCK
#print axioms AFHarrisonReserveInputs.block_effective_inputs
#print axioms AFHarrisonReserveInputs.nonterminal_type_eq_of_noClassDescent

#print axioms AFHarrisonReserveInputs.class_isWF_of_selected_bound
