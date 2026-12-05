import AFReserveLeast
import AFHarrisonBoundTest

/-! The checked endpoint bit is actually selected in an indexed reserve
witness. This realizes both polarities of each fixed computable bound,
without any identification of the reserve class with Δ¹₁. -/
namespace AFReserveBoundedIntervals

open AFReserveJumpHierarchy AFKBQueryComputability AFRelativeJump
open AFReservedHierarchyClosure AFChurchKleene AFHarrisonBlockLength
open AFReservedPhaseIssued AFReservedPhaseLayout AFReservedHierarchyIndexed
open AFHarrisonBoundTest

abbrev Tape := AFReserveJumpHierarchy.Tape

def maskNeg (U : Tape) (g : ℕ → Bool) (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  cond (g n) (AFReserveLeast.memberBit (U (q n))) 0

def maskFinish (w : ℕ) : ℕ :=
  cond (w.unpair.1 == 1) (AFReserveLeast.memberBit w.unpair.2) 0

private theorem maskFinish_comp : Computable maskFinish :=
  Computable.cond ((Primrec₂.to_comp Primrec.beq).comp
    (Computable.fst.comp Computable.unpair) (Computable.const 1))
    (AFReserveLeast.memberBit_comp.comp (Computable.snd.comp Computable.unpair))
    (Computable.const 0)

theorem maskNeg_one (U : Tape) (g : ℕ → Bool) (q : ℕ → ℕ) (n : ℕ) :
    maskNeg U g q n = 1 ↔ g n = true ∧ U (q n) ≠ 1 := by
  cases hg : g n <;> by_cases h : U (q n) = 1 <;>
    simp [maskNeg,AFReserveLeast.memberBit,hg,h]

theorem maskNeg_relative (U : Tape) (g : ℕ → Bool) (q : ℕ → ℕ)
    (hg : Computable g) (hq : Computable q) :
    ComputableIn {asOracle U} (maskNeg U g q) := by
  let flag (n : ℕ) : ℕ := cond (g n) 1 0
  have hFlag : Computable flag := Computable.cond hg (Computable.const 1) (Computable.const 0)
  have hm := AFReserveLeast.total_comp (f := maskFinish)
    (g := fun n => Nat.pair (flag n) (U (q n)))
    (AFReserveLeast.ordinary maskFinish_comp)
    (AFReserveLeast.total_pair (AFReserveLeast.ordinary hFlag) (AFReserveLeast.tape_query U hq))
  change RecursiveIn {asOracle U} (asOracle (maskNeg U g q))
  apply RecursiveIn.iff_nat.mpr
  apply hm.of_eq
  intro n
  cases h : g n <;> simp [maskFinish,maskNeg,flag,Nat.unpair_pair,h]

theorem classSet_compl {α : Type} [LinearOrder α] (M : Presentation α) {A : Set α}
    (hA : AFReserveLeast.ClassSet M A) : AFReserveLeast.ClassSet M Aᶜ := by
  obtain ⟨D,⟨w⟩,_,hD⟩ := hA
  let E := maskNeg D M.code.accepts id
  have hE : ComputableIn {asOracle D} E := maskNeg_relative D M.code.accepts id M.accepts Computable.id
  refine ⟨E,⟨w.lower hE⟩,fun n hn => ((maskNeg_one _ _ _ n).mp hn).1,fun a => ?_⟩
  change maskNeg D M.code.accepts id (M.names a).val = 1 ↔ a ∉ A
  rw [maskNeg_one,(M.names a).property]
  simp only [true_and,id_eq,ne_eq,hD a]

private theorem sameQuery_primrec (p c t : ℕ) :
    Primrec (fun n => AFRemovalPhaseZero.bitIndex p c t n n) :=
  Primrec₂.natPair.comp (Primrec.const p)
    (Primrec₂.natPair.comp (Primrec.const c) (Primrec₂.natPair.comp (Primrec.const t)
      (Primrec₂.natPair.comp Primrec.id Primrec.id)))

private theorem clipFamily_domain {α : Type} [LinearOrder α] (M : Presentation α) (m : α) :
    Computable₂ (fun x z => (clipCode M.code (M.names m).val x).accepts z) := by
  let m0 := (M.names m).val
  have hg : Computable (fun p : ℕ × ℕ => ((m0,p.1),p.2)) :=
    ((Computable.const m0).pair Computable.fst).pair Computable.snd
  exact Computable.comp
    (f := fun v : (ℕ × ℕ) × ℕ => (clipCode M.code v.1.1 v.1.2).accepts v.2)
    (g := fun p : ℕ × ℕ => ((m0,p.1),p.2))
    (clipCode_domain_computable M.code M.accepts M.before) hg

private theorem clipFamily_before {α : Type} [LinearOrder α] (M : Presentation α) (m : α) :
    AFRemovalPhaseOne.BeforeComputable (fun x => clipCode M.code (M.names m).val x) := by
  exact Computable.comp
    (f := fun w : ℕ × ℕ => M.code.before w.1 w.2)
    (g := fun v : (ℕ × ℕ) × ℕ => (v.1.2,v.2))
    M.before ((Computable.snd.comp Computable.fst).pair Computable.snd)

private def clipEquiv {α : Type} [LinearOrder α] (M : Presentation α) (m x : α) :
    ((· < ·) : Set.Icc m x → Set.Icc m x → Prop) ≃r
      PointLT (clipCode M.code (M.names m).val (M.names x).val) :=
  restrictRelIso M (Set.Icc m x) (closedTest M m x) (closedTest_exact M m x)

/-- One actual reserve-class tape decides TooLong uniformly in the
endpoint, for a fixed lower endpoint and any fixed computable bound. -/
theorem tooLong_classSet {α : Type} [LinearOrder α] (M : Presentation α) (m : α)
    (δ : Ordinal.{0}) (hδ : δ < omegaCK) :
    AFReserveLeast.ClassSet M (TooLong m δ) := by
  obtain ⟨S,hS⟩ := (lt_omegaCK_iff δ).mp hδ
  let B := fun x => clipCode M.code (M.names m).val x
  obtain ⟨i,H,hi,hH,_⟩ := issued_hierarchy_exists S.code 2
    S.accepts_computable S.before_computable S.strictLinear S.wf
  obtain ⟨K0⟩ := AFRemovalPhaseZero.inputs_exist S.code phase1
    S.accepts_computable S.before_computable phase1_primrec.to_comp
  obtain ⟨K1⟩ := AFRemovalPhaseOne.inputs_exist B phase0
    (clipFamily_domain M m) (clipFamily_before M m) phase0_primrec.to_comp
  obtain ⟨KT⟩ := AFRemovalPhaseOne.terminal_inputs_exist S.code phase1
    S.accepts_computable phase1_primrec.to_comp
  let c := AFRemovalPhaseOne.templatePair K0 K1
  let q := fun n => AFRemovalPhaseZero.phaseZeroIndex KT c 0 n n
  let U := rowsOf H (terminal 2)
  have hq : Computable q := (sameQuery_primrec _ c 0).to_comp
  let g := fun n => M.code.accepts n && rayTest M m n
  have hg : Computable g :=
    (Primrec₂.to_comp Primrec.and).comp M.accepts (rayTest_computable M m)
  let D := maskNeg U g q
  obtain ⟨w⟩ := hi.terminal_inClass hH
  have hL : AFRemovalPhaseOne.Layout S.code (layout S.code 2) base phase0 phase1 :=
    ⟨fun _ hn => phase0_valid S.code hn,fun _ hn => phase1_valid S.code hn,
      fun n _ => own_before S.code n,fun _ _ h => earlier_before S.code h⟩
  obtain ⟨ht,hBase⟩ := terminal_valid S.code 2
  refine ⟨D,⟨w.lower (maskNeg_relative U g q hg hq)⟩,fun n hn => ?_,fun x => ?_⟩
  · exact ((Bool.and_eq_true _ _).mp ((maskNeg_one _ _ _ n).mp hn).1).1
  · change maskNeg U g q (M.names x).val = 1 ↔ m ≤ x ∧ ¬ BoundedInterval m x δ
    rw [maskNeg_one]
    have hgx : g (M.names x).val = true ↔ m ≤ x := by
      simp only [g,(M.names x).property,Bool.true_and]
      exact rayTest_exact M m x
    rw [hgx]
    apply and_congr_right
    intro hmx
    have he : U (q (M.names x).val) = 1 ↔ BoundedInterval m x δ := by
      rw [← hS]
      exact AFRemovalPhaseOne.terminal_closed_bound S K0 K1 KT (hi.on_layout hH)
        hL (terminal 2) (M.names x).val ht hBase
        (fun u hu => phase1_before_terminal S.code hu) hmx (clipEquiv M m x)
    exact not_congr he

private theorem bounded_of_reverse {α : Type} [LinearOrder α] {m x : α}
    (h : x < m) (δ : Ordinal.{0}) : BoundedInterval m x δ := by
  have hEmpty : IsEmpty (Set.Icc m x) := ⟨fun y => h.not_ge (y.property.1.trans y.property.2)⟩
  exact ⟨{
    toEmbedding := {
      toFun := fun a => (hEmpty.false a).elim
      inj' := fun a _ _ => (hEmpty.false a).elim }
    map_rel_iff' := fun {a} => (hEmpty.false a).elim }⟩

/-- The exact positive closed-interval comparison is also admitted,
including its vacuous truth when the right endpoint precedes the left. -/
theorem boundedInterval_classSet {α : Type} [LinearOrder α] (M : Presentation α) (m : α)
    (δ : Ordinal.{0}) (hδ : δ < omegaCK) :
    AFReserveLeast.ClassSet M {x | BoundedInterval m x δ} := by
  have h := classSet_compl M (tooLong_classSet M m δ hδ)
  have hEq : (TooLong m δ)ᶜ = {x | BoundedInterval m x δ} := by
    ext x
    change ¬ (m ≤ x ∧ ¬ BoundedInterval m x δ) ↔ BoundedInterval m x δ
    classical
    by_cases hx : m ≤ x
    · simp [hx]
    · simp [hx,bounded_of_reverse (lt_of_not_ge hx) δ]
  rwa [hEq] at h

end AFReserveBoundedIntervals

#print axioms AFReserveBoundedIntervals.maskNeg_relative
#print axioms AFReserveBoundedIntervals.classSet_compl
#print axioms AFReserveBoundedIntervals.tooLong_classSet
#print axioms AFReserveBoundedIntervals.boundedInterval_classSet
