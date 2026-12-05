import AFHarrisonPlateauWitnessSemantics
import AFHarrisonPlateauBindings
import AFHarrisonReserveInputs
import AFVerifierKBBound

/-! The selected endpoint itself indexes the computable family. This
specialization of the checked general KB bound therefore needs no
universal interpreting machine, code specialization, or fuel tracks. -/

open Set
open scoped Ordinal

namespace AFHarrisonPlateauWitness

open AFAnalyticBoundTree AFHarrisonPlateauRanks AFHarrisonBlockLength
open AFReserveJumpHierarchy

def clipChecks (P : OrderCode) (b : ℕ) : Checks :=
  ⟨verify P b, fun e q _ => inClip P b e q, fun _ a c _ => P.before a c⟩

variable {L : Type} [LinearOrder L]

private theorem point_cmp (M : Presentation L) (a b : L) :
    M.code.before (M.names a).val (M.names b).val = true ↔ a < b :=
  ⟨fun h => M.names.map_rel_iff.mp ⟨(M.names a).property, (M.names b).property, h⟩,
    fun h => (M.names.map_rel_iff.mpr h).2.2⟩

private theorem clip_point (M : Presentation L) (a b q : L) :
    inClip M.code (M.names b).val (M.names a).val (M.names q).val = true ↔ q ∈ Icc a b := by
  simp only [inClip, Bool.and_eq_true, (M.names q).property, true_and, Bool.not_eq_true', mem_Icc]
  exact and_congr (Bool.eq_false_iff.trans ((not_congr (point_cmp M _ _)).trans not_lt))
    (Bool.eq_false_iff.trans ((not_congr (point_cmp M _ _)).trans not_lt))

private def clipName (M : Presentation L) (a b : L)
    (q : Point (clipChecks M.code (M.names b).val) (M.names a).val) :
    AFChurchKleene.Point M.code :=
  ⟨q.val, by
    obtain ⟨_, hh⟩ := q.property
    change inClip M.code (M.names b).val (M.names a).val q.val = true at hh
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hh).1).1⟩

private theorem point_ext {C : Checks} {e : ℕ} {a b : Point C e} (h : a.val = b.val) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

private def clipRelIso (M : Presentation L) (a b : L) :
    ((· < ·) : Icc a b → Icc a b → Prop) ≃r
      DescLT (clipChecks M.code (M.names b).val) (M.names a).val where
  toEquiv := {
    toFun q := ⟨(M.names q.val).val, ⟨0, (clip_point M a b q.val).mpr q.property⟩⟩
    invFun q := ⟨M.names.symm (clipName M a b q), by
      apply (clip_point M a b _).mp
      rw [M.names.apply_symm_apply]
      exact q.property.choose_spec⟩
    left_inv q := by
      apply Subtype.ext
      exact M.names.symm_apply_apply q.val
    right_inv q := by
      apply point_ext
      exact congrArg Subtype.val (M.names.apply_symm_apply (clipName M a b q)) }
  map_rel_iff' := by
    intro p q
    constructor
    · rintro ⟨_, h⟩
      exact (point_cmp M _ _).mp h
    · intro h
      exact ⟨0, (point_cmp M _ _).mpr h⟩

private theorem wordPrefix_eq (w : ℕ → ℕ) (n : ℕ) :
    AFKleeneBrouwer.wordPrefix w n = AFAnalyticPrefix.initial w n := rfl

/-- Conditional only on effectivity of the displayed finite verifier plus its
two ordinary comparison routines. The semantic equality with the selected
chain comes from the exact two-direction tape theorem. -/
theorem selected_endpoint_common_bound (M : Presentation L) (b : L)
    (hc : ComputableChecks (clipChecks M.code (M.names b).val))
    (x : ℕ → L) (hx : SelectedChain b x) (hwf : ∀ n, (Icc (x n) b).IsWF) :
    ∃ β < AFChurchKleene.omegaCK, ∀ n, closedRank (x n) b (hwf n) ≤ β := by
  let C := clipChecks M.code (M.names b).val
  have hpre (e : ℕ) (s t : List ℕ) := verify_prefixClosed M.code (M.names b).val e s t
  have hCorrect (e : ℕ) (w : ℕ → ℕ) (hV : Witness C e w) :
      WellFounded (DescLT C e) := by
    have hW : ∀ n, verify M.code (M.names b).val e (AFAnalyticPrefix.initial w n) = true := by
      intro n
      rw [← wordPrefix_eq]
      exact hV n
    obtain ⟨y, hy, n, hn⟩ := (verify_iff_selected_endpoint M.names b e).mp ⟨w,hW⟩
    have hxy := selectedChain_eq_of_wf hx hy hwf
    subst y
    change (M.names (x n)).val = e at hn
    subst e
    let : WellFoundedLT (Icc (x n) b) := hwf n
    exact (clipRelIso M (x n) b).symm.toRelEmbedding.wellFounded'
  obtain ⟨β, hβ, hbounded⟩ := AFVerifierKBBound.common_bound C hpre hCorrect hc
  refine ⟨β, hβ, ?_⟩
  intro n
  let a := x n
  let e := (M.names a).val
  let F : ((· < ·) : Icc a b → Icc a b → Prop) ≃r DescLT C e := clipRelIso M a b
  let : WellFoundedLT (Icc a b) := hwf n
  let : LinearOrder (Point C e) := LinearOrder.lift' F.symm F.symm.injective
  let : WellFoundedLT (Point C e) := wellFounded_lt.onFun (f := F.symm)
  have hcert (p q : Point C e) (h : p < q) : DescLT C e p q :=
    F.symm.map_rel_iff.mp h
  let R : ((· < ·) : Icc a b → Icc a b → Prop) ≃r ((· < ·) : Point C e → Point C e → Prop) :=
    ⟨F.toEquiv, fun {p q} => by
      change F.symm (F p) < F.symm (F q) ↔ p < q
      rw [F.symm_apply_apply, F.symm_apply_apply]⟩
  obtain ⟨w, hW⟩ := (verify_iff_selected_endpoint M.names b e).mpr ⟨x, hx, n, rfl⟩
  have hV : Witness C e w := fun i => by
    change verify M.code (M.names b).val e (AFKleeneBrouwer.wordPrefix w i) = true
    rw [wordPrefix_eq]
    exact hW i
  exact (R.ordinalType_congr.trans_le (hbounded e hcert w hV).le)

theorem all_blocks_wf_of_prefix_effective (M : Presentation L)
    (hNo : ¬ AFReserveLeast.HasClassDescent M.code)
    (hc : ∀ b : L, ComputableChecks (clipChecks M.code (M.names b).val)) :
    ∀ b : L, (AFHarrisonIntervalCore.block b).IsWF :=
  fun b => AFHarrisonReserveInputs.class_isWF_of_selected_bound M hNo b
    (selected_endpoint_common_bound M b (hc b))

#print axioms selected_endpoint_common_bound
#print axioms all_blocks_wf_of_prefix_effective

end AFHarrisonPlateauWitness
