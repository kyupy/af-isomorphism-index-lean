import AFHarrisonPlateauKBBound
import AFHarrisonPlateauEffectivity

/-! Actual well-foundedness of every Harrison convex class for the
ordinary effective presentation and the exact no-class-descent hypothesis. -/

open Set

namespace AFHarrisonPlateauWitness

open AFAnalyticBoundTree AFHarrisonPlateauRanks AFHarrisonBlockLength

theorem clipChecks_computable (P : AFReserveJumpHierarchy.OrderCode)
    (hd : Computable P.accepts) (hb : Computable₂ P.before) (b : ℕ) :
    ComputableChecks (clipChecks P b) where
  witness := computable_verify P hd hb b
  domain := by
    change Computable (fun p : ℕ × ℕ × ℕ => inClip P b p.1 p.2.1)
    let cAnd : Computable₂ (fun a c : Bool => a && c) := Primrec.and.to_comp
    let cNot := Primrec.not.to_comp
    exact cAnd.comp (cAnd.comp (hd.comp (Computable.fst.comp Computable.snd))
      (cNot.comp (hb.comp (Computable.fst.comp Computable.snd) Computable.fst)))
      (cNot.comp (hb.comp (Computable.const b) (Computable.fst.comp Computable.snd)))
  before := hb.comp (Computable.fst.comp Computable.snd)
    (Computable.fst.comp (Computable.snd.comp Computable.snd))

theorem selected_endpoint_common_bound_actual {L : Type} [LinearOrder L]
    (M : Presentation L) (b : L)
    (x : ℕ → L) (hx : SelectedChain b x) (hwf : ∀ n, (Icc (x n) b).IsWF) :
    ∃ β < AFChurchKleene.omegaCK, ∀ n, closedRank (x n) b (hwf n) ≤ β :=
  selected_endpoint_common_bound M b (clipChecks_computable M.code M.accepts M.before _) x hx hwf

theorem all_blocks_wf {L : Type} [LinearOrder L]
    (M : Presentation L) (hNo : ¬ AFReserveLeast.HasClassDescent M.code) :
    ∀ b : L, (AFHarrisonIntervalCore.block b).IsWF :=
  all_blocks_wf_of_prefix_effective M hNo
    (fun b => clipChecks_computable M.code M.accepts M.before (M.names b).val)

#print axioms selected_endpoint_common_bound_actual
#print axioms all_blocks_wf

end AFHarrisonPlateauWitness
