import AFHarrisonPlateauClosure
import AFHarrisonBlockLength

/-! The two small bridges between exact plateau ranks and the ordinary
computable presentation. No global analyticity of a block is assumed. -/

open Set
open scoped Ordinal

namespace AFHarrisonPlateauRanks

theorem selectedChain_eq_of_wf {L : Type*} [LinearOrder L] {b : L} {x y : ℕ → L}
    (hx : SelectedChain b x) (hy : SelectedChain b y)
    (hwf : ∀ n, (Icc (x n) b).IsWF) :
    x = y := by
  funext n
  induction n with
  | zero => exact step_unique hx.1 hy.1 ⟨x 0, hx.1.1, hwf 0⟩
  | succ n ih =>
    have hy' : Step (x n) b (y (n + 1)) := ih ▸ hy.2 n
    exact step_unique (hx.2 n) hy' ⟨x (n + 1), (hx.2 n).1, hwf (n + 1)⟩

theorem closedRank_lt_omegaCK {L : Type} [LinearOrder L]
    (M : AFHarrisonBlockLength.Presentation L) (a b : L) (hw : (Icc a b).IsWF) :
    closedRank a b hw < AFChurchKleene.omegaCK := by
  open AFHarrisonBlockLength in
  let _ : WellFoundedLT (Icc a b) := hw
  let P := restrictWellOrder M (Icc a b) (closedTest M a b) (closedTest_computable M a b)
    (closedTest_exact M a b) hw
  let _ : IsWellOrder (AFChurchKleene.Point (restrictCode M (closedTest M a b)))
      (AFChurchKleene.PointLT (restrictCode M (closedTest M a b))) :=
    AFChurchKleene.pointIsWellOrder P
  have heq : closedRank a b hw = AFChurchKleene.orderType P :=
    (restrictRelIso M (Icc a b) (closedTest M a b) (closedTest_exact M a b)).ordinalType_congr
  exact heq ▸ AFChurchKleene.orderType_lt_omegaCK P

#print axioms selectedChain_eq_of_wf
#print axioms closedRank_lt_omegaCK

end AFHarrisonPlateauRanks
