import NormalizedStageTraces
import SchedulerLimit

/-! Analytic lift of the exact scheduled Bratteli matrices, without
modifying or choosing any of the certified combinatorial stages. -/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace AFScheduledMatrix

noncomputable section
open AFSchedulerLimit AFStageExtension AFEffectiveBratteli AFBratteli
open AFAlgebraicLimit AFPrimeObstruction.FiniteStageExtraction
open AFContinuousGame.CanonicalRankGame AFFiniteMove
open AFFiniteConjugacy (matrixUnit)

variable {α : Type} [Preorder α] [DecidableLT α] [Encodable α]
  {p : ℕ → ℕ} (c : Chain α p)

abbrev Blocks (n : ℕ) := Fin (c.stage n).length
abbrev Size (n : ℕ) : Blocks c n → ℕ := dims (c.stage n)
abbrev Stages (n : ℕ) := Stage (Size c n)

def stagePoint (n : ℕ) (k : Blocks c n) : Fin (Size c n k) :=
  ⟨0, ((c.stageOK n).1 k).1⟩

/-- Block diagonal lift of each already certified scheduled multiplicity
matrix. Column coverage makes it an isometric embedding. -/
def step (n : ℕ) : Stages c n →⋆ₐ[ℂ] Stages c (n+1) :=
  AFBratteli.lift (c.linkOK n).1.1

theorem step_isometry (n : ℕ) : Isometry (step c n) :=
  NonUnitalStarAlgHom.isometry (step c n)
    (AFBratteli.lift_injective (c.linkOK n).1.1 (c.linkOK n).1.2.2.2)

theorem step_multiplicity (n : ℕ) :
    MatchesMultiplicity (step c n) (stagePoint c n) (c.next n) :=
  fun k l => AFBratteli.trace_rankOne_lift (c.linkOK n).1.1 k (stagePoint c n k) l

/-- Compose adjacent lifts, so their higher transitions are exactly coherent
as maps, not only equal on rank classes. -/
def go {i j : ℕ} (h : i ≤ j) : Stages c i →⋆ₐ[ℂ] Stages c j :=
  SeqColimit.go (step c) h

@[simp] theorem go_refl (i : ℕ) : go c (le_refl i) = StarAlgHom.id ℂ (Stages c i) := by
  rw [go, SeqColimit.go, Nat.leRecOn_self]

theorem go_succ {i j : ℕ} (h : i ≤ j) :
    go c (Nat.le_succ_of_le h) = (step c j).comp (go c h) := by
  rw [go, go, SeqColimit.go, SeqColimit.go, Nat.leRecOn_succ h]

theorem go_trans {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) :
    go c (h.trans g) = (go c g).comp (go c h) := by
  induction k, g using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show h.trans (Nat.le_succ_of_le hk) = Nat.le_succ_of_le (h.trans hk) from rfl,
      go_succ c (h.trans hk), go_succ c hk, ih, StarAlgHom.comp_assoc]

theorem go_isometry {i j : ℕ} (h : i ≤ j) : Isometry (go c h) := by
  induction j, h using Nat.le_induction with
  | base => rw [go_refl]; exact isometry_id
  | succ j hj ih =>
    rw [go_succ c hj]
    exact (step_isometry c j).comp ih

def isometricSequence : IsometricSequence (Stages c) where
  map h := go c h
  map_refl x := by rw [go_refl]; rfl
  map_trans h g x := (DFunLike.congr_fun (go_trans c h g) x).symm
  isometric h := go_isometry c h

theorem transition_succ {i j : ℕ} (h : i ≤ j) (v : Ranks c i) :
    transition c i (j+1) (Nat.le_succ_of_le h) v =
      AFRelationQueue.intMatrix (c.next j) *ᵥ transition c i j h v := by
  simp only [transition_apply]
  rw [composite_succ c i j h, Matrix.mulVec_mulVec]

theorem transition_nonneg {i j : ℕ} (h : i ≤ j) {v : Ranks c i} (hv : ∀ k, 0 ≤ v k) :
    ∀ k, 0 ≤ transition c i j h v k := by
  induction j, h using Nat.le_induction with
  | base => simpa only [transition_apply, composite_self, Matrix.one_mulVec] using hv
  | succ j hj ih =>
    intro k
    rw [transition_succ c hj]
    change 0 ≤ ∑ l, (c.next j k l : ℤ) * transition c i j hj v l
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (Int.natCast_nonneg _) (ih l))

theorem transition_dim {i j : ℕ} (h : i ≤ j) :
    transition c i j h (unitVector c i) = unitVector c j := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_apply, composite_self, Matrix.one_mulVec]
  | succ j hj ih =>
    rw [transition_succ c hj, ih]
    have hdim := (c.linkOK j).1.1
    change c.next j *ᵥ Size c j = Size c (j+1) at hdim
    funext k
    have h := congrFun hdim k
    change (∑ l, (c.next j k l : ℤ) * (Size c j l : ℤ)) = (Size c (j+1) k : ℤ)
    exact_mod_cast h

/-- The same all-pairs scheduler transitions as a canonical prime-lane
rank system. -/
def rankSystem : RankSystem (Blocks c) where
  dim := Size c
  move h := transition c _ _ h
  move_refl x := by rw [transition_apply, composite_self, Matrix.one_mulVec]
  move_trans h g x := by
    simp only [transition_apply]
    rw [Matrix.mulVec_mulVec, composite_trans c h g]
  move_nonneg := by
    intro i j h v hv
    exact transition_nonneg c h hv
  move_dim h := transition_dim c h

private theorem idRankColumn (i : ℕ) (k : Blocks c i) :
    castRank (B := Blocks c) (n := i)
      (fun l => actualMult (StarAlgHom.id ℂ (Stages c i)) (stagePoint c i) l k) = Pi.single k 1 := by
  have he : MatchesMultiplicity (StarAlgHom.id ℂ (Stages c i)) (stagePoint c i)
      (fun l k => if l = k then 1 else 0) := by
    intro a b
    change (matrixUnit (N := fun l => Fin (Size c i l)) a (stagePoint c i a)
      (stagePoint c i a) b).trace = ((if b = a then 1 else 0 : ℕ) : ℂ)
    by_cases hb : b = a
    · subst b
      simp [matrixUnit, Matrix.trace_single_eq_same]
    · simp [matrixUnit, hb]
  rw [actualMult_eq _ _ _ he]
  funext l
  by_cases hl : l = k <;> simp [castRank, hl]

/-- The actual all-pairs star maps implement the scheduler's canonical
rank transitions on every chosen rank-one generator. -/
theorem analytic_rank_law {i j : ℕ} (h : i ≤ j) (k : Blocks c i) :
    (rankSystem c).move h (Pi.single k 1) =
      castRank (fun l => actualMult ((isometricSequence c).map h) (stagePoint c i) l k) := by
  change transition c i j h (Pi.single k 1) =
    castRank (fun l => actualMult (go c h) (stagePoint c i) l k)
  induction j, h using Nat.le_induction with
  | base => rw [transition_apply, composite_self, Matrix.one_mulVec, go_refl, idRankColumn]
  | succ j hj ih =>
    rw [transition_succ c hj, ih, go_succ c hj]
    have hc := matchesMultiplicity_comp (go c hj) (step c j) (stagePoint c i)
      (stagePoint c j) _ _ (matches_actualMult (go c hj) (stagePoint c i)) (step_multiplicity c j)
    rw [actualMult_eq _ _ _ hc]
    funext l
    simp only [Matrix.mulVec, dotProduct, castRank, Matrix.mul_apply,
      AFRelationQueue.intMatrix, Matrix.map_apply]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun l _ => (Nat.cast_mul _ _).symm)

end
end AFScheduledMatrix

#print axioms AFScheduledMatrix.step_multiplicity
#print axioms AFScheduledMatrix.isometricSequence
#print axioms AFScheduledMatrix.rankSystem
#print axioms AFScheduledMatrix.analytic_rank_law
