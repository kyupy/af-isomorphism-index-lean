import RelationQueue
import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Conditional identification of the canonical additive direct limit of a rank chain. -/
namespace AFSchedulerLimit

open Matrix AFEffectiveScaled AFEffectiveBratteli AFStageExtension
open scoped BigOperators

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α]

structure Chain (p : ℕ → ℕ) where
  stage : ℕ → StageCode
  next : ∀ i, Mult (stage (i+1)).length (stage i).length
  stageOK : ∀ i, StageOK α p (stage i)
  linkOK : ∀ i, LinkOK α p (stage i) (stage (i+1)) (next i)

abbrev RankVec (s : StageCode) := Fin s.length → ℤ

variable {α} {p : ℕ → ℕ} (c : Chain α p)

abbrev Ranks (i : ℕ) := RankVec (c.stage i)

def composite (i j : ℕ) (h : i ≤ j) :
    Matrix (Fin (c.stage j).length) (Fin (c.stage i).length) ℤ :=
  Nat.leRecOn h
    (fun {k} m ↦ AFRelationQueue.intMatrix (c.next k) * m)
    1

@[simp] theorem composite_self (i : ℕ) : composite c i i le_rfl = 1 :=
  Nat.leRecOn_self _

theorem composite_succ (i j : ℕ) (h : i ≤ j) :
    composite c i (j+1) (Nat.le_succ_of_le h) =
      AFRelationQueue.intMatrix (c.next j) * composite c i j h :=
  Nat.leRecOn_succ h 1

theorem composite_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    composite c i k (hij.trans hjk) = composite c j k hjk * composite c i j hij := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [composite_succ c i k (hij.trans hjk), composite_succ c j k hjk, ih, Matrix.mul_assoc]

def transition (i j : ℕ) (h : i ≤ j) : Ranks c i →+ Ranks c j :=
  (composite c i j h).mulVecLin.toAddMonoidHom

theorem transition_apply (i j : ℕ) (h : i ≤ j) (x : Ranks c i) :
    transition c i j h x = composite c i j h *ᵥ x := rfl

instance : DirectedSystem (Ranks c) (fun i j h ↦ transition c i j h) where
  map_self := by
    intro i x
    rw [transition_apply, composite_self, Matrix.one_mulVec]
  map_map := by
    intro k j i hij hjk x
    simp only [transition_apply]
    rw [composite_trans c hij hjk, Matrix.mulVec_mulVec]

noncomputable def evaluate (i : ℕ) : Ranks c i →+ Model α p where
  toFun x := ∑ j, x j • value α p (names (c.stage i) j)
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul, Finset.sum_add_distrib]

theorem evaluate_at (i : ℕ) (x : Ranks c i) :
    evaluate c i x = ∑ j, x j • value α p (names (c.stage i) j) := rfl

theorem evaluate_next (i : ℕ) (x : Ranks c i) :
    evaluate c (i+1) (AFRelationQueue.intMatrix (c.next i) *ᵥ x) = evaluate c i x := by
  let g := fun j ↦ value α p (names (c.stage (i+1)) j)
  change (∑ j, (∑ k, (c.next i j k : ℤ) * x k) • g j) = evaluate c i x
  have hl := (c.linkOK i).2
  simp only [evaluate_at]
  calc
    _ = ∑ j, ∑ k, x k • (c.next i j k • g j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm, mul_zsmul, natCast_zsmul]
    _ = ∑ k, x k • (∑ j, c.next i j k • g j) := by
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      exact hl k

theorem evaluate_transition (i j : ℕ) (h : i ≤ j) (x : Ranks c i) :
    evaluate c j (transition c i j h x) = evaluate c i x := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_apply, composite_self, Matrix.one_mulVec]
  | succ j hj ih =>
    rw [transition_apply, composite_succ, ← Matrix.mulVec_mulVec, evaluate_next]
    exact ih

abbrev Limit := AddCommGroup.DirectLimit (Ranks c) (transition c)

/-- Mathlib's actual colimit injection of a rank vector. -/
noncomputable def of (i : ℕ) : Ranks c i →+ Limit c := AddCommGroup.DirectLimit.of _ _ i

noncomputable def evalLimit : Limit c →+ Model α p :=
  AddCommGroup.DirectLimit.lift _ _ _ (evaluate c) (evaluate_transition c)

@[simp] theorem evalLimit_of (i : ℕ) (x : Ranks c i) :
    evalLimit c (of c i x) = evaluate c i x :=
  AddCommGroup.DirectLimit.lift_of _ _ _ i x

def KillsKernel : Prop :=
  ∀ (i : ℕ) (x : Ranks c i), evaluate c i x = 0 → ∃ (j : ℕ) (h : i ≤ j), transition c i j h x = 0

def CoversSigned : Prop := ∀ y : Model α p, ∃ (i : ℕ) (x : Ranks c i), evaluate c i x = y

/-- Separate hypothesis; expressing positives using signed generators alone is
not sufficient to reflect the positive cone. -/
def CoversPositive : Prop :=
  ∀ y : Model α p, AFTraceKernel.Pos y → ∃ (i : ℕ) (x : Ranks c i),
    (∀ j, 0 ≤ x j) ∧ evaluate c i x = y

theorem evalLimit_injective (h : KillsKernel c) : Function.Injective (evalLimit c) := by
  have hz (z : Limit c) : evalLimit c z = 0 → z = 0 := by
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      change evalLimit c (of c i x) = 0 → of c i x = 0
      rw [evalLimit_of]
      intro hx
      obtain ⟨j, hij, hj⟩ := h i x hx
      show AddCommGroup.DirectLimit.of _ (transition c) i x = 0
      rw [← AddCommGroup.DirectLimit.of_f hij x, hj, map_zero]
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, hxy, sub_self]

theorem evalLimit_surjective (h : CoversSigned c) : Function.Surjective (evalLimit c) := by
  intro y
  obtain ⟨i,x,hx⟩ := h y
  exact ⟨of c i x, (evalLimit_of c i x).trans hx⟩

/-- This is an actual additive equivalence out of Mathlib's quotient. -/
noncomputable def additiveIso (hk : KillsKernel c) (hs : CoversSigned c) : Limit c ≃+ Model α p :=
  AddEquiv.ofBijective (evalLimit c) ⟨evalLimit_injective c hk, evalLimit_surjective c hs⟩

def unitVector (i : ℕ) : Ranks c i := fun j ↦ (dims (c.stage i) j : ℤ)
noncomputable def limitUnit : Limit c := of c 0 (unitVector c 0)

theorem evaluate_unit (i : ℕ) : evaluate c i (unitVector c i) = AFTraceKernel.unit := by
  simpa only [evaluate_at, unitVector, natCast_zsmul] using (c.stageOK i).2

theorem additiveIso_unit (hk : KillsKernel c) (hs : CoversSigned c) :
    additiveIso c hk hs (limitUnit c) = AFTraceKernel.unit := by
  exact (evalLimit_of c _ _).trans (evaluate_unit c _)

theorem of_unit (hk : KillsKernel c) (i : ℕ) : of c i (unitVector c i) = limitUnit c := by
  apply evalLimit_injective c hk
  simp only [limitUnit, evalLimit_of, evaluate_unit]

def Positive (z : Limit c) : Prop :=
  ∃ (i : ℕ) (x : Ranks c i), (∀ j, 0 ≤ x j) ∧ of c i x = z

def Le (x y : Limit c) : Prop := Positive c (y-x)

def Scale (z : Limit c) : Prop := Le c 0 z ∧ Le c z (limitUnit c)

theorem evaluate_nonnegative (i : ℕ) (x : Ranks c i) (hx : ∀ j, 0 ≤ x j) :
    AFTraceKernel.Pos (evaluate c i x) := by
  by_cases h : x = 0
  · rw [h, map_zero]
    exact AFTraceKernel.le_refl _
  · have hex : ∃ j, x j ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨j,hj⟩ := hex
    apply (AFTraceKernel.cone _).2
    right
    simp only [evaluate_at, map_sum, map_zsmul, zsmul_eq_mul]
    have terms (k) : 0 ≤ (x k : ℚ) * AFTraceKernel.traceQ (value α p (names (c.stage i) k)) :=
      mul_nonneg (by exact_mod_cast hx k) ((c.stageOK i).1 k).2.le
    have hpos : (0 : ℚ) < x j := by exact_mod_cast lt_of_le_of_ne (hx j) hj.symm
    exact (mul_pos hpos ((c.stageOK i).1 j).2).trans_le
      (Finset.single_le_sum (fun k _ ↦ terms k) (Finset.mem_univ j))

theorem cone_forward (z : Limit c) (h : Positive c z) : AFTraceKernel.Pos (evalLimit c z) := by
  obtain ⟨i,x,hx,rfl⟩ := h
  rw [evalLimit_of]
  exact evaluate_nonnegative c i x hx

theorem cone_iff (hk : KillsKernel c) (hp : CoversPositive c) (z : Limit c) :
    Positive c z ↔ AFTraceKernel.Pos (evalLimit c z) := by
  refine ⟨cone_forward c z, fun h ↦ ?_⟩
  obtain ⟨i,x,hx,he⟩ := hp _ h
  exact ⟨i,x,hx,evalLimit_injective c hk ((evalLimit_of c i x).trans he)⟩

theorem order_iff (hk : KillsKernel c) (hp : CoversPositive c) (x y : Limit c) :
    Le c x y ↔ AFTraceKernel.Le (evalLimit c x) (evalLimit c y) := by
  rw [Le, cone_iff c hk hp, map_sub, AFTraceKernel.cone, AFTraceKernel.Le,
    sub_eq_zero, map_sub, sub_pos, eq_comm]

theorem scale_iff (hk : KillsKernel c) (hp : CoversPositive c) (z : Limit c) :
    Scale c z ↔ AFTraceKernel.Le 0 (evalLimit c z) ∧
      AFTraceKernel.Le (evalLimit c z) AFTraceKernel.unit := by
  simp only [Scale, order_iff c hk hp, map_zero, limitUnit, evalLimit_of, evaluate_unit]

section Scheduled
open AFStageScheduler
open AFRelationQueue hiding run
variable [DecidableEq α]
variable {rq : Requests} {rel : Relations}

def scheduled (h : Available α p rq rel) (s : State α p rq) : Chain α p where
  stage i := (AFRelationQueue.run α h s i).stage
  next i := (selected α h (AFRelationQueue.run α h s i)).val.matrix
  stageOK i := path_stageOK α (AFRelationQueue.run α h s i).path
  linkOK i := (selected α h (AFRelationQueue.run α h s i)).property.1.2.2.2

/-- Occurrences are distinguished by their chain indices. This specific
composite is in the exact ledger, even if a stage code occurs repeatedly. -/
theorem scheduled_composite_mem (h : Available α p rq rel) (s : State α p rq)
    (i j : ℕ) (hij : i ≤ j) :
    (⟨(scheduled h s).stage i, composite (scheduled h s) i j hij⟩ :
      Origin ((scheduled h s).stage j)) ∈ ledger α (AFRelationQueue.run α h s j).path := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [composite_self]
    exact ledger_identity α (AFRelationQueue.run α h s i).path
  | succ j hij ih =>
    rw [composite_succ]
    let a := AFRelationQueue.run α h s j
    let f := selected α h a
    exact ledger_push α a.path f.val f.property.1 _ ih

theorem scheduled_kills (h : Available α p rq allVectors) (s : State α p rq) :
    KillsKernel (scheduled h s) := by
  intro i x hx
  obtain ⟨k,hk⟩ := allVectors_surjective ((scheduled h s).stage i) x
  let j := max i k
  have hij : i ≤ j := le_max_left _ _
  let a := AFRelationQueue.run α h s j
  let f := selected α h a
  let o : Origin a.stage := ⟨(scheduled h s).stage i, composite (scheduled h s) i j hij⟩
  have ho : o ∈ ledger α a.path := scheduled_composite_mem h s i j hij
  have hcap : k < a.done+1 := by
    change k < (AFRelationQueue.run α h s j).done+1
    rw [AFRelationQueue.run_done]
    have : k ≤ j := le_max_right _ _
    omega
  have hz : AmbientZero α p o.stage (allVectors o.stage k) := by
    change AmbientZero α p ((scheduled h s).stage i) (allVectors ((scheduled h s).stage i) k)
    rw [hk]
    exact hx
  have hf := f.property.2 o ho k hcap hz
  refine ⟨j+1, Nat.le_succ_of_le hij, ?_⟩
  rw [transition_apply, composite_succ _ i j hij]
  change (push f.val.matrix o).matrix *ᵥ x = 0
  rw [hk] at hf
  exact hf

omit [DecidableEq α] in
theorem evaluate_parts (i : ℕ) (a b : Fin (c.stage i).length → ℕ) :
    evaluate c i (fun j ↦ (a j : ℤ) - (b j : ℤ)) =
      (∑ j, a j • value α p (names (c.stage i) j)) -
        (∑ j, b j • value α p (names (c.stage i) j)) := by
  simp only [evaluate_at, sub_eq_add_neg, add_zsmul, neg_zsmul, natCast_zsmul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

theorem scheduled_signed (h : Available α p rq rel) (s : State α p rq)
    (hr : ∀ y : Model α p, ∃ i, value α p (rq i).2 = y) : CoversSigned (scheduled h s) := by
  intro y
  obtain ⟨i,hi⟩ := hr y
  have hs : i < s.done+(i+1) := by omega
  obtain ⟨a,b,_,hab⟩ := run_request α h s (i+1) i hs
  exact ⟨i+1, fun j ↦ (a j : ℤ) - (b j : ℤ), (evaluate_parts (scheduled h s) (i+1) a b).trans (hab.trans hi)⟩

theorem scheduled_positive (h : Available α p rq rel) (s : State α p rq)
    (hr : ∀ y : Model α p, AFTraceKernel.Pos y → ∃ i, (rq i).1 = true ∧ value α p (rq i).2 = y) :
    CoversPositive (scheduled h s) := by
  intro y hy
  obtain ⟨i, hpos, hi⟩ := hr y hy
  have hs : i < s.done+(i+1) := by omega
  obtain ⟨a,b,hb,hab⟩ := run_request α h s (i+1) i hs
  refine ⟨i+1, fun j ↦ (a j : ℤ) - (b j : ℤ), ?_, (evaluate_parts (scheduled h s) (i+1) a b).trans (hab.trans hi)⟩
  intro j
  simp [hb hpos j]

/-- The specific scheduler's rank quotient, conditional on joint witnesses and
signed coverage by the request stream. -/
noncomputable def scheduledIso (h : Available α p rq allVectors) (s : State α p rq)
    (hr : ∀ y : Model α p, ∃ i, value α p (rq i).2 = y) :
    Limit (scheduled h s) ≃+ Model α p :=
  additiveIso _ (scheduled_kills h s) (scheduled_signed h s hr)

/-- All natural word names are requested; actual positive names demand a
nonnegative representation, and the remaining names allow signed coverage. -/
def allRequests (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] [DecidableEq α]
    (p : ℕ → ℕ) : Requests :=
  fun n ↦ (isPositive α p n, n)

theorem allRequests_signed (p : ℕ → ℕ) (y : Model α p) :
    ∃ i, value α p (allRequests α p i).2 = y := value_surjective α p y

theorem allRequests_positive (p : ℕ → ℕ) (y : Model α p) (hy : AFTraceKernel.Pos y) :
    ∃ i, (allRequests α p i).1 = true ∧ value α p (allRequests α p i).2 = y := by
  obtain ⟨i, hi⟩ := value_surjective α p y
  refine ⟨i, (isPositive_correct α p i).mpr ?_, hi⟩
  rwa [hi]

/-- With the canonical two streams, the sole remaining existence input is
the exact joint stage-witness callback (and a supplied validated start). -/
noncomputable def canonicalIso
    (h : Available α p (allRequests α p) allVectors)
    (s : State α p (allRequests α p)) : Limit (scheduled h s) ≃+ Model α p :=
  scheduledIso h s (allRequests_signed p)

theorem canonicalIso_unit
    (h : Available α p (allRequests α p) allVectors) (s : State α p (allRequests α p)) :
    canonicalIso h s (limitUnit (scheduled h s)) = AFTraceKernel.unit :=
  additiveIso_unit _ (scheduled_kills h s) (scheduled_signed h s (allRequests_signed p))

theorem canonicalIso_order
    (h : Available α p (allRequests α p) allVectors) (s : State α p (allRequests α p))
    (x y : Limit (scheduled h s)) :
    Le (scheduled h s) x y ↔ AFTraceKernel.Le (canonicalIso h s x) (canonicalIso h s y) :=
  order_iff _ (scheduled_kills h s) (scheduled_positive h s (allRequests_positive p)) x y

theorem canonicalIso_scale
    (h : Available α p (allRequests α p) allVectors) (s : State α p (allRequests α p))
    (x : Limit (scheduled h s)) :
    Scale (scheduled h s) x ↔ AFTraceKernel.Le 0 (canonicalIso h s x) ∧
      AFTraceKernel.Le (canonicalIso h s x) AFTraceKernel.unit :=
  scale_iff _ (scheduled_kills h s) (scheduled_positive h s (allRequests_positive p)) x

end Scheduled

#print axioms composite_trans
#print axioms evaluate_transition
#print axioms evalLimit_injective
#print axioms evalLimit_surjective
#print axioms additiveIso
#print axioms additiveIso_unit
#print axioms of_unit
#print axioms cone_iff
#print axioms order_iff
#print axioms scale_iff
#print axioms scheduled_composite_mem
#print axioms scheduled_kills
#print axioms scheduled_signed
#print axioms scheduled_positive
#print axioms scheduledIso
#print axioms allRequests_signed
#print axioms allRequests_positive
#print axioms canonicalIso
#print axioms canonicalIso_unit
#print axioms canonicalIso_order
#print axioms canonicalIso_scale

end AFSchedulerLimit

