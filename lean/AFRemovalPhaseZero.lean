import AFRelativeJump
import AFHarrisonRemoval

/-! Finite relative program for the phase-0 query of transfinite
minimum removal. A hit at an earlier phase-1 row is represented by
its zero bit. This search gives the first jump phase's positive bit.
The program composes ordinary finite programs and one tape read;
it does not interpret the earlier stage's program. -/
namespace AFRemovalPhaseZero

open AFReserveJumpHierarchy AFKBQueryComputability AFRelativeJump

/-- One finite ordinary code works uniformly for every oracle; its
construction uses no oracle instruction. -/
theorem exists_uniform_ordinary_code {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : Code, ∀ D : ℕ →. ℕ, eval D c = f := by
  induction hf with
  | zero => exact ⟨.zero,fun _ => rfl⟩
  | succ => exact ⟨.succ,fun _ => rfl⟩
  | left => exact ⟨.left,fun _ => rfl⟩
  | right => exact ⟨.right,fun _ => rfl⟩
  | pair _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨.pair p q, fun D => by simp only [eval,hp D,hq D]; rfl⟩
  | comp _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨.comp p q, fun D => by simp only [eval,hp D,hq D]; rfl⟩
  | prec _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨.prec p q, fun D => by simp only [eval,hp D,hq D]; rfl⟩
  | rfind _ hp =>
    obtain ⟨p,hp⟩ := hp
    exact ⟨.rfind p, fun D => by simp only [eval,hp D]; rfl⟩

theorem exists_uniform_total_code {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ D : ℕ →. ℕ, eval D c = asOracle f :=
  exists_uniform_ordinary_code (Partrec.nat_iff.mp hf.partrec)

abbrev Tape := AFReserveJumpHierarchy.Tape

/-- Keep the eventual interval parameter x through the earlier call.
The template parameter c is the pair of the two code indices. -/
def input (c t z x : ℕ) : ℕ := Nat.pair c (Nat.pair t (Nat.pair z x))

def bitIndex (p c t z x : ℕ) : ℕ := Nat.pair p (input c t z x)

/-- The search minimizes in the order on raw natural candidate names. -/
def candidate (n : ℕ) : ℕ := n.unpair.2

def curInput (n : ℕ) : ℕ := n.unpair.1

def stage (n : ℕ) : ℕ := (curInput n).unpair.2.unpair.1

def templates (n : ℕ) : ℕ := (curInput n).unpair.1

def carried (n : ℕ) : ℕ := (curInput n).unpair.2.unpair.2

def earlierGuard (S : OrderCode) (n : ℕ) : ℕ :=
  cond (S.accepts (candidate n) && S.accepts (stage n) &&
    S.before (candidate n) (stage n)) 0 1

/-- Computing this coordinate specializes the earlier program's input
without evaluating its instruction tree. -/
def earlierAddress (phaseOne : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.pair (phaseOne (candidate n)) (Nat.pair (templates n).unpair.2
    (Nat.pair (templates n) (Nat.pair (candidate n) (carried n))))

private theorem candidate_comp : Computable candidate :=
  Computable.snd.comp Computable.unpair

private theorem curInput_comp : Computable curInput :=
  Computable.fst.comp Computable.unpair

private theorem templates_comp : Computable templates :=
  (Computable.fst.comp Computable.unpair).comp curInput_comp

private theorem stage_comp : Computable stage :=
  (Computable.fst.comp Computable.unpair).comp
    ((Computable.snd.comp Computable.unpair).comp curInput_comp)

private theorem carried_comp : Computable carried :=
  (Computable.snd.comp Computable.unpair).comp
    ((Computable.snd.comp Computable.unpair).comp curInput_comp)

theorem earlierGuard_comp (S : OrderCode) (hD : Computable S.accepts)
    (hR : Computable₂ S.before) : Computable (earlierGuard S) := by
  unfold earlierGuard
  apply Computable.cond _ (Computable.const 0) (Computable.const 1)
  exact (Primrec₂.to_comp Primrec.and).comp
    ((Primrec₂.to_comp Primrec.and).comp (hD.comp candidate_comp) (hD.comp stage_comp))
    (hR.comp candidate_comp stage_comp)

theorem earlierAddress_comp (phaseOne : ℕ → ℕ) (hp : Computable phaseOne) :
    Computable (earlierAddress phaseOne) := by
  unfold earlierAddress
  apply (Primrec₂.to_comp Primrec₂.natPair).comp (hp.comp candidate_comp)
  apply (Primrec₂.to_comp Primrec₂.natPair).comp
    ((Computable.snd.comp Computable.unpair).comp templates_comp)
  apply (Primrec₂.to_comp Primrec₂.natPair).comp templates_comp
  exact (Primrec₂.to_comp Primrec₂.natPair).comp candidate_comp carried_comp

theorem earlierGuard_zero (S : OrderCode) (c t z x u : ℕ) :
    earlierGuard S (Nat.pair (input c t z x) u) = 0 ↔ S.Rel u t := by
  simp [earlierGuard,candidate,stage,curInput,input,Nat.unpair_pair,OrderCode.Rel,
    Bool.and_eq_true,Bool.cond_eq_ite,and_assoc]

theorem earlierAddress_input (one : ℕ → ℕ) (c t z x u : ℕ) :
    earlierAddress one (Nat.pair (input c t z x) u) =
      Nat.pair (one u) (bitIndex c.unpair.2 c u z x) := by
  simp [earlierAddress,candidate,templates,carried,curInput,bitIndex,input,Nat.unpair_pair]

def sumPair (n : ℕ) : ℕ := n.unpair.1 + n.unpair.2

private theorem sumPair_comp : Computable sumPair :=
  (Primrec₂.to_comp Primrec.nat_add).comp curInput_comp candidate_comp

structure Inputs (S : OrderCode) (phaseOne : ℕ → ℕ) where
  guardCode : Code
  addressCode : Code
  sumCode : Code
  guard_correct : ∀ D, eval D guardCode = asOracle (earlierGuard S)
  address_correct : ∀ D, eval D addressCode = asOracle (earlierAddress phaseOne)
  sum_correct : ∀ D, eval D sumCode = asOracle sumPair

theorem inputs_exist (S : OrderCode) (one : ℕ → ℕ) (hD : Computable S.accepts)
    (hR : Computable₂ S.before) (hOne : Computable one) : Nonempty (Inputs S one) := by
  obtain ⟨g,hg⟩ := exists_uniform_total_code (earlierGuard_comp S hD hR)
  obtain ⟨a,ha⟩ := exists_uniform_total_code (earlierAddress_comp one hOne)
  obtain ⟨s,hs⟩ := exists_uniform_total_code sumPair_comp
  exact ⟨⟨g,a,s,hg,ha,hs⟩⟩

def testCode {S : OrderCode} {one : ℕ → ℕ} (K : Inputs S one) : Code :=
  .comp K.sumCode (.pair K.guardCode (.comp .oracle K.addressCode))

def phaseZeroCode {S : OrderCode} {one : ℕ → ℕ} (K : Inputs S one) : Code :=
  .rfind (testCode K)

def phaseZeroIndex {S : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S one) (c t z x : ℕ) : ℕ :=
  bitIndex (index (phaseZeroCode K)) c t z x

theorem testCode_eval {S : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S one) (D : Tape) (n : ℕ) :
    eval (asOracle D) (testCode K) n =
      Part.some (earlierGuard S n + D (earlierAddress one n)) := by
  let O := asOracle D
  let g := earlierGuard S n
  let v := D (earlierAddress one n)
  have hread : eval O (.comp .oracle K.addressCode) n = Part.some v := by
    change (eval O K.addressCode n).bind O = Part.some v
    rw [K.address_correct]
    exact Part.bind_some _ _
  change ((Nat.pair <$> eval O K.guardCode n <*>
    eval O (.comp .oracle K.addressCode) n).bind (eval O K.sumCode)) = Part.some (g+v)
  rw [K.guard_correct,hread,K.sum_correct]
  change ((Part.some (Nat.pair g) <*> Part.some v).bind (asOracle sumPair)) = Part.some (g+v)
  have hpair : (Part.some (Nat.pair g) <*> Part.some v : Part ℕ) =
      Part.some (Nat.pair g v) := by
    change (pure (Nat.pair g) <*> pure v : Part ℕ) = Part.some (Nat.pair g v)
    rw [pure_seq]
    rfl
  rw [hpair,Part.bind_some]
  simp [sumPair,Nat.unpair_pair]

/-- Totality of the finite per-candidate test ensures unbounded search
halts exactly when some *accepted earlier* bit is zero. -/
theorem phaseZero_dom {S : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S one) (D : Tape) (c t z x : ℕ) :
    (eval (asOracle D) (phaseZeroCode K) (input c t z x)).Dom ↔
      ∃ u : ℕ, S.Rel u t ∧ D (Nat.pair (one u) (bitIndex c.unpair.2 c u z x)) = 0 := by
  let f := fun u => earlierGuard S (Nat.pair (input c t z x) u) +
    D (Nat.pair (one u) (bitIndex c.unpair.2 c u z x))
  have evalPred (u : ℕ) :
      (fun m => decide (m = 0)) <$> eval (asOracle D) (testCode K)
        (Nat.pair (input c t z x) u) = Part.some (decide (f u = 0)) := by
    rw [testCode_eval,earlierAddress_input]
    exact Part.map_some _ _
  change (Nat.rfind (fun u => (fun m => decide (m = 0)) <$>
    eval (asOracle D) (testCode K) (Nat.pair (input c t z x) u))).Dom ↔ _
  let p : ℕ →. Bool := fun u => Part.some (decide (f u = 0))
  have hp : (fun u => (fun m => decide (m = 0)) <$>
      eval (asOracle D) (testCode K) (Nat.pair (input c t z x) u)) = p :=
    funext evalPred
  rw [hp, @Nat.rfind_dom p]
  have hz (u : ℕ) : f u = 0 ↔
      S.Rel u t ∧ D (Nat.pair (one u) (bitIndex c.unpair.2 c u z x)) = 0 := by
    dsimp only [f]
    rw [Nat.add_eq_zero_iff,earlierGuard_zero]
  constructor
  · rintro ⟨u,hu,_⟩
    exact ⟨u,(hz u).mp (of_decide_eq_true (Part.mem_some_iff.mp hu).symm)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,Part.mem_some_iff.mpr (decide_eq_true ((hz u).mpr hu)).symm,
      fun {m} _ => Part.some_dom (decide (f m = 0))⟩

theorem phaseZero_jump_one {S : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S one) (D : Tape) (c t z x : ℕ) :
    jump D (phaseZeroIndex K c t z x) = 1 ↔
      ∃ u : ℕ, S.Rel u t ∧ D (Nat.pair (one u) (bitIndex c.unpair.2 c u z x)) = 0 := by
  classical
  simp only [phaseZeroIndex,bitIndex,jump,interpret_code]
  rw [ite_eq_left_iff]
  simp only [zero_ne_one,imp_false,not_not]
  exact phaseZero_dom K D c t z x

theorem phaseZero_jump_zero {S : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S one) (D : Tape) (c t z x : ℕ) :
    jump D (phaseZeroIndex K c t z x) = 0 ↔
      ¬ ∃ u : ℕ, S.Rel u t ∧ D (Nat.pair (one u) (bitIndex c.unpair.2 c u z x)) = 0 := by
  simp only [phaseZeroIndex,bitIndex,jump_negative_iff,interpret_code,phaseZero_dom]

/-- At a valid renderable earlier row, the reserve prior join literally
returns the requested coordinate, with no oracle reindexing. -/
theorem phaseZero_priorJoin {S P : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S one) (H : Rows) (q c t z x : ℕ)
    (hEarlier : ∀ u, S.Rel u t → P.accepts (one u) = true ∧ P.before (one u) q = true) :
    jump (priorJoin P H q) (phaseZeroIndex K c t z x) = 1 ↔
      ∃ u : ℕ, S.Rel u t ∧ H (one u) (bitIndex c.unpair.2 c u z x) = 0 := by
  rw [phaseZero_jump_one]
  exact exists_congr fun u => and_congr_right fun hu => by
    simp [priorJoin,Nat.unpair_pair,(hEarlier u hu).1,(hEarlier u hu).2]

/-- Direct interface to the actual semantic reserve hierarchy, with its
literal positive phase-0 and negative phase-1 bit convention. -/
theorem phaseZero_hierarchy {S P : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S one) {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (q c t z x : ℕ) (hq : P.accepts q = true) (hbase : q ≠ base)
    (hEarlier : ∀ u, S.Rel u t → P.accepts (one u) = true ∧ P.before (one u) q = true) :
    H q (phaseZeroIndex K c t z x) = 1 ↔
      ∃ u : ℕ, S.Rel u t ∧ H (one u) (bitIndex c.unpair.2 c u z x) = 0 := by
  rw [hh.step q hq hbase]
  exact phaseZero_priorJoin K H q c t z x hEarlier

open AFChurchKleene AFHarrisonRemoval

/-- The computational bit equals the actual earlier removal frontier,
once the strictly earlier phase-1 rows are decoded correctly. -/
theorem phaseZero_reads_priorRows {α : Type} [LinearOrder α]
    (S : ComputableWellOrder) {P : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S.code one) {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (t : Point S.code) (q c z x : ℕ) (a : α) (hq : P.accepts q = true) (hbase : q ≠ base)
    (hEarlier : ∀ u, S.code.Rel u t.val →
      P.accepts (one u) = true ∧ P.before (one u) q = true)
    (hOld : ∀ u : Point S.code, PointLT S.code u t →
      (H (one u.val) (bitIndex c.unpair.2 c u.val z x) = 0 ↔
        a ∈ row (PointLT S.code) u)) :
    H q (phaseZeroIndex K c t.val z x) = 1 ↔ a ∈ priorRows (PointLT S.code) t := by
  rw [phaseZero_hierarchy K hh q c t.val z x hq hbase hEarlier]
  constructor
  · rintro ⟨u,hu,hbit⟩
    let v : Point S.code := ⟨u,hu.1⟩
    exact ⟨v,hu,(hOld v hu).mp hbit⟩
  · rintro ⟨u,hu,hrow⟩
    exact ⟨u.val,hu,(hOld u hu).mpr hrow⟩

/-- Equivalently, the bit says the point is accessible and its rank is
strictly below the rank of the current accepted stage. -/
theorem phaseZero_reads_rankCut {α : Type} [LinearOrder α]
    (S : ComputableWellOrder) {P : OrderCode} {one : ℕ → ℕ}
    (K : Inputs S.code one) {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (t : Point S.code) (q c z x : ℕ) (a : α) (hq : P.accepts q = true) (hbase : q ≠ base)
    (hEarlier : ∀ u, S.code.Rel u t.val →
      P.accepts (one u) = true ∧ P.before (one u) q = true)
    (hOld : ∀ u : Point S.code, PointLT S.code u t →
      (H (one u.val) (bitIndex c.unpair.2 c u.val z x) = 0 ↔
        a ∈ row (PointLT S.code) u)) :
    H q (phaseZeroIndex K c t.val z x) = 1 ↔
      a ∈ rankCut (Ordinal.typein (PointLT S.code) t) := by
  rw [← priorRows_exact]
  exact phaseZero_reads_priorRows S K hh t q c z x a hq hbase hEarlier hOld

end AFRemovalPhaseZero

#print axioms AFRemovalPhaseZero.exists_uniform_ordinary_code
#print axioms AFRemovalPhaseZero.earlierAddress_input
#print axioms AFRemovalPhaseZero.inputs_exist
#print axioms AFRemovalPhaseZero.phaseZero_dom
#print axioms AFRemovalPhaseZero.phaseZero_jump_one
#print axioms AFRemovalPhaseZero.phaseZero_jump_zero
#print axioms AFRemovalPhaseZero.phaseZero_priorJoin
#print axioms AFRemovalPhaseZero.phaseZero_hierarchy
#print axioms AFRemovalPhaseZero.phaseZero_reads_priorRows
#print axioms AFRemovalPhaseZero.phaseZero_reads_rankCut
