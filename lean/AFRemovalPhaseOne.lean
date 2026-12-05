import AFRemovalPhaseZero

/-! The second removal phase uses a single jump to test whether a point
survives the earlier frontier and has no surviving strict predecessor.
A zero bit of the phase-1 row denotes removal. -/
namespace AFRemovalPhaseOne

open AFReserveJumpHierarchy AFKBQueryComputability AFRelativeJump
open AFRemovalPhaseZero AFChurchKleene AFHarrisonRemoval

abbrev Tape := AFReserveJumpHierarchy.Tape

def target (n : ℕ) : ℕ := (carried n).unpair.1
def parameter (n : ℕ) : ℕ := (carried n).unpair.2

/-- Candidate 0 checks rejection or earlier removal of the target.
Candidate b+1 checks a surviving strict predecessor b. -/
def selected (n : ℕ) : ℕ :=
  cond (candidate n == 0) (target n) (candidate n).pred

def frontierAddress (zero : ℕ → ℕ) (c t z x : ℕ) : ℕ :=
  Nat.pair (zero t) (bitIndex c.unpair.1 c t z x)

def address (zero : ℕ → ℕ) (n : ℕ) : ℕ :=
  frontierAddress zero (templates n) (stage n) (selected n) (parameter n)

def acceptedPredecessor (B : ℕ → OrderCode) (n : ℕ) : Bool :=
  let Q := B (parameter n)
  Q.accepts (candidate n).pred && Q.accepts (target n) &&
    Q.before (candidate n).pred (target n)

/-- 0 means "bad", so rfind finds a witness against removal.
No Boolean-range hypothesis on the oracle value is needed. -/
def badTest (B : ℕ → OrderCode) (n v : ℕ) : ℕ :=
  cond (candidate n == 0)
    (cond ((B (parameter n)).accepts (target n)) (cond (v == 1) 0 1) 0)
    (cond (acceptedPredecessor B n) (cond (v == 1) 1 0) 1)

private theorem fstN : Computable (fun n : ℕ => n.unpair.1) :=
  Computable.fst.comp Computable.unpair
private theorem sndN : Computable (fun n : ℕ => n.unpair.2) :=
  Computable.snd.comp Computable.unpair
private theorem carryC : Computable carried := sndN.comp (sndN.comp fstN)
private theorem templatesC : Computable templates := fstN.comp fstN
private theorem stageC : Computable stage := fstN.comp (sndN.comp fstN)
private theorem targetC : Computable target := fstN.comp carryC
private theorem parameterC : Computable parameter := sndN.comp carryC
private theorem predC : Computable (fun n => (candidate n).pred) :=
  Computable.pred.comp sndN
private theorem candZeroC : Computable (fun n => candidate n == 0) :=
  (Primrec₂.to_comp Primrec.beq).comp sndN (Computable.const 0)
private theorem bitsOneC : Computable (fun n : ℕ => n == 1) :=
  (Primrec₂.to_comp Primrec.beq).comp Computable.id (Computable.const 1)

theorem address_comp (zero : ℕ → ℕ) (hzero : Computable zero) :
    Computable (address zero) := by
  unfold address frontierAddress bitIndex input
  have hs : Computable selected := Computable.cond candZeroC targetC predC
  apply (Primrec₂.to_comp Primrec₂.natPair).comp (hzero.comp stageC)
  apply (Primrec₂.to_comp Primrec₂.natPair).comp (fstN.comp templatesC)
  apply (Primrec₂.to_comp Primrec₂.natPair).comp templatesC
  apply (Primrec₂.to_comp Primrec₂.natPair).comp stageC
  exact (Primrec₂.to_comp Primrec₂.natPair).comp hs parameterC

abbrev BeforeComputable (B : ℕ → OrderCode) :=
  Computable (fun w : (ℕ × ℕ) × ℕ => (B w.1.1).before w.1.2 w.2)

theorem badTest_comp (B : ℕ → OrderCode)
    (hD : Computable₂ fun x z => (B x).accepts z) (hR : BeforeComputable B) :
    Computable (fun w : ℕ => badTest B w.unpair.1 w.unpair.2) := by
  have ha : Computable (fun n => (B (parameter n)).accepts (target n)) :=
    hD.comp parameterC targetC
  have hb : Computable (fun n => (B (parameter n)).accepts (candidate n).pred) :=
    hD.comp parameterC predC
  have hArgs : Computable (fun n => ((parameter n,(candidate n).pred),target n)) :=
    (parameterC.pair predC).pair targetC
  have hr : Computable (fun n => (B (parameter n)).before (candidate n).pred (target n)) := by
    have hh : Computable (fun w : (ℕ × ℕ) × ℕ => (B w.1.1).before w.1.2 w.2) := hR
    exact Computable.comp
      (f := fun w : (ℕ × ℕ) × ℕ => (B w.1.1).before w.1.2 w.2)
      (g := fun n : ℕ => ((parameter n,(candidate n).pred),target n)) hh hArgs
  have hP : Computable (acceptedPredecessor B) :=
    (Primrec₂.to_comp Primrec.and).comp ((Primrec₂.to_comp Primrec.and).comp hb ha) hr
  unfold badTest
  refine Computable.cond (candZeroC.comp fstN) ?_ ?_
  · refine Computable.cond (ha.comp fstN) ?_ (Computable.const 0)
    exact Computable.cond (bitsOneC.comp sndN) (Computable.const 0) (Computable.const 1)
  · refine Computable.cond (hP.comp fstN) ?_ (Computable.const 1)
    exact Computable.cond (bitsOneC.comp sndN) (Computable.const 1) (Computable.const 0)

structure Inputs (B : ℕ → OrderCode) (zero : ℕ → ℕ) where
  addressCode : Code
  testCode : Code
  addr_exact : ∀ D, eval D addressCode = asOracle (address zero)
  test_exact : ∀ D, eval D testCode = asOracle (fun w => badTest B w.unpair.1 w.unpair.2)

theorem inputs_exist (B : ℕ → OrderCode) (zero : ℕ → ℕ)
    (hD : Computable₂ fun x z => (B x).accepts z) (hR : BeforeComputable B)
    (hzero : Computable zero) : Nonempty (Inputs B zero) := by
  obtain ⟨a,ha⟩ := exists_uniform_total_code (address_comp zero hzero)
  obtain ⟨j,hj⟩ := exists_uniform_total_code (badTest_comp B hD hR)
  exact ⟨⟨a,j,ha,hj⟩⟩

def body {B : ℕ → OrderCode} {zero : ℕ → ℕ} (K : Inputs B zero) : Code :=
  .comp K.testCode (.pair (.pair .left .right) (.comp .oracle K.addressCode))

def phaseOneCode {B : ℕ → OrderCode} {zero : ℕ → ℕ} (K : Inputs B zero) : Code :=
  .rfind (body K)

def phaseOneIndex {B : ℕ → OrderCode} {zero : ℕ → ℕ}
    (K : Inputs B zero) (c t z x : ℕ) : ℕ :=
  bitIndex (index (phaseOneCode K)) c t z x

private theorem purePair (a b : ℕ) :
    (Part.some (Nat.pair a) <*> Part.some b : Part ℕ) = Part.some (Nat.pair a b) := by
  change (pure (Nat.pair a) <*> pure b : Part ℕ) = Part.some (Nat.pair a b)
  rw [pure_seq]
  rfl

private theorem identity_eval (D : ℕ →. ℕ) (n : ℕ) :
    eval D (.pair .left .right) n = Part.some n := by
  change (Part.some (Nat.pair n.unpair.1) <*> Part.some n.unpair.2 : Part ℕ) = _
  rw [purePair,Nat.pair_unpair]

theorem body_eval {B : ℕ → OrderCode} {zero : ℕ → ℕ} (K : Inputs B zero)
    (D : Tape) (n : ℕ) :
    eval (asOracle D) (body K) n = Part.some (badTest B n (D (address zero n))) := by
  let O := asOracle D
  let v := D (address zero n)
  have hread : eval O (.comp .oracle K.addressCode) n = Part.some v := by
    change (eval O K.addressCode n).bind O = Part.some v
    rw [K.addr_exact]
    exact Part.bind_some _ _
  change ((Nat.pair <$> eval O (.pair .left .right) n <*>
    eval O (.comp .oracle K.addressCode) n).bind (eval O K.testCode)) = _
  rw [identity_eval,hread,K.test_exact]
  change ((Part.some (Nat.pair n) <*> Part.some v).bind _) = _
  rw [purePair,Part.bind_some]
  simp [Nat.unpair_pair]; rfl

private theorem address_zero (zero : ℕ → ℕ) (c t z x : ℕ) :
    address zero (Nat.pair (input c t z x) 0) = frontierAddress zero c t z x := by
  simp [address,templates,stage,selected,candidate,target,parameter,carried,
    curInput,input,Nat.unpair_pair]

private theorem address_succ (zero : ℕ → ℕ) (c t z x b : ℕ) :
    address zero (Nat.pair (input c t z x) (b+1)) = frontierAddress zero c t b x := by
  simp [address,templates,stage,selected,candidate,parameter,carried,
    curInput,input,Nat.unpair_pair]

private theorem bad_zero (B : ℕ → OrderCode) (c t z x v : ℕ) :
    badTest B (Nat.pair (input c t z x) 0) v = 0 ↔
      (B x).accepts z ≠ true ∨ v = 1 := by
  cases h : (B x).accepts z <;> by_cases hv : v = 1 <;>
    simp [badTest,parameter,target,candidate,carried,curInput,input,Nat.unpair_pair,h,hv]

private theorem bad_succ (B : ℕ → OrderCode) (c t z x b v : ℕ) :
    badTest B (Nat.pair (input c t z x) (b+1)) v = 0 ↔
      (B x).Rel b z ∧ v ≠ 1 := by
  have h (n : ℕ) : cond (acceptedPredecessor B n) (cond (v == 1) 1 0) 1 = 0 ↔
      acceptedPredecessor B n = true ∧ v ≠ 1 := by
    cases acceptedPredecessor B n <;> by_cases hv : v = 1 <;> simp [hv]
  simpa [badTest,acceptedPredecessor,parameter,target,candidate,carried,curInput,
    input,Nat.unpair_pair,OrderCode.Rel,Bool.and_eq_true,and_assoc] using
    h (Nat.pair (input c t z x) (b+1))

theorem phaseOne_dom {B : ℕ → OrderCode} {zero : ℕ → ℕ} (K : Inputs B zero)
    (D : Tape) (c t z x : ℕ) :
    (eval (asOracle D) (phaseOneCode K) (input c t z x)).Dom ↔
      (B x).accepts z ≠ true ∨ D (frontierAddress zero c t z x) = 1 ∨
        ∃ b : ℕ, (B x).Rel b z ∧ D (frontierAddress zero c t b x) ≠ 1 := by
  let f := fun k => badTest B (Nat.pair (input c t z x) k)
    (D (address zero (Nat.pair (input c t z x) k)))
  let p : ℕ →. Bool := fun k => Part.some (decide (f k = 0))
  have hp : (fun k => (fun m => decide (m = 0)) <$>
      eval (asOracle D) (body K) (Nat.pair (input c t z x) k)) = p := by
    funext k
    rw [body_eval]
    exact Part.map_some _ _
  change (Nat.rfind (fun k => (fun m => decide (m = 0)) <$>
    eval (asOracle D) (body K) (Nat.pair (input c t z x) k))).Dom ↔ _
  rw [hp, @Nat.rfind_dom p]
  have hz : f 0 = 0 ↔ (B x).accepts z ≠ true ∨ D (frontierAddress zero c t z x) = 1 := by
    dsimp only [f]
    rw [address_zero,bad_zero]
  have hs (b : ℕ) : f (b+1) = 0 ↔
      (B x).Rel b z ∧ D (frontierAddress zero c t b x) ≠ 1 := by
    dsimp only [f]
    rw [address_succ,bad_succ]
  constructor
  · rintro ⟨k,hk,_⟩
    have h : f k = 0 := of_decide_eq_true (Part.mem_some_iff.mp hk).symm
    cases k with
    | zero => exact (hz.mp h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    | succ b => exact Or.inr (Or.inr ⟨b,(hs b).mp h⟩)
  · have hit (k : ℕ) (h : f k = 0) :
        ∃ u, true ∈ p u ∧ ∀ {m : ℕ}, m < u → (p m).Dom :=
      ⟨k,Part.mem_some_iff.mpr (decide_eq_true h).symm,
        fun {m} _ => Part.some_dom (decide (f m = 0))⟩
    rintro (h | h | ⟨b,hb⟩)
    · exact hit 0 (hz.mpr (Or.inl h))
    · exact hit 0 (hz.mpr (Or.inr h))
    · exact hit (b+1) ((hs b).mpr hb)

theorem phaseOne_jump_zero {B : ℕ → OrderCode} {zero : ℕ → ℕ} (K : Inputs B zero)
    (D : Tape) (c t z x : ℕ) :
    jump D (phaseOneIndex K c t z x) = 0 ↔
      (B x).accepts z = true ∧ D (frontierAddress zero c t z x) ≠ 1 ∧
        ∀ b : ℕ, (B x).Rel b z → D (frontierAddress zero c t b x) = 1 := by
  classical
  simp only [phaseOneIndex,bitIndex,jump_negative_iff,interpret_code,phaseOne_dom]
  push Not
  rfl

theorem phaseOne_hierarchy {B : ℕ → OrderCode} {P : OrderCode} {zero : ℕ → ℕ}
    (K : Inputs B zero) {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (q c t z x : ℕ) (hq : P.accepts q = true) (hbase : q ≠ base)
    (hZero : P.accepts (zero t) = true) (hBefore : P.before (zero t) q = true) :
    H q (phaseOneIndex K c t z x) = 0 ↔
      (B x).accepts z = true ∧ H (zero t) (bitIndex c.unpair.1 c t z x) ≠ 1 ∧
        ∀ b : ℕ, (B x).Rel b z → H (zero t) (bitIndex c.unpair.1 c t b x) = 1 := by
  rw [hh.step q hq hbase,phaseOne_jump_zero]
  simp only [frontierAddress,priorJoin,Nat.unpair_pair,hZero,hBefore,and_self,ite_true]

/-- Bind the exact tape condition to the real residual minimum, through
an exact accepted-name presentation of the original order. -/
theorem phaseOne_reads_row {α : Type} [LinearOrder α] (S : ComputableWellOrder)
    {B : ℕ → OrderCode} {P : OrderCode} {zero : ℕ → ℕ}
    (K : Inputs B zero) {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (t : Point S.code) (q c x : ℕ) (a : α)
    (e : ((· < ·) : α → α → Prop) ≃r PointLT (B x))
    (hq : P.accepts q = true) (hbase : q ≠ base)
    (hZero : P.accepts (zero t.val) = true) (hBefore : P.before (zero t.val) q = true)
    (hFront : ∀ b : α,
      H (zero t.val) (bitIndex c.unpair.1 c t.val (e b).val x) = 1 ↔
        b ∈ priorRows (PointLT S.code) t) :
    H q (phaseOneIndex K c t.val (e a).val x) = 0 ↔ a ∈ row (PointLT S.code) t := by
  rw [phaseOne_hierarchy K hh q c t.val (e a).val x hq hbase hZero hBefore,
    row_eq]
  simp only [(e a).property,true_and,ne_eq,hFront a]
  change (a ∉ priorRows (PointLT S.code) t ∧ _) ↔
    (a ∉ priorRows (PointLT S.code) t ∧ ∀ b, b < a → b ∈ priorRows (PointLT S.code) t)
  apply and_congr_right
  intro _
  constructor
  · intro h b hba
    exact (hFront b).mp (h (e b).val (e.map_rel_iff.mpr hba))
  · intro h b hba
    let v : Point (B x) := ⟨b,hba.1⟩
    let d : α := e.symm v
    have hd : e d = v := e.apply_symm_apply v
    have hlt : d < a := e.map_rel_iff.mp (hd.symm ▸ (show PointLT (B x) v (e a) from hba))
    simpa [hd] using ((hFront d).mpr (h d hlt))

/-- What the complement test means operationally: the selected point
is the least survivor, without any total well-foundedness assumption. -/
theorem residualMin_iff_isLeast_compl {α : Type} [LinearOrder α]
    (D : Set α) (a : α) :
    a ∈ residualMin D ↔ IsLeast Dᶜ a := by
  classical
  constructor
  · rintro ⟨ha,hpred⟩
    exact ⟨ha,fun b hb => le_of_not_gt fun h => hb (hpred b h)⟩
  · rintro ⟨ha,hmin⟩
    refine ⟨ha,fun b hb => ?_⟩
    by_contra h
    exact hb.not_ge (hmin h)

/-- Only the actual prior-join admissibility facts needed for the row
proofs. A concrete executable two-phase order can be supplied separately. -/
structure Layout (S P : OrderCode) (base : ℕ) (zero one : ℕ → ℕ) : Prop where
  zero_valid : ∀ t : ℕ, S.accepts t = true → P.accepts (zero t) = true ∧ zero t ≠ base
  one_valid : ∀ t : ℕ, S.accepts t = true → P.accepts (one t) = true ∧ one t ≠ base
  own_before : ∀ t : ℕ, S.accepts t = true → P.before (zero t) (one t) = true
  earlier_before : ∀ u t : ℕ, S.Rel u t → P.before (one u) (zero t) = true

/-- The two ordinary code names are passed as data after both finite
templates are fixed. Neither template executes the other template. -/
def templatePair {S : OrderCode} {B : ℕ → OrderCode} {zero one : ℕ → ℕ}
    (K0 : AFRemovalPhaseZero.Inputs S one) (K1 : Inputs B zero) : ℕ :=
  Nat.pair (index (phaseZeroCode K0)) (index (phaseOneCode K1))

/-- Actual two-phase jump rows realize the transfinite removal recurrence
by induction on the accepted computable stage relation. No earlier-row
correctness assumption remains, only the explicit reserve layout. -/
theorem twoPhase_rows {α : Type} [LinearOrder α] (S : ComputableWellOrder)
    {B : ℕ → OrderCode} {P : OrderCode} {zero one : ℕ → ℕ}
    (K0 : AFRemovalPhaseZero.Inputs S.code one) (K1 : Inputs B zero)
    {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (hL : Layout S.code P base zero one) (x : ℕ)
    (e : ((· < ·) : α → α → Prop) ≃r PointLT (B x)) :
    let c := templatePair K0 K1
    ∀ t : Point S.code,
      (∀ a : α, H (zero t.val) (phaseZeroIndex K0 c t.val (e a).val x) = 1 ↔
        a ∈ priorRows (PointLT S.code) t) ∧
      (∀ a : α, H (one t.val) (phaseOneIndex K1 c t.val (e a).val x) = 0 ↔
        a ∈ row (PointLT S.code) t) := by
  intro c t
  have hc0 : c.unpair.1 = index (phaseZeroCode K0) := by
    simp [c,templatePair,Nat.unpair_pair]
  have hc1 : c.unpair.2 = index (phaseOneCode K1) := by
    simp [c,templatePair,Nat.unpair_pair]
  apply (IsWellOrder.wf (r := PointLT S.code)).induction t
  intro t ih
  obtain ⟨hz,hzBase⟩ := hL.zero_valid t.val t.property
  obtain ⟨ho,hoBase⟩ := hL.one_valid t.val t.property
  have hBefore : ∀ u, S.code.Rel u t.val →
      P.accepts (one u) = true ∧ P.before (one u) (zero t.val) = true :=
    fun u hu => ⟨(hL.one_valid u hu.1).1,hL.earlier_before u t.val hu⟩
  have hFront (a : α) :
      H (zero t.val) (phaseZeroIndex K0 c t.val (e a).val x) = 1 ↔
        a ∈ priorRows (PointLT S.code) t := by
    apply phaseZero_reads_priorRows S K0 hh t (zero t.val) c (e a).val x a hz hzBase hBefore
    intro u hu
    rw [hc1]
    exact (ih u hu).2 a
  refine ⟨hFront,fun a => ?_⟩
  apply phaseOne_reads_row S K1 hh t (one t.val) c x a e ho hoBase hz (hL.own_before t.val t.property)
  intro b
  rw [hc0]
  exact hFront b

/-- A scan filter, not a new stage order: every original accepted
stage appears in the terminal search. Reuse the phase-zero program
rather than adding another relative instruction tree. -/
def terminalScan (S : OrderCode) : OrderCode :=
  ⟨fun _ => true,fun u _ => S.accepts u⟩

theorem terminalScan_rel (S : OrderCode) (u t : ℕ) :
    (terminalScan S).Rel u t ↔ S.accepts u = true := by
  simp [terminalScan,OrderCode.Rel]

theorem terminal_inputs_exist (S : OrderCode) (one : ℕ → ℕ)
    (hD : Computable S.accepts) (hOne : Computable one) :
    Nonempty (AFRemovalPhaseZero.Inputs (terminalScan S) one) :=
  AFRemovalPhaseZero.inputs_exist _ one (Computable.const true)
    (hD.comp Computable.fst) hOne

/-- The final row asks whether the selected name is removed in at least
one actual phase-1 row, using one coordinate per accepted stage. -/
theorem terminal_reads_removed {α : Type} [LinearOrder α] (S : ComputableWellOrder)
    {B : ℕ → OrderCode} {P : OrderCode} {zero one : ℕ → ℕ}
    (K0 : AFRemovalPhaseZero.Inputs S.code one) (K1 : Inputs B zero)
    (KT : AFRemovalPhaseZero.Inputs (terminalScan S.code) one)
    {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (hL : Layout S.code P base zero one) (terminal x : ℕ)
    (hT : P.accepts terminal = true) (hBase : terminal ≠ base)
    (hAbove : ∀ u, S.code.accepts u = true → P.before (one u) terminal = true)
    (e : ((· < ·) : α → α → Prop) ≃r PointLT (B x)) (a : α) :
    H terminal (phaseZeroIndex KT (templatePair K0 K1) 0 (e a).val x) = 1 ↔
      a ∈ removed (PointLT S.code) := by
  have hFilter (u : ℕ) (hu : (terminalScan S.code).Rel u 0) :
      P.accepts (one u) = true ∧ P.before (one u) terminal = true :=
    let hu' := (terminalScan_rel S.code u 0).mp hu
    ⟨(hL.one_valid u hu').1,hAbove u hu'⟩
  rw [phaseZero_hierarchy KT hh terminal _ 0 (e a).val x hT hBase hFilter]
  simp only [terminalScan_rel,templatePair,Nat.unpair_pair]
  constructor
  · rintro ⟨u,hu,hbit⟩
    let t : Point S.code := ⟨u,hu⟩
    exact ⟨t,((twoPhase_rows S K0 K1 hh hL x e t).2 a).mp hbit⟩
  · rintro ⟨t,ht⟩
    exact ⟨t.val,t.property,((twoPhase_rows S K0 K1 hh hL x e t).2 a).mpr ht⟩

/-- A single exact terminal bit decides the order-type bound for a
nonempty closed interval in the given computable presentation. -/
theorem terminal_closed_bound {α : Type} [LinearOrder α] (S : ComputableWellOrder)
    {B : ℕ → OrderCode} {P : OrderCode} {zero one : ℕ → ℕ}
    (K0 : AFRemovalPhaseZero.Inputs S.code one) (K1 : Inputs B zero)
    (KT : AFRemovalPhaseZero.Inputs (terminalScan S.code) one)
    {base : ℕ} {H : Rows} (hh : Hierarchy P jump base H)
    (hL : Layout S.code P base zero one) (terminal x : ℕ)
    (hT : P.accepts terminal = true) (hBase : terminal ≠ base)
    (hAbove : ∀ u, S.code.accepts u = true → P.before (one u) terminal = true)
    {a b : α} (hab : a ≤ b)
    (e : ((· < ·) : Set.Icc a b → Set.Icc a b → Prop) ≃r PointLT (B x)) :
    H terminal (phaseZeroIndex KT (templatePair K0 K1) 0
      (e ⟨b,hab,le_rfl⟩).val x) = 1 ↔
        AFHarrisonBlockLength.BoundedInterval a b (orderType S) :=
  (terminal_reads_removed S K0 K1 KT hh hL terminal x hT hBase hAbove e
    ⟨b,hab,le_rfl⟩).trans (closed_endpoint_removed_for_computable_bound S _ rfl hab)

end AFRemovalPhaseOne

#print axioms AFRemovalPhaseOne.address_comp
#print axioms AFRemovalPhaseOne.inputs_exist
#print axioms AFRemovalPhaseOne.body_eval
#print axioms AFRemovalPhaseOne.phaseOne_dom
#print axioms AFRemovalPhaseOne.phaseOne_jump_zero
#print axioms AFRemovalPhaseOne.phaseOne_hierarchy
#print axioms AFRemovalPhaseOne.phaseOne_reads_row
#print axioms AFRemovalPhaseOne.residualMin_iff_isLeast_compl
#print axioms AFRemovalPhaseOne.twoPhase_rows
#print axioms AFRemovalPhaseOne.terminal_inputs_exist
#print axioms AFRemovalPhaseOne.terminal_reads_removed
#print axioms AFRemovalPhaseOne.terminal_closed_bound
