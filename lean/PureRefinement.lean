import RelationQueue

/-! Explicit one-block refinements on the pure-trace part of the strict split group. -/
namespace AFPureRefinement

open Matrix AFEffectiveScaled AFEffectiveBratteli AFStageExtension AFStageScheduler AFRelationQueue
open scoped BigOperators

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α]

def anchor (d : ℕ) : ℕ :=
  Encodable.encode (((1,d), AFEffectiveTree.indexZero α) : Raw)

theorem anchor_trace (p : ℕ → ℕ) (d : ℕ) :
    AFTraceKernel.traceQ (value α p (anchor α d)) = 1 / (3 : ℚ)^d := by
  rw [← trace_correct α p, traceCode, anchor, decode_encode]
  simp [q]

theorem anchor_kernel (p : ℕ → ℕ) (d : ℕ) : (value α p (anchor α d)).2 = 0 := by
  rw [value, anchor, decode_encode]
  exact AFEffectiveTree.indexZero_correct p

theorem anchor_pos (p : ℕ → ℕ) (d : ℕ) :
    0 < AFTraceKernel.traceQ (value α p (anchor α d)) := by
  rw [anchor_trace]
  positivity

abbrev oneStage (d : ℕ) : StageCode := [(3^d, anchor α d)]

theorem oneStageOK (p : ℕ → ℕ) (d : ℕ) : StageOK α p (oneStage α d) := by
  constructor
  · intro j
    change Fin 1 at j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact ⟨by change 0 < (3 : ℕ)^d; positivity, anchor_pos α p d⟩
  · change (∑ j : Fin 1, dims (oneStage α d) j • value α p (names (oneStage α d) j)) = AFTraceKernel.unit
    rw [Fin.sum_univ_one]
    change (3^d : ℕ) • value α p (anchor α d) = AFTraceKernel.unit
    apply Prod.ext
    · apply Subtype.ext
      change AFTraceKernel.traceQ ((3^d : ℕ) • value α p (anchor α d)) = 1
      rw [map_nsmul, nsmul_eq_mul, anchor_trace]
      push_cast
      exact mul_div_cancel₀ _ (pow_ne_zero _ (by decide))
    · change (3^d : ℕ) • (value α p (anchor α d)).2 = 0
      rw [anchor_kernel, nsmul_zero]

/-- A canonical validated initial scheduler state, with one unit block. -/
def initial (p : ℕ → ℕ) (rq : Requests) : State α p rq :=
  ⟨oneStage α 0, 0, 0, .start _ (oneStageOK α p 0)⟩

def exponent (n : ℕ) : ℕ := (decode α n).1.2

def numeratorAt (d n : ℕ) : ℤ :=
  (decode α n).1.1 * (3 : ℤ)^(d-exponent α n)

theorem numerator_trace (p : ℕ → ℕ) (d n : ℕ) (hd : exponent α n ≤ d) :
    (numeratorAt α d n : ℚ) * AFTraceKernel.traceQ (value α p (anchor α d)) =
      AFTraceKernel.traceQ (value α p n) := by
  rw [anchor_trace, ← trace_correct α p n]
  unfold numeratorAt traceCode q
  push_cast
  have hsplit : (3 : ℚ)^d = (3 : ℚ)^(exponent α n) * 3^(d-exponent α n) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  rw [hsplit]
  change ((↑(decode α n).1.1 : ℚ) * 3^(d-exponent α n)) *
      (1 / (3^(exponent α n) * 3^(d-exponent α n))) =
    (↑(decode α n).1.1 : ℚ) / 3^(exponent α n)
  have h₁ : (3 : ℚ)^(exponent α n) ≠ 0 := pow_ne_zero _ (by decide)
  have h₂ : (3 : ℚ)^(d-exponent α n) ≠ 0 := pow_ne_zero _ (by decide)
  field_simp [h₁, h₂]

def IsPure (p : ℕ → ℕ) (n : ℕ) : Prop := (value α p n).2 = 0

theorem pure_numerator (p : ℕ → ℕ) (d n : ℕ) (hd : exponent α n ≤ d)
    (hpure : IsPure α p n) :
    (numeratorAt α d n) • value α p (anchor α d) = value α p n := by
  apply Prod.ext
  · apply Subtype.ext
    change AFTraceKernel.traceQ (numeratorAt α d n • value α p (anchor α d)) =
      AFTraceKernel.traceQ (value α p n)
    rw [map_zsmul, zsmul_eq_mul, numerator_trace α p d n hd]
  · change (numeratorAt α d n) • (value α p (anchor α d)).2 = (value α p n).2
    rw [anchor_kernel, zsmul_zero]
    exact hpure.symm

theorem numerator_pos (p : ℕ → ℕ) (d n : ℕ) (hd : exponent α n ≤ d)
    (hp : 0 < AFTraceKernel.traceQ (value α p n)) : 0 < numeratorAt α d n := by
  rw [← numerator_trace α p d n hd] at hp
  have hq : (0 : ℚ) < numeratorAt α d n :=
    (mul_pos_iff.mp hp).elim And.left (fun h ↦ ((anchor_pos α p d).not_gt h.2).elim)
  exact_mod_cast hq

theorem numerator_nonneg (p : ℕ → ℕ) (d n : ℕ) (hd : exponent α n ≤ d)
    (hp : AFTraceKernel.Pos (value α p n)) : 0 ≤ numeratorAt α d n := by
  rcases (AFTraceKernel.cone _).1 hp with hz | hz
  · have h := numerator_trace α p d n hd
    rw [hz, map_zero] at h
    have hzero := (mul_eq_zero.mp h).resolve_right (anchor_pos α p d).ne'
    exact_mod_cast hzero.ge
  · exact (numerator_pos α p d n hd hz).le

def rankTrace (s : StageCode) (v : AFRelationQueue.Vector s) : ℚ :=
  ∑ j, (v j : ℚ) * traceCode α (names s j)

theorem rankTrace_value (p : ℕ → ℕ) (s : StageCode) (v : AFRelationQueue.Vector s) :
    rankTrace α s v = AFTraceKernel.traceQ (∑ j, v j • value α p (names s j)) := by
  simp only [rankTrace, map_sum, map_zsmul, zsmul_eq_mul, trace_correct α p]

theorem link_trace {old new : StageCode} (m : Mult new.length old.length)
    (hw : AFBratteli.pullWeights m (fun j ↦ traceCode α (names new j)) =
      (fun i ↦ traceCode α (names old i))) (v : AFRelationQueue.Vector old) :
    rankTrace α new (intMatrix m *ᵥ v) = rankTrace α old v := by
  have castMatrix : (intMatrix m).map (Int.castRingHom ℚ) =
      m.map (Nat.castRingHom ℚ) := by ext j i; simp [intMatrix]
  have castVec : (fun j ↦ ((intMatrix m *ᵥ v) j : ℚ)) =
      (m.map (Nat.castRingHom ℚ)) *ᵥ (fun i ↦ (v i : ℚ)) := by
    rw [← castMatrix]
    exact funext (RingHom.map_mulVec (Int.castRingHom ℚ) (intMatrix m) v)
  let w := fun j ↦ traceCode α (names new j)
  change (∑ j, ((intMatrix m *ᵥ v) j : ℚ) * w j) = _
  rw [show (∑ j, ((intMatrix m *ᵥ v) j : ℚ) * w j) =
      w ⬝ᵥ (fun j ↦ ((intMatrix m *ᵥ v) j : ℚ)) from
    Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)]
  rw [castVec, Matrix.dotProduct_mulVec]
  change AFBratteli.pullWeights m w ⬝ᵥ (fun i ↦ (v i : ℚ)) = _
  rw [hw]
  exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)

theorem ledger_trace {p : ℕ → ℕ} {rq : Requests} {s : StageCode} {n : ℕ}
    (path : Path α p rq s n) (o : Origin s) (ho : o ∈ ledger α path)
    (v : AFRelationQueue.Vector o.stage) :
    rankTrace α s (o.matrix *ᵥ v) = rankTrace α o.stage v := by
  induction path with
  | start st _ =>
    have he : o = identityOrigin st := List.mem_singleton.mp ho
    subst o
    change AFRelationQueue.Vector st at v
    change rankTrace α st ((1 : Matrix (Fin st.length) (Fin st.length) ℤ) *ᵥ v) =
      rankTrace α st v
    rw [Matrix.one_mulVec]
  | step prev f h ih =>
    rcases List.mem_cons.mp ho with he | he
    · subst o
      change AFRelationQueue.Vector f.candidate.1 at v
      change rankTrace α f.candidate.1 ((1 : Matrix (Fin f.candidate.1.length) (Fin f.candidate.1.length) ℤ) *ᵥ v) =
        rankTrace α f.candidate.1 v
      rw [Matrix.one_mulVec]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      change AFRelationQueue.Vector u.stage at v
      change rankTrace α f.candidate.1 ((intMatrix f.matrix * u.matrix) *ᵥ v) = rankTrace α u.stage v
      rw [← Matrix.mulVec_mulVec, link_trace α f.matrix h.2.2.2.1.2.1]
      exact ih u hu v

theorem rankTrace_one_injective (p : ℕ → ℕ) (d : ℕ) :
    Function.Injective (rankTrace α (oneStage α d)) := by
  intro x y h
  change (∑ j : Fin 1, (x j : ℚ) * traceCode α (names (oneStage α d) j)) =
    (∑ j : Fin 1, (y j : ℚ) * traceCode α (names (oneStage α d) j)) at h
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  change (x 0 : ℚ) * traceCode α (anchor α d) = (y 0 : ℚ) * traceCode α (anchor α d) at h
  rw [trace_correct α p] at h
  have hzero := (anchor_pos α p d).ne'
  have he : (x 0 : ℚ) = (y 0 : ℚ) := mul_right_cancel₀ hzero h
  funext j
  change Fin 1 at j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hj]
  exact_mod_cast he

def bound (old : StageCode) (rs : Request) : ℕ :=
  (∑ j, exponent α (names old j)) + ∑ i : Fin rs.length, exponent α (rs.get i).2

theorem old_bound (old : StageCode) (rs : Request) (j : Fin old.length) :
    exponent α (names old j) ≤ bound α old rs :=
  (Finset.single_le_sum
    (f := fun k ↦ exponent α (names old k)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Nat.le_add_right _ _)

theorem req_bound (old : StageCode) (rs : Request) (i : Fin rs.length) :
    exponent α (rs.get i).2 ≤ bound α old rs :=
  (Finset.single_le_sum
    (f := fun k : Fin rs.length ↦ exponent α (rs.get k).2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)

def oneMatrix (old : StageCode) (d : ℕ) : Mult (oneStage α d).length old.length :=
  fun _ i ↦ (numeratorAt α d (names old i)).toNat

def parts (rs : Request) (d : ℕ) : Coeff :=
  List.ofFn fun i : Fin rs.length ↦
    let a := numeratorAt α d (rs.get i).2
    [(a.toNat, (-a).toNat)]

def refinement (old : StageCode) (rs : Request) (d : ℕ) : Found old :=
  ⟨(oneStage α d, parts α rs d), oneMatrix α old d⟩

theorem weight_exact (p : ℕ → ℕ) (old : StageCode) (d : ℕ)
    (ho : StageOK α p old) (hd : ∀ i, exponent α (names old i) ≤ d) :
    AFBratteli.pullWeights (oneMatrix α old d) (fun j ↦ traceCode α (names (oneStage α d) j)) =
      (fun i ↦ traceCode α (names old i)) := by
  funext i
  change (∑ j : Fin 1, traceCode α (anchor α d) *
    ((numeratorAt α d (names old i)).toNat : ℚ)) = traceCode α (names old i)
  rw [Fin.sum_univ_one, mul_comm, trace_correct α p, trace_correct α p]
  have hn : (0 : ℤ) ≤ numeratorAt α d (names old i) :=
    (numerator_pos α p d _ (hd i) (ho.1 i).2).le
  have hc : (((numeratorAt α d (names old i)).toNat : ℕ) : ℚ) =
      (numeratorAt α d (names old i) : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [hc, numerator_trace α p d _ (hd i)]

theorem rankTrace_unit (p : ℕ → ℕ) (s : StageCode) (hs : StageOK α p s) :
    rankTrace α s (fun j ↦ (dims s j : ℤ)) = 1 := by
  rw [rankTrace_value α p]
  simp only [natCast_zsmul, hs.2, AFTraceKernel.traceQ_unit]

theorem unital_exact (p : ℕ → ℕ) (old : StageCode) (d : ℕ)
    (ho : StageOK α p old) (hd : ∀ i, exponent α (names old i) ≤ d) :
    AFBratteli.UnitalDims (dims old) (dims (oneStage α d)) (oneMatrix α old d) := by
  have hw := weight_exact α p old d ho hd
  have hv : intMatrix (oneMatrix α old d) *ᵥ (fun j ↦ (dims old j : ℤ)) =
      (fun j ↦ (dims (oneStage α d) j : ℤ)) := by
    apply rankTrace_one_injective α p d
    rw [link_trace α _ hw, rankTrace_unit α p old ho, rankTrace_unit α p _ (oneStageOK α p d)]
  funext j
  have h := congrFun hv j
  have hz := RingHom.map_mulVec (Nat.castRingHom ℤ) (oneMatrix α old d) (dims old) j
  change (↑(((oneMatrix α old d) *ᵥ dims old) j) : ℤ) =
    (intMatrix (oneMatrix α old d) *ᵥ (fun i ↦ (dims old i : ℤ))) j at hz
  exact_mod_cast hz.trans h

theorem link_exact (p : ℕ → ℕ) (old : StageCode) (d : ℕ)
    (ho : StageOK α p old) (hd : ∀ i, exponent α (names old i) ≤ d)
    (hp : ∀ i, IsPure α p (names old i)) :
    LinkOK α p old (oneStage α d) (oneMatrix α old d) := by
  refine ⟨⟨unital_exact α p old d ho hd, weight_exact α p old d ho hd, ?_, ?_⟩, ?_⟩
  · ext j _
    exact j.elim0
  · intro i
    refine ⟨(0 : Fin 1), ?_⟩
    exact Int.pos_iff_toNat_pos.mp (numerator_pos α p d _ (hd i) (ho.1 i).2)
  · intro i
    change (∑ j : Fin 1, (numeratorAt α d (names old i)).toNat • value α p (anchor α d)) =
      value α p (names old i)
    rw [Fin.sum_univ_one, ← natCast_zsmul, Int.toNat_of_nonneg
      (numerator_pos α p d _ (hd i) (ho.1 i).2).le]
    exact pure_numerator α p d _ (hd i) (hp i)

theorem parts_exact (p : ℕ → ℕ) (rs : Request) (d : ℕ)
    (hd : ∀ i : Fin rs.length, exponent α (rs.get i).2 ≤ d)
    (hp : ∀ i : Fin rs.length, IsPure α p (rs.get i).2)
    (hpos : ∀ i : Fin rs.length, (rs.get i).1 = true → AFTraceKernel.Pos (value α p (rs.get i).2)) :
    Covers α p (oneStage α d) rs (parts α rs d) := by
  intro i
  let a := numeratorAt α d (rs.get i).2
  have hrow (j : Fin (oneStage α d).length) :
      coeff (parts α rs d) i j = (a.toNat, (-a).toNat) := by
    change Fin 1 at j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    simp [a, coeff, parts, List.getD_eq_getElem?_getD, i.isLt]
  constructor
  · intro hf j
    rw [hrow]
    exact Int.toNat_of_nonpos (neg_nonpos.mpr (numerator_nonneg α p d _ (hd i) (hpos i hf)))
  · change ((∑ j : Fin 1, (coeff (parts α rs d) i j).1 • value α p (anchor α d)) -
      (∑ j : Fin 1, (coeff (parts α rs d) i j).2 • value α p (anchor α d))) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hrow, ← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg,
      ← sub_zsmul, Int.toNat_sub_toNat_neg]
    exact pure_numerator α p d _ (hd i) (hp i)

theorem refinement_kills {p : ℕ → ℕ} {rq : Requests} {old : StageCode} {n : ℕ}
    (path : Path α p rq old n) (rel : Relations) (d : ℕ)
    (hd : ∀ i, exponent α (names old i) ≤ d) :
    Kills α p rel (ledger α path) (n+1) (oneMatrix α old d) := by
  intro o ho i _ hh
  apply rankTrace_one_injective α p d
  change rankTrace α (oneStage α d) ((intMatrix (oneMatrix α old d) * o.matrix) *ᵥ rel o.stage i) =
    rankTrace α (oneStage α d) 0
  rw [← Matrix.mulVec_mulVec, link_trace α _ (weight_exact α p old d (path_stageOK α path) hd),
    ledger_trace α path o ho, rankTrace_value, hh, map_zero]
  simp [rankTrace]

/-- An actual joint witness for the pure-trace subcase. The input checks that
old generators and all requests lie on the pure trace axis, and that requests
flagged nonnegative really are positive in the named strict order. -/
theorem pure_joint {p : ℕ → ℕ} {rq : Requests} {old : StageCode} {n : ℕ}
    (path : Path α p rq old n) (rel : Relations)
    (hpold : ∀ i, IsPure α p (names old i))
    (hpreq : ∀ i : Fin (batch rq (n+1)).length, IsPure α p ((batch rq (n+1)).get i).2)
    (hpos : ∀ i : Fin (batch rq (n+1)).length, ((batch rq (n+1)).get i).1 = true →
      AFTraceKernel.Pos (value α p ((batch rq (n+1)).get i).2)) :
    Joint α p rq rel path (refinement α old (batch rq (n+1)) (bound α old (batch rq (n+1)))) := by
  let rs := batch rq (n+1)
  let d := bound α old rs
  have ho := path_stageOK α path
  have hd := old_bound α old rs
  exact ⟨⟨ho, oneStageOK α p d, parts_exact α p rs d (req_bound α old rs) hpreq hpos,
    link_exact α p old d ho hd hpold⟩, refinement_kills α path rel d hd⟩

private def demoP := AFEffectiveTree.primeLabels
private def demoOld : StageCode := [(1,anchor ℕ 1),(2,anchor ℕ 1)]
private def demoReq : Request := [(true,anchor ℕ 2),(false,negCode ℕ (anchor ℕ 1))]
private def demoStream : Requests := fun n ↦ if n = 0 then (true,anchor ℕ 2)
  else (false,negCode ℕ (anchor ℕ 1))
private def demoRel : Relations := fun _ i j ↦ if i = 0 then (if j.val=0 then 1 else -1) else 0

#guard (initial ℕ demoP demoStream).stage.head? == some (1,anchor ℕ 0)
#guard ((refinement ℕ demoOld demoReq 2).candidate.1.head?).map Prod.fst == some 9
#guard ((AFStageScheduler.init ℕ demoP demoStream demoOld).map (fun s ↦
  (tryCandidate ℕ demoP demoStream demoRel s.path
    (refinement ℕ demoOld [(true,anchor ℕ 2)] 2).candidate).isSome)).getD false
#guard queueCheck ℕ demoP demoRel [identityOrigin demoOld] 1 (oneMatrix ℕ demoOld 2)

#print axioms oneStageOK
#print axioms pure_numerator
#print axioms ledger_trace
#print axioms rankTrace_one_injective
#print axioms initial
#print axioms weight_exact
#print axioms unital_exact
#print axioms link_exact
#print axioms parts_exact
#print axioms refinement_kills
#print axioms pure_joint

end AFPureRefinement
