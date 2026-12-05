import FreeBasisRefinement

/-! Actual checked stage extensions from supplied integer coordinates in a finite free kernel basis. -/
namespace AFFreeBasisWitness

open Matrix AFEffectiveScaled AFEffectiveBratteli AFStageExtension AFStageScheduler
open AFRelationQueue AFPureRefinement AFFreeBasisRefinement
open scoped BigOperators

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α]

def rowName {k : ℕ} (d pad : ℕ) (B : Fin k → ℕ) : Row k → ℕ
  | .inl j => if j = 0 then anchor α d else scaleCode α (anchor α d) pad
  | .inr (.inl j) => addCode α (anchor α d) (B j)
  | .inr (.inr j) => addCode α (anchor α d) (negCode α (B j))

theorem rowName_value (p : ℕ → ℕ) {k : ℕ} (d pad : ℕ) (B : Fin k → ℕ) (j : Row k) :
    value α p (rowName α d pad B j) =
      rowValue pad (value α p (anchor α d)) (fun l ↦ value α p (B l)) j := by
  cases j with
  | inl i => by_cases hi : i = 0 <;> simp [rowName, rowValue, hi, scaleCode_correct]
  | inr i => cases i <;> simp [rowName, rowValue, add_correct, neg_correct, sub_eq_add_neg]

theorem anchor_raise (p : ℕ → ℕ) (d e : ℕ) :
    (3^e : ℕ) • value α p (anchor α (d+e)) = value α p (anchor α d) := by
  apply Prod.ext
  · apply Subtype.ext
    change AFTraceKernel.traceQ ((3^e : ℕ) • value α p (anchor α (d+e))) =
      AFTraceKernel.traceQ (value α p (anchor α d))
    rw [map_nsmul, nsmul_eq_mul, anchor_trace, anchor_trace, pow_add]
    push_cast
    have hd : (3 : ℚ)^d ≠ 0 := pow_ne_zero _ (by decide)
    have he : (3 : ℚ)^e ≠ 0 := pow_ne_zero _ (by decide)
    field_simp [hd, he]
  · change (3^e : ℕ) • (value α p (anchor α (d+e))).2 =
      (value α p (anchor α d)).2
    rw [anchor_kernel, anchor_kernel, nsmul_zero]

theorem exact_expansion (p : ℕ → ℕ) {k : ℕ} (d e pad : ℕ) (B : Fin k → ℕ)
    (hpad : 2*k+1+pad = 3^e) (A : ℤ) (b : Fin k → ℤ) :
    (∑ j, cut A b j • value α p (rowName α (d+e) pad B j)) =
      A • value α p (anchor α d) + ∑ l, b l • value α p (B l) := by
  simp_rw [rowName_value]
  rw [reconstruct, hpad, mul_zsmul, natCast_zsmul, anchor_raise]

theorem row_trace_pos (p : ℕ → ℕ) {k : ℕ} (d pad : ℕ) (B : Fin k → ℕ) (j : Row k)
    (hpad : 0 < pad) (hB : ∀ l, AFTraceKernel.traceQ (value α p (B l)) = 0) :
    0 < AFTraceKernel.traceQ (value α p (rowName α d pad B j)) := by
  rw [rowName_value]
  cases j with
  | inl i =>
    by_cases hi : i = 0
    · simpa only [rowValue, ite_eq_left hi] using anchor_pos α p d
    · rw [rowValue, ite_eq_right hi, map_nsmul, nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hpad) (anchor_pos α p d)
  | inr i =>
    cases i <;> simpa only [rowValue, map_add, map_sub, hB, add_zero, sub_zero] using anchor_pos α p d

theorem cut_nonneg {k : ℕ} {A : ℤ} {b : Fin k → ℤ} (h : load b ≤ A) (j : Row k) :
    0 ≤ cut A b j := by
  have he := cut_pos (by omega : load b < A+1) j
  have hc : cut (A+1) b j = cut A b j + 1 := by
    cases j with
    | inl i =>
      by_cases hi : i = 0
      · simp only [cut, ite_eq_left hi]
        omega
      · simp only [cut, ite_eq_right hi]
    | inr i =>
      cases i with
      | inl l =>
        simp only [cut]
        omega
      | inr l => rfl
  omega

def newDim {k : ℕ} (old : StageCode) (C : Fin old.length → Row k → ℤ) (j : Row k) : ℕ :=
  ∑ i, (C i j).toNat * dims old i

abbrev newStage {k : ℕ} (old : StageCode) (C : Fin old.length → Row k → ℤ)
    (namesR : Row k → ℕ) : StageCode :=
  List.ofFn (fun j : Fin (2+(k+k)) ↦
    (newDim old C ((rowEquiv k).symm j), namesR ((rowEquiv k).symm j)))

def rows {k : ℕ} {old : StageCode} {C : Fin old.length → Row k → ℤ} {N : Row k → ℕ} :
    Fin (newStage old C N).length ≃ Row k :=
  (finCongr (by simp [newStage])).trans (rowEquiv k).symm

theorem stage_values {k : ℕ} (old : StageCode) (C : Fin old.length → Row k → ℤ) (N : Row k → ℕ)
    (j : Fin (newStage old C N).length) :
    dims (newStage old C N) j = newDim old C (rows j) ∧
    names (newStage old C N) j = N (rows j) := by
  simp [dims, names, newStage, rows, Fin.cast, List.get_eq_getElem]

def newMatrix {k : ℕ} (old : StageCode) (C : Fin old.length → Row k → ℤ) (N : Row k → ℕ) :
    Mult (newStage old C N).length old.length :=
  fun j i ↦ (C i (rows j)).toNat

theorem dimension_equation {k : ℕ} (old : StageCode) (C : Fin old.length → Row k → ℤ)
    (N : Row k → ℕ) :
    AFBratteli.UnitalDims (dims old) (dims (newStage old C N)) (newMatrix old C N) := by
  funext j
  rw [(stage_values old C N j).1]
  rfl

theorem ambient_columns (p : ℕ → ℕ) {k : ℕ} (old : StageCode)
    (C : Fin old.length → Row k → ℤ) (N : Row k → ℕ)
    (hpos : ∀ i j, 0 < C i j)
    (he : ∀ i, (∑ j, C i j • value α p (N j)) = value α p (names old i)) :
    ∀ i, (∑ j, newMatrix old C N j i • value α p (names (newStage old C N) j)) =
      value α p (names old i) := by
  intro i
  simp_rw [newMatrix, (stage_values old C N _).2, ← natCast_zsmul,
    Int.toNat_of_nonneg (hpos i _).le]
  exact (Equiv.sum_comp (rows (old := old) (C := C) (N := N))
    (fun j ↦ C i j • value α p (N j))).trans (he i)

theorem link_from_rows (p : ℕ → ℕ) {k : ℕ} (old : StageCode)
    (C : Fin old.length → Row k → ℤ) (N : Row k → ℕ)
    (hpos : ∀ i j, 0 < C i j)
    (he : ∀ i, (∑ j, C i j • value α p (N j)) = value α p (names old i)) :
    LinkOK α p old (newStage old C N) (newMatrix old C N) := by
  have hc := ambient_columns α p old C N hpos he
  refine ⟨⟨dimension_equation old C N, ?_, ?_, ?_⟩, hc⟩
  · funext i
    have h := congrArg AFTraceKernel.traceQ (hc i)
    simp only [map_sum, map_nsmul, nsmul_eq_mul] at h
    change (∑ j, traceCode α (names (newStage old C N) j) * (newMatrix old C N j i : ℚ)) =
      traceCode α (names old i)
    simpa only [mul_comm, trace_correct α p] using h
  · ext j _
    exact j.elim0
  · intro i
    let e := rows (old := old) (C := C) (N := N)
    exact ⟨e.symm (.inl 0), Int.pos_iff_toNat_pos.mp (hpos i _)⟩

noncomputable def rankValue (p : ℕ → ℕ) (s : StageCode) (v : AFRelationQueue.Vector s) : Model α p :=
  ∑ j, v j • value α p (names s j)

theorem rankValue_step (p : ℕ → ℕ) {old new : StageCode} (m : Mult new.length old.length)
    (h : ∀ i, (∑ j, m j i • value α p (names new j)) = value α p (names old i))
    (x : AFRelationQueue.Vector old) :
    rankValue α p new (intMatrix m *ᵥ x) = rankValue α p old x := by
  let g := fun j ↦ value α p (names new j)
  change (∑ j, (∑ i, (m j i : ℤ) * x i) • g j) = ∑ i, x i • value α p (names old i)
  calc
    _ = ∑ j, ∑ i, x i • (m j i • g j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm, mul_zsmul, natCast_zsmul]
    _ = ∑ i, x i • (∑ j, m j i • g j) := by
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact h i

theorem stage_nonempty (p : ℕ → ℕ) (old : StageCode) (h : StageOK α p old) :
    Nonempty (Fin old.length) := by
  cases old with
  | nil =>
    have e : AFTraceKernel.traceQ (∑ j : Fin ([] : StageCode).length,
        dims [] j • value α p (names [] j)) = AFTraceKernel.traceQ (AFTraceKernel.unit : Model α p) :=
      congrArg AFTraceKernel.traceQ h.2
    rw [AFTraceKernel.traceQ_unit] at e
    have hz : (∑ j : Fin ([] : StageCode).length, dims [] j • value α p (names [] j)) = 0 := by simp
    rw [hz, map_zero] at e
    exact (zero_ne_one e).elim
  | cons x xs => exact ⟨⟨0, Nat.succ_pos _⟩⟩

theorem new_stage_ok (p : ℕ → ℕ) {k : ℕ} (old : StageCode)
    (C : Fin old.length → Row k → ℤ) (N : Row k → ℕ)
    (ho : StageOK α p old) (hpos : ∀ i j, 0 < C i j)
    (ht : ∀ j, 0 < AFTraceKernel.traceQ (value α p (N j)))
    (hc : LinkOK α p old (newStage old C N) (newMatrix old C N)) :
    StageOK α p (newStage old C N) := by
  constructor
  · intro j
    rw [(stage_values old C N j).1, (stage_values old C N j).2]
    obtain ⟨i⟩ := stage_nonempty α p old ho
    refine ⟨lt_of_lt_of_le (Nat.mul_pos (Int.pos_iff_toNat_pos.mp (hpos i (rows j))) (ho.1 i).1) ?_, ht _⟩
    exact Finset.single_le_sum (f := fun i ↦ (C i (rows j)).toNat * dims old i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  · let v : AFRelationQueue.Vector old := fun i ↦ dims old i
    have hv := rankValue_step α p (newMatrix old C N) hc.2 v
    have hn : intMatrix (newMatrix old C N) *ᵥ v = (fun j ↦ (dims (newStage old C N) j : ℤ)) := by
      funext j
      have hm := RingHom.map_mulVec (Nat.castRingHom ℤ) (newMatrix old C N) (dims old) j
      change (↑(((newMatrix old C N) *ᵥ dims old) j) : ℤ) =
        (intMatrix (newMatrix old C N) *ᵥ v) j at hm
      rw [← hm, congrFun (dimension_equation old C N) j]
    rw [hn] at hv
    simpa only [rankValue, v, natCast_zsmul, ho.2] using hv

theorem ledger_value {p : ℕ → ℕ} {rq : Requests} {s : StageCode} {n : ℕ}
    (path : Path α p rq s n) (o : Origin s) (ho : o ∈ ledger α path)
    (v : AFRelationQueue.Vector o.stage) :
    rankValue α p s (o.matrix *ᵥ v) = rankValue α p o.stage v := by
  induction path with
  | start st _ =>
    have he : o = identityOrigin st := List.mem_singleton.mp ho
    subst o
    change AFRelationQueue.Vector st at v
    change rankValue α p st ((1 : Matrix (Fin st.length) (Fin st.length) ℤ) *ᵥ v) = rankValue α p st v
    rw [Matrix.one_mulVec]
  | step prev f h ih =>
    rcases List.mem_cons.mp ho with he | he
    · subst o
      change AFRelationQueue.Vector f.candidate.1 at v
      change rankValue α p f.candidate.1 ((1 : Matrix (Fin f.candidate.1.length) (Fin f.candidate.1.length) ℤ) *ᵥ v) =
        rankValue α p f.candidate.1 v
      rw [Matrix.one_mulVec]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      change AFRelationQueue.Vector u.stage at v
      change rankValue α p f.candidate.1 ((intMatrix f.matrix * u.matrix) *ᵥ v) = rankValue α p u.stage v
      rw [← Matrix.mulVec_mulVec, rankValue_step α p f.matrix h.2.2.2.2]
      exact ih u hu v

def coverageParts {k : ℕ} (old : StageCode) (C : Fin old.length → Row k → ℤ)
    (N : Row k → ℕ) (rs : Request) (R : Fin rs.length → Row k → ℤ) : Coeff :=
  List.ofFn (fun i : Fin rs.length ↦ List.ofFn (fun j : Fin (newStage old C N).length ↦
    ((R i (rows j)).toNat, (-R i (rows j)).toNat)))

theorem coverage_parts (p : ℕ → ℕ) {k : ℕ} (old : StageCode)
    (C : Fin old.length → Row k → ℤ) (N : Row k → ℕ) (rs : Request)
    (R : Fin rs.length → Row k → ℤ)
    (he : ∀ i, (∑ j, R i j • value α p (N j)) = value α p (rs.get i).2)
    (hp : ∀ i, (rs.get i).1 = true → ∀ j, 0 ≤ R i j) :
    Covers α p (newStage old C N) rs (coverageParts old C N rs R) := by
  intro i
  have hc (j : Fin (newStage old C N).length) :
      coeff (coverageParts old C N rs R) i j = ((R i (rows j)).toNat, (-R i (rows j)).toNat) := by
    have hj : j.val < 2+(k+k) := by simpa only [newStage, List.length_ofFn] using j.isLt
    simp [coeff, coverageParts, List.getD_eq_getElem?_getD, i.isLt, hj, Fin.cast]
  constructor
  · intro hi j
    rw [hc]
    exact Int.toNat_of_nonpos (neg_nonpos.mpr (hp i hi _))
  · simp_rw [hc, (stage_values old C N _).2]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j : Fin (newStage old C N).length, R i (rows j) • value α p (N (rows j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← sub_zsmul, Int.toNat_sub_toNat_neg]
      _ = _ := (Equiv.sum_comp (rows (old := old) (C := C) (N := N)) (fun j ↦ R i j • value α p (N j))).trans (he i)

/-- Finite exact coordinates; basis extraction is outside the statement. -/
structure Coordinates (old : StageCode) (rs : Request) (k : ℕ) where
  d : ℕ
  basis : Fin k → ℕ
  oldA : Fin old.length → ℤ
  oldB : Fin old.length → Fin k → ℤ
  reqA : Fin rs.length → ℤ
  reqB : Fin rs.length → Fin k → ℤ

def Coordinates.Exact (p : ℕ → ℕ) {old : StageCode} {rs : Request} {k : ℕ}
    (D : Coordinates old rs k) : Prop :=
  (∀ j, AFTraceKernel.traceQ (value α p (D.basis j)) = 0) ∧
  (∀ b : Fin k → ℤ, (∑ j, b j • value α p (D.basis j)) = 0 → b = 0) ∧
  (∀ i, D.oldA i • value α p (anchor α D.d) + ∑ j, D.oldB i j • value α p (D.basis j) =
    value α p (names old i)) ∧
  (∀ i, D.reqA i • value α p (anchor α D.d) + ∑ j, D.reqB i j • value α p (D.basis j) =
    value α p (rs.get i).2) ∧
  (∀ i, (rs.get i).1 = true → AFTraceKernel.Pos (value α p (rs.get i).2))

def loadN {k : ℕ} (b : Fin k → ℤ) : ℕ := ∑ j, (b j).natAbs

theorem load_cast {k : ℕ} (b : Fin k → ℤ) : (loadN b : ℤ) = load b := by
  simp [loadN, load]

def Coordinates.large {old : StageCode} {rs : Request} {k : ℕ} (D : Coordinates old rs k) : ℕ :=
  (∑ i, loadN (D.oldB i)) + ∑ i, loadN (D.reqB i)

def padding (k : ℕ) : ℕ := (3 : ℕ)^(2*k+1) - (2*k+1)

theorem padding_pos (k : ℕ) : 0 < padding k :=
  Nat.sub_pos_of_lt (Nat.lt_pow_self (by decide : 1 < 3))

theorem padding_exact (k : ℕ) : 2*k+1+padding k = (3 : ℕ)^(2*k+1) :=
  Nat.add_sub_of_le (Nat.lt_pow_self (by decide : 1 < 3)).le

def oldCuts {old : StageCode} {rs : Request} {k : ℕ} (D : Coordinates old rs k)
    (i : Fin old.length) : Row k → ℤ :=
  cut ((((3 : ℕ)^D.large : ℕ) : ℤ) * D.oldA i) (D.oldB i)

def reqCuts {old : StageCode} {rs : Request} {k : ℕ} (D : Coordinates old rs k)
    (i : Fin rs.length) : Row k → ℤ :=
  cut ((((3 : ℕ)^D.large : ℕ) : ℤ) * D.reqA i) (D.reqB i)

def newNames {old : StageCode} {rs : Request} {k : ℕ} (D : Coordinates old rs k) : Row k → ℕ :=
  rowName α (D.d + D.large + (2*k+1)) (padding k) D.basis

private theorem load_lt_power {k : ℕ} (b : Fin k → ℤ) (T : ℕ) (hb : loadN b ≤ T) :
    load b < ((3 : ℕ)^T : ℕ) := by
  rw [← load_cast]
  exact_mod_cast hb.trans_lt (Nat.lt_pow_self (by decide : 1 < 3))

private theorem coordinate_trace (p : ℕ → ℕ) {k : ℕ} (d : ℕ) (B : Fin k → ℕ)
    (hB : ∀ j, AFTraceKernel.traceQ (value α p (B j)) = 0) (A : ℤ) (b : Fin k → ℤ) :
    AFTraceKernel.traceQ (A • value α p (anchor α d) + ∑ j, b j • value α p (B j)) =
      (A : ℚ) * AFTraceKernel.traceQ (value α p (anchor α d)) := by
  simp only [map_add, map_sum, map_zsmul, zsmul_eq_mul, hB, mul_zero, Finset.sum_const_zero, add_zero]

theorem oldCuts_pos (p : ℕ → ℕ) {old : StageCode} {rs : Request} {k : ℕ}
    (D : Coordinates old rs k) (h : D.Exact α p) (ho : StageOK α p old) :
    ∀ i j, 0 < oldCuts D i j := by
  intro i j
  have hq := (ho.1 i).2
  rw [← h.2.2.1 i, coordinate_trace α p D.d D.basis h.1] at hq
  have ha : 0 < D.oldA i := by
    have hh := (mul_pos_iff.mp hq).elim And.left (fun t ↦ ((anchor_pos α p D.d).not_gt t.2).elim)
    exact_mod_cast hh
  apply cut_pos _ j
  have hl : loadN (D.oldB i) ≤ D.large :=
    (Finset.single_le_sum (f := fun l ↦ loadN (D.oldB l))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  have hM : (0 : ℤ) ≤ ((3 : ℕ)^D.large : ℕ) := by positivity
  exact (load_lt_power (D.oldB i) D.large hl).trans_le
    (le_mul_of_one_le_right hM (by omega))

theorem reqCuts_nonneg (p : ℕ → ℕ) {old : StageCode} {rs : Request} {k : ℕ}
    (D : Coordinates old rs k) (h : D.Exact α p) (i : Fin rs.length)
    (hi : (rs.get i).1 = true) (j : Row k) : 0 ≤ reqCuts D i j := by
  rcases (AFTraceKernel.cone _).mp (h.2.2.2.2 i hi) with hz | hz
  · rw [← h.2.2.2.1 i] at hz
    have ht := congrArg AFTraceKernel.traceQ hz
    rw [coordinate_trace α p D.d D.basis h.1, map_zero] at ht
    have ha : D.reqA i = 0 := by
      have he := (mul_eq_zero.mp ht).resolve_right (anchor_pos α p D.d).ne'
      exact_mod_cast he
    rw [ha, zero_zsmul, zero_add] at hz
    have hb := h.2.1 _ hz
    cases j with
    | inl l => simp [reqCuts, ha, hb, cut]
    | inr l => cases l <;> simp [reqCuts, ha, hb, cut]
  · rw [← h.2.2.2.1 i, coordinate_trace α p D.d D.basis h.1] at hz
    have ha : 0 < D.reqA i := by
      have hh := (mul_pos_iff.mp hz).elim And.left (fun t ↦ ((anchor_pos α p D.d).not_gt t.2).elim)
      exact_mod_cast hh
    apply cut_nonneg _ j
    have hl : loadN (D.reqB i) ≤ D.large :=
      (Finset.single_le_sum (f := fun l ↦ loadN (D.reqB l))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    have hM : (0 : ℤ) ≤ ((3 : ℕ)^D.large : ℕ) := by positivity
    exact (load_lt_power (D.reqB i) D.large hl).le.trans
      (le_mul_of_one_le_right hM (by omega))

private theorem expanded (p : ℕ → ℕ) {old : StageCode} {rs : Request} {k : ℕ}
    (D : Coordinates old rs k) (A : ℤ) (b : Fin k → ℤ) :
    (∑ j, cut ((((3 : ℕ)^D.large : ℕ) : ℤ) * A) b j • value α p (newNames α D j)) =
      A • value α p (anchor α D.d) + ∑ l, b l • value α p (D.basis l) := by
  simp only [newNames]
  rw [exact_expansion α p (D.d+D.large) (2*k+1) (padding k) D.basis (padding_exact k),
    mul_comm (((3 : ℕ)^D.large : ℕ) : ℤ) A, mul_zsmul, natCast_zsmul, anchor_raise]

theorem literal_killing {p : ℕ → ℕ} {rq : Requests} {old : StageCode} {n k : ℕ}
    (path : Path α p rq old n) (rel : Relations) (D : Coordinates old (batch rq (n+1)) k)
    (h : D.Exact α p) :
    Kills α p rel (ledger α path) (n+1) (newMatrix old (oldCuts D) (newNames α D)) := by
  intro o ho i _ hz
  let v := o.matrix *ᵥ rel o.stage i
  have hv : rankValue α p old v = 0 := (ledger_value α path o ho _).trans hz
  simp only [rankValue, ← h.2.2.1] at hv
  obtain ⟨ha,hb⟩ := zero_coordinates AFTraceKernel.traceQ (value α p (anchor α D.d))
    (fun j ↦ value α p (D.basis j)) (anchor_pos α p D.d) h.1 h.2.1 v D.oldA D.oldB hv
  let M : ℤ := (((3 : ℕ)^D.large : ℕ) : ℤ)
  have hA : (∑ i, v i * (M * D.oldA i)) = 0 := calc
    _ = M * ∑ i, v i * D.oldA i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ = 0 := by rw [ha, mul_zero]
  have hc := oldCuts_pos α p D h (path_stageOK α path)
  funext j
  change ((intMatrix (newMatrix old (oldCuts D) (newNames α D)) * o.matrix) *ᵥ rel o.stage i) j = 0
  rw [← Matrix.mulVec_mulVec]
  change (∑ l, ((oldCuts D l (rows j)).toNat : ℤ) * v l) = 0
  simp_rw [Int.toNat_of_nonneg (hc _ (rows j)).le, mul_comm _ (v _)]
  exact cut_zero v (fun l ↦ M * D.oldA l) D.oldB hA hb (rows j)

def witness {old : StageCode} {rs : Request} {k : ℕ} (D : Coordinates old rs k) : Found old :=
  ⟨(newStage old (oldCuts D) (newNames α D),
      coverageParts old (oldCuts D) (newNames α D) rs (reqCuts D)),
    newMatrix old (oldCuts D) (newNames α D)⟩

/-- Explicit executable Joint witness under the supplied finite free-basis
coordinates and exact request positivity. No effective basis extraction or
analytic realization is used. -/
theorem free_basis_joint {p : ℕ → ℕ} {rq : Requests} {old : StageCode} {n k : ℕ}
    (path : Path α p rq old n) (rel : Relations) (D : Coordinates old (batch rq (n+1)) k)
    (h : D.Exact α p) : Joint α p rq rel path (witness α D) := by
  have ho := path_stageOK α path
  have hc := oldCuts_pos α p D h ho
  have hl := link_from_rows α p old (oldCuts D) (newNames α D) hc
    (fun i ↦ (expanded α p D (D.oldA i) (D.oldB i)).trans (h.2.2.1 i))
  have ht : ∀ j, 0 < AFTraceKernel.traceQ (value α p (newNames α D j)) :=
    fun j ↦ row_trace_pos α p _ _ D.basis j (padding_pos k) h.1
  exact ⟨⟨ho, new_stage_ok α p old (oldCuts D) (newNames α D) ho hc ht hl,
    coverage_parts α p old (oldCuts D) (newNames α D) _ (reqCuts D)
      (fun i ↦ (expanded α p D (D.reqA i) (D.reqB i)).trans (h.2.2.2.1 i))
      (reqCuts_nonneg α p D h), hl⟩, literal_killing α path rel D h⟩

private def demoP := AFEffectiveTree.primeLabels
private def demoH : ℕ := Encodable.encode (((0,0),
  Encodable.encode ([(1, .inl (AFEffectiveTree.root, 0))] : AFEffectiveTree.Word ℕ)) : Raw)
private def demoOld : StageCode := AFPairedRefinement.pairedStage ℕ 0 demoH
private def demoReq : Request := [(true, addCode ℕ (anchor ℕ 1) demoH)]
private def demoD : Coordinates demoOld demoReq 1 :=
  ⟨1, (fun _ ↦ demoH), (fun _ ↦ 1),
    (fun i _ ↦ if i.val=0 then 1 else if i.val=1 then -1 else 0),
    (fun _ ↦ 1), (fun _ _ ↦ 1)⟩
private def demoW := witness ℕ demoD
private def demoRel : Relations := fun _ _ j ↦ if j.val < 2 then 1 else -2

#guard !(isZero ℕ demoP demoH)
#guard decide (stageTest ℕ demoP demoOld)
#guard decide (∀ j, 0 < dims demoW.candidate.1 j)
#guard decide (∀ j : Fin demoW.candidate.1.length, (coeff demoW.candidate.2 0 j).2 = 0)
#guard good (linkProblem ℕ demoOld demoW.candidate.1) demoW.matrix
#guard decide (∀ j, 0 < traceCode ℕ (names demoW.candidate.1 j))
#guard zeroTest ℕ demoP demoOld (demoRel demoOld 0)
#guard queueCheck ℕ demoP demoRel [identityOrigin demoOld] 1 demoW.matrix

#print axioms anchor_raise
#print axioms exact_expansion
#print axioms ambient_columns
#print axioms link_from_rows
#print axioms rankValue_step
#print axioms new_stage_ok
#print axioms ledger_value
#print axioms coverage_parts
#print axioms oldCuts_pos
#print axioms reqCuts_nonneg
#print axioms literal_killing
#print axioms free_basis_joint

end AFFreeBasisWitness
