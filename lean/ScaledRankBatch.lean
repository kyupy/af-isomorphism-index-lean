import NamedRankMatching
import CanonicalRankMetricGame

/-! Exact finite group-clock accounting for a whole named rank refinement.
No metric move or AF realization is constructed here. -/
namespace AFPrimeObstruction
namespace ScaledRankBatch
noncomputable section

open AFGroupGame AFPadding NamedRankMatching
open scoped Ordinal BigOperators

universe u
variable {H K I J : Type u} [AddCommGroup H] [AddCommGroup K]

private theorem extendOption {A : Type u} (e : J ↪ I) (a : I → A) (x : A) :
    ExtendTuple a x ∘ e.optionMap = ExtendTuple (a ∘ e) x := by
  funext j
  cases j <;> rfl

theorem dynamic_restrict {γ : Ordinal.{u}} (e : J ↪ I)
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : DynamicScaledEF γ I a b) : DynamicScaledEF γ J (a ∘ e) (b ∘ e) := by
  induction γ using WellFoundedLT.induction generalizing I J with
  | ind γ ih =>
    rw [DynamicScaledEF] at h ⊢
    refine ⟨fun hz => scaledMatch_restrict e (h.1 hz), fun β hβ => ⟨?_, ?_⟩⟩
    · intro x
      obtain ⟨y, hy⟩ := (h.2 β hβ).1 x
      exact ⟨y, by simpa only [extendOption] using ih β hβ e.optionMap hy⟩
    · intro y
      obtain ⟨x, hx⟩ := (h.2 β hβ).2 y
      exact ⟨x, by simpa only [extendOption] using ih β hβ e.optionMap hx⟩

theorem dynamic_lower {δ γ : Ordinal.{u}} (hδ : δ ≤ γ)
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : DynamicScaledEF γ I a b) : DynamicScaledEF δ I a b := by
  have hmatch := scaledMatch_of_dynamicPosition γ h
  rw [DynamicScaledEF] at h ⊢
  exact ⟨fun _ => hmatch, fun β hβ => h.2 β (hβ.trans_le hδ)⟩

theorem scaled_symm {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) : ScaledMatch b a :=
  fun m s c => ⟨(h m s c).1.symm, (h m s c).2.symm⟩

theorem dynamic_symm {γ : Ordinal.{u}}
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : DynamicScaledEF γ I a b) : DynamicScaledEF γ I b a := by
  induction γ using WellFoundedLT.induction generalizing I with
  | ind γ ih =>
    rw [DynamicScaledEF] at h ⊢
    refine ⟨fun hz => scaled_symm (h.1 hz), fun β hβ => ⟨?_, ?_⟩⟩
    · intro y
      obtain ⟨x, hx⟩ := (h.2 β hβ).2 y
      exact ⟨x, ih β hβ hx⟩
    · intro x
      obtain ⟨y, hy⟩ := (h.2 β hβ).1 x
      exact ⟨y, ih β hβ hy⟩

private def nextIndex (I : Type u) (n : ℕ) : I ⊕ Fin (n+1) ≃ Option I ⊕ Fin n where
  toFun := Sum.elim (fun i => Sum.inl (some i)) (Fin.cases (Sum.inl none) Sum.inr)
  invFun := Sum.elim (fun o => o.elim (Sum.inr 0) Sum.inl) (fun j => Sum.inr j.succ)
  left_inv x := by
    cases x with
    | inl i => rfl
    | inr j => refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  right_inv x := by
    rcases x with (_ | _) | _ <;> simp

/-- The required budget for naming n further columns is δ+n, leaving
continuation δ with every old and new label simultaneously available. -/
theorem playFin {δ γ : Ordinal.{u}}
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    {n : ℕ} (x : Fin n → AFTraceKernel.Group H) (hγ : δ + (n : Ordinal.{u}) ≤ γ)
    (p : DynamicScaledEF γ I a b) :
    ∃ y : Fin n → AFTraceKernel.Group K,
      DynamicScaledEF δ (I ⊕ Fin n) (Sum.elim a x) (Sum.elim b y) := by
  induction n generalizing I γ with
  | zero =>
    let e : I ⊕ Fin 0 ↪ I := ⟨Sum.elim id Fin.elim0, by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl h
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0⟩
    let y : Fin 0 → AFTraceKernel.Group K := Fin.elim0
    have h' : δ ≤ γ := by simpa using hγ
    have pp := dynamic_restrict e (dynamic_lower h' p)
    have ha : a ∘ e = Sum.elim a x := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact j.elim0
    have hb : b ∘ e = Sum.elim b y := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact j.elim0
    rw [ha,hb] at pp
    exact ⟨y,pp⟩
  | succ n ih =>
    let β := δ + (n : Ordinal.{u})
    have hs : β < γ := by
      apply (Order.lt_succ β).trans_le
      simpa [β, Order.succ_eq_add_one, Nat.cast_succ, add_assoc] using hγ
    rw [DynamicScaledEF] at p
    obtain ⟨y0, q⟩ := (p.2 β hs).1 (x 0)
    obtain ⟨v, hv⟩ := ih (fun i => x i.succ) (le_refl β) q
    let y : Fin (n+1) → AFTraceKernel.Group K := Fin.cases y0 v
    have pp := dynamic_restrict (nextIndex I n).toEmbedding hv
    have ha : (Sum.elim (ExtendTuple a (x 0)) (fun i => x (Fin.succ i))) ∘
        (nextIndex I n).toEmbedding = Sum.elim a x := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => refine Fin.cases ?_ (fun _ => ?_) j <;> simp [nextIndex, ExtendTuple]
    have hb : (Sum.elim (ExtendTuple b y0) v) ∘
        (nextIndex I n).toEmbedding = Sum.elim b y := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => refine Fin.cases ?_ (fun _ => ?_) j <;> simp [nextIndex, ExtendTuple, y]
    rw [ha,hb] at pp
    exact ⟨y,pp⟩

/-- Batch any finite index type, preserving the input's labels rather than
merely covering its set of values. -/
theorem playFinite [Fintype J] {δ γ : Ordinal.{u}}
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (x : J → AFTraceKernel.Group H) (hγ : δ + (Fintype.card J : Ordinal.{u}) ≤ γ)
    (p : DynamicScaledEF γ I a b) :
    ∃ y : J → AFTraceKernel.Group K, DynamicScaledEF δ (I ⊕ J) (Sum.elim a x) (Sum.elim b y) := by
  let e := Fintype.equivFin J
  obtain ⟨v, hv⟩ := playFin (x ∘ e.symm) hγ p
  let y := v ∘ e
  have pp := dynamic_restrict (Equiv.sumCongr (Equiv.refl I) e).toEmbedding hv
  have ha : (Sum.elim a (x ∘ e.symm)) ∘
      (Equiv.sumCongr (Equiv.refl I) e).toEmbedding = Sum.elim a x := by
    funext i
    cases i <;> simp
  have hb : (Sum.elim b v) ∘
      (Equiv.sumCongr (Equiv.refl I) e).toEmbedding = Sum.elim b y := by
    funext i
    cases i <;> rfl
  rw [ha,hb] at pp
  exact ⟨y,pp⟩


/-- One omega block is ample for any finite number of named columns, with
the earlier omega-multiple clock unchanged. -/
theorem playFiniteOmega [Fintype J] {δ γ : Ordinal.{u}}
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (x : J → AFTraceKernel.Group H) (hδ : δ < γ)
    (p : DynamicScaledEF (Ordinal.omega0 * γ) I a b) :
    ∃ y : J → AFTraceKernel.Group K,
      DynamicScaledEF (Ordinal.omega0 * δ) (I ⊕ J) (Sum.elim a x) (Sum.elim b y) :=
  playFinite x (batch_rank_lt hδ (Fintype.card J)).le p

/-- The batch reply preserves the actual chosen refinement rows and exact
positive trace labels, while retaining the joint continuation. -/
theorem play_named_refinement [Fintype I] [Fintype J] [DecidableEq I]
    {δ γ : Ordinal.{u}} {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (x : J → AFTraceKernel.Group H) (hγ : δ + (Fintype.card J : Ordinal.{u}) ≤ γ)
    (p : DynamicScaledEF γ I a b) {d : I → ℕ} {e : J → ℕ} {r : I → ℚ} {s : J → ℚ}
    (μ : I → J → ℕ) (ha : NamedTuple d r a) (hx : NamedTuple e s x)
    (hm : ∀ i, a i = ∑ j, μ i j • x j) :
    ∃ y : J → AFTraceKernel.Group K,
      DynamicScaledEF δ (I ⊕ J) (Sum.elim a x) (Sum.elim b y) ∧
      NamedTuple d r b ∧ NamedTuple e s y ∧ (∀ i, b i = ∑ j, μ i j • y j) ∧
      ∀ i, (∑ j, (μ i j : ℚ) * s j) = r i := by
  obtain ⟨y, hy⟩ := playFinite x hγ p
  exact ⟨y, hy, namedRefinement_of_dynamicPosition δ hy μ ha hx hm⟩



section Canonical

open AFContinuousGame.CanonicalRankGame FiniteStageExtraction AFTraceKernel

variable {V W : ℕ → Type} [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]
  [∀ i, DecidableEq (V i)] [∀ j, DecidableEq (W j)]
variable (RA : RankSystem V) (RB : RankSystem W)

/-- Explicit algebraic identification of a canonical rank quotient with one
of the modeled strict trace groups, preserving the cone and unit. -/
structure QuotientIdentification {D : ℕ → Type} (R : RankSystem D)
    (L : Type) [AddCommGroup L] where
  equiv : RankLimit R ≃+ AFTraceKernel.Group L
  unit_eq : equiv (rankUnit R) = AFTraceKernel.unit
  cone_iff : ∀ x, LimitCone R x ↔ Pos (equiv x)

def QuotientIdentification.trace {D : ℕ → Type} {R : RankSystem D} {L : Type}
    [AddCommGroup L] (E : QuotientIdentification R L) : RankLimit R →+ ℚ :=
  traceQ.comp E.equiv.toAddMonoidHom

omit [∀ i, Fintype (V i)] in
private theorem canonical_positive (n : ℕ) (j : V n) :
    LimitCone RA (blockClass RA n j) := by
  refine ⟨n, (fun q => if q = j then 1 else 0), ?_⟩
  change rankLeg RA n (castRank (fun q => if q = j then 1 else 0)) = _
  congr 1
  funext q
  by_cases h : q = j <;> simp [castRank, h]

private theorem canonical_scale (n : ℕ) :
    (∑ j, RA.dim n j • blockClass RA n j) = rankUnit RA := by
  rw [← rankLeg_dim RA n]
  have he : (∑ j, RA.dim n j • (fun q : V n => if q = j then (1 : ℤ) else 0)) =
      castRank (RA.dim n) := by
    funext q
    simp only [Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, castRank]
    rw [Fintype.sum_eq_single q]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  simpa only [blockClass, map_sum, map_nsmul] using congrArg (rankLeg RA n) he

omit [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)] in
/-- An actual left reply in CanonicalRankGame, under the explicit ordered
quotient identifications. The post-batch clock also retains the old labels,
and all old multiplicity equations hold in the new profile. -/
theorem canonical_left_reply {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (A : QuotientIdentification RA H) (B : QuotientIdentification RB K)
    (P : Profile RA RB) (n : ℕ) (m : V n → P.Block → ℕ)
    (hsize : ∀ j, 0 < RA.dim n j) (hzero : ∀ j, blockClass RA n j ≠ 0)
    (href : pullLabels (blockClass RA n) m = P.a)
    {δ γ : Ordinal} (hγ : δ + (Fintype.card (V n) : Ordinal) ≤ γ)
    (p : DynamicScaledEF γ P.Block (A.equiv ∘ P.a) (B.equiv ∘ P.b)) :
    ∃ b : V n → RankLimit RB,
      Valid RA RB A.trace B.trace (leftProfile RA RB n b) ∧
      pullLabels b m = P.b ∧
      DynamicScaledEF δ (P.Block ⊕ V n)
        (Sum.elim (A.equiv ∘ P.a) (A.equiv ∘ blockClass RA n))
        (Sum.elim (B.equiv ∘ P.b) (B.equiv ∘ b)) := by
  obtain ⟨y, hy⟩ := playFinite (A.equiv ∘ blockClass RA n) hγ p
  let b := B.equiv.symm ∘ y
  have hb_eq : B.equiv ∘ b = y := by
    funext j
    exact B.equiv.apply_symm_apply _
  have hsc := scaledMatch_of_dynamicPosition δ hy
  have hnMatch : ScaledMatch (A.equiv ∘ blockClass RA n) y :=
    scaledMatch_restrict (Function.Embedding.inr : V n ↪ P.Block ⊕ V n) hsc
  have hsrc : NamedTuple (RA.dim n) (A.trace ∘ blockClass RA n) (A.equiv ∘ blockClass RA n) := by
    refine ⟨fun j => (A.cone_iff _).mp (canonical_positive RA n j), fun j hj => ?_, fun _ => rfl, ?_⟩
    · exact hzero j (A.equiv.injective (hj.trans (map_zero A.equiv).symm))
    · have hh := congrArg A.equiv (canonical_scale RA n)
      simpa only [map_sum, map_nsmul, A.unit_eq, Function.comp_apply] using hh
  have htar := namedTuple_transfer hnMatch hsrc
  refine ⟨b, ⟨hsize, (fun j => ⟨canonical_positive RA n j, hzero j⟩), ?_,
    canonical_scale RA n, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    change LimitCone RB (b j) ∧ b j ≠ 0
    have hb : B.equiv (b j) = y j := B.equiv.apply_symm_apply (y j)
    refine ⟨(B.cone_iff _).mpr (by rw [hb]; exact htar.positive j), fun hz => ?_⟩
    exact htar.nonzero j (hb.symm.trans (by rw [hz, map_zero]))
  · apply B.equiv.injective
    change B.equiv (∑ j, RA.dim n j • b j) = B.equiv (rankUnit RB)
    rw [map_sum, B.unit_eq]
    simpa only [map_nsmul, b, Function.comp_apply, AddEquiv.apply_symm_apply] using htar.scale
  · intro j
    change A.trace (blockClass RA n j) = traceQ (B.equiv (b j))
    change A.trace (blockClass RA n j) = traceQ (B.equiv (B.equiv.symm (y j)))
    rw [AddEquiv.apply_symm_apply]
    exact (htar.trace j).symm
  · funext i
    apply B.equiv.injective
    change B.equiv (∑ j, m j i • b j) = B.equiv (P.b i)
    rw [map_sum]
    simp only [map_nsmul, b, Function.comp_apply, AddEquiv.apply_symm_apply]
    symm
    have hrow := refinement_row_iff hsc i (fun j => (m j i : ℤ))
    simp only [natCast_zsmul, Function.comp_apply] at hrow
    apply hrow.mp
    have hh := congrArg A.equiv (congrFun href i)
    simpa only [pullLabels, map_sum, map_nsmul] using hh.symm
  · rwa [hb_eq]


omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
/-- Symmetric actual right reply in the canonical quotient profile. -/
theorem canonical_right_reply {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (A : QuotientIdentification RA H) (B : QuotientIdentification RB K)
    (P : Profile RA RB) (n : ℕ) (m : W n → P.Block → ℕ)
    (hsize : ∀ j, 0 < RB.dim n j) (hzero : ∀ j, blockClass RB n j ≠ 0)
    (href : pullLabels (blockClass RB n) m = P.b)
    {δ γ : Ordinal} (hγ : δ + (Fintype.card (W n) : Ordinal) ≤ γ)
    (p : DynamicScaledEF γ P.Block (A.equiv ∘ P.a) (B.equiv ∘ P.b)) :
    ∃ a : W n → RankLimit RA,
      Valid RA RB A.trace B.trace (rightProfile RA RB n a) ∧
      pullLabels a m = P.a ∧
      DynamicScaledEF δ (P.Block ⊕ W n)
        (Sum.elim (A.equiv ∘ P.a) (A.equiv ∘ a))
        (Sum.elim (B.equiv ∘ P.b) (B.equiv ∘ blockClass RB n)) := by
  let P' : Profile RB RA := ⟨P.Block, P.dim, P.b, P.a⟩
  obtain ⟨a, ha, hr, hq⟩ :=
    canonical_left_reply RB RA B A P' n m hsize hzero href hγ (dynamic_symm p)
  exact ⟨a, ⟨ha.dim_pos, ha.positiveB, ha.positiveA, ha.scaleB, ha.scaleA,
    fun j => (ha.trace_eq j).symm⟩, hr, dynamic_symm hq⟩

omit [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)] in
/-- One additional omega-scaled group round supplies one full canonical
left reply, while keeping the continuation at omega times the old rank. -/
theorem canonical_left_omega_round {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (A : QuotientIdentification RA H) (B : QuotientIdentification RB K)
    (P : Profile RA RB) (n : ℕ) (m : V n → P.Block → ℕ)
    (hsize : ∀ j, 0 < RA.dim n j) (hzero : ∀ j, blockClass RA n j ≠ 0)
    (href : pullLabels (blockClass RA n) m = P.a)
    (k : ℕ) (p : DynamicScaledEF (Ordinal.omega0 * ((k+1 : ℕ) : Ordinal)) P.Block
      (A.equiv ∘ P.a) (B.equiv ∘ P.b)) :
    ∃ b : V n → RankLimit RB,
      Valid RA RB A.trace B.trace (leftProfile RA RB n b) ∧
      pullLabels b m = P.b ∧
      DynamicScaledEF (Ordinal.omega0 * (k : Ordinal)) (V n)
        (A.equiv ∘ blockClass RA n) (B.equiv ∘ b) := by
  have hk : (k : Ordinal) < ((k+1 : ℕ) : Ordinal) := by exact_mod_cast Nat.lt_succ_self k
  obtain ⟨b, hb, href', hq⟩ := canonical_left_reply RA RB A B P n m hsize hzero href
    (batch_rank_lt hk (Fintype.card (V n))).le p
  exact ⟨b, hb, href', dynamic_restrict (Function.Embedding.inr : V n ↪ P.Block ⊕ V n) hq⟩

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
/-- The right-hand version of the omega-budget round. -/
theorem canonical_right_omega_round {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (A : QuotientIdentification RA H) (B : QuotientIdentification RB K)
    (P : Profile RA RB) (n : ℕ) (m : W n → P.Block → ℕ)
    (hsize : ∀ j, 0 < RB.dim n j) (hzero : ∀ j, blockClass RB n j ≠ 0)
    (href : pullLabels (blockClass RB n) m = P.b)
    (k : ℕ) (p : DynamicScaledEF (Ordinal.omega0 * ((k+1 : ℕ) : Ordinal)) P.Block
      (A.equiv ∘ P.a) (B.equiv ∘ P.b)) :
    ∃ a : W n → RankLimit RA,
      Valid RA RB A.trace B.trace (rightProfile RA RB n a) ∧
      pullLabels a m = P.a ∧
      DynamicScaledEF (Ordinal.omega0 * (k : Ordinal)) (W n)
        (A.equiv ∘ a) (B.equiv ∘ blockClass RB n) := by
  have hk : (k : Ordinal) < ((k+1 : ℕ) : Ordinal) := by exact_mod_cast Nat.lt_succ_self k
  obtain ⟨a, ha, href', hq⟩ := canonical_right_reply RA RB A B P n m hsize hzero href
    (batch_rank_lt hk (Fintype.card (W n))).le p
  exact ⟨a, ha, href', dynamic_restrict (Function.Embedding.inr : W n ↪ P.Block ⊕ W n) hq⟩

end Canonical

end
end ScaledRankBatch
end AFPrimeObstruction

#print axioms AFPrimeObstruction.ScaledRankBatch.dynamic_restrict
#print axioms AFPrimeObstruction.ScaledRankBatch.dynamic_lower
#print axioms AFPrimeObstruction.ScaledRankBatch.dynamic_symm
#print axioms AFPrimeObstruction.ScaledRankBatch.playFin
#print axioms AFPrimeObstruction.ScaledRankBatch.playFinite
#print axioms AFPrimeObstruction.ScaledRankBatch.playFiniteOmega
#print axioms AFPrimeObstruction.ScaledRankBatch.play_named_refinement
#print axioms AFPrimeObstruction.ScaledRankBatch.canonical_left_reply
#print axioms AFPrimeObstruction.ScaledRankBatch.canonical_right_reply
#print axioms AFPrimeObstruction.ScaledRankBatch.canonical_left_omega_round
#print axioms AFPrimeObstruction.ScaledRankBatch.canonical_right_omega_round
