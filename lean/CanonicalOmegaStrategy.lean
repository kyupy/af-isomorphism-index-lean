import ScaledRankBatch

/-! Adapter from the empty strict ordered-group game at omega squared to the
canonical rank strategy consumed by the finite metric adapter. -/
namespace AFPrimeObstruction
namespace CanonicalOmegaStrategy
noncomputable section

open AFGroupGame AFPadding AFTraceKernel ScaledRankBatch FiniteStageExtraction NamedRankMatching
open AFContinuousGame.CanonicalRankGame
open scoped Ordinal BigOperators

variable {V W : ℕ → Type} [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]
  [∀ i, DecidableEq (V i)] [∀ j, DecidableEq (W j)]
variable (RA : RankSystem V) (RB : RankSystem W)
variable {H K : Type} [AddCommGroup H] [AddCommGroup K]
variable (A : QuotientIdentification RA H) (B : QuotientIdentification RB K)

/-- Start with one block of size one, naming the unit on each side. -/
def unitProfile : Profile RA RB where
  Block := Option PEmpty
  dim _ := 1
  a _ := rankUnit RA
  b _ := rankUnit RB

private theorem rankUnit_cone {D : ℕ → Type} (R : RankSystem D) : LimitCone R (rankUnit R) :=
  ⟨0, R.dim 0, rfl⟩

private theorem rankUnit_ne_zero {D : ℕ → Type} (R : RankSystem D)
    {L : Type} [AddCommGroup L] (E : QuotientIdentification R L) :
    rankUnit R ≠ 0 := by
  intro hz
  have he := E.unit_eq
  rw [hz, map_zero] at he
  have ht := congrArg traceQ he
  rw [map_zero, traceQ_unit] at ht
  exact zero_ne_one ht

omit [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] [∀ i, DecidableEq (V i)] [∀ j, DecidableEq (W j)] in
theorem unitProfile_valid : Valid RA RB A.trace B.trace (unitProfile RA RB) := by
  refine ⟨fun _ => Nat.one_pos, fun _ => ⟨rankUnit_cone RA, rankUnit_ne_zero RA A⟩,
    fun _ => ⟨rankUnit_cone RB, rankUnit_ne_zero RB B⟩, ?_, ?_, fun _ => ?_⟩
  · change (∑ _ : Option PEmpty, (1 : ℕ) • rankUnit RA) = rankUnit RA
    rw [Fintype.sum_eq_single none]
    · simp
    · rintro (_ | i) hi
      · exact (hi rfl).elim
      · exact i.elim
  · change (∑ _ : Option PEmpty, (1 : ℕ) • rankUnit RB) = rankUnit RB
    rw [Fintype.sum_eq_single none]
    · simp
    · rintro (_ | i) hi
      · exact (hi rfl).elim
      · exact i.elim
  · change traceQ (A.equiv (rankUnit RA)) = traceQ (B.equiv (rankUnit RB))
    rw [A.unit_eq, B.unit_eq, traceQ_unit, traceQ_unit]

private theorem label_unit_iff {I : Type} {a : I → AFTraceKernel.Group H}
    {b : I → AFTraceKernel.Group K} (p : ScaledMatch a b) (i : I) :
    a i = AFTraceKernel.unit ↔ b i = AFTraceKernel.unit := by
  have h := (p (-1) {i} (fun _ => 1)).1
  rw [eq_comm (a := a i), eq_comm (a := b i)]
  simpa only [unitForm, Finset.sum_singleton, one_zsmul, neg_zsmul, neg_add_eq_zero] using h

omit [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] [∀ i, DecidableEq (V i)] [∀ j, DecidableEq (W j)] in
/-- From empty rank omega squared, name the unit and retain omega*k. -/
theorem unitProfile_at_clock
    (h : DynamicScaledEF (Ordinal.omega0 * Ordinal.omega0) PEmpty
      (PEmpty.elim : PEmpty → AFTraceKernel.Group H)
      (PEmpty.elim : PEmpty → AFTraceKernel.Group K)) (k : ℕ) :
    DynamicScaledEF (Ordinal.omega0 * (k : Ordinal)) (unitProfile RA RB).Block
      (A.equiv ∘ (unitProfile RA RB).a) (B.equiv ∘ (unitProfile RA RB).b) := by
  have hclock : Ordinal.omega0 * (k : Ordinal) < Ordinal.omega0 * Ordinal.omega0 := by
    simpa only [Nat.cast_zero, add_zero] using batch_rank_lt (Ordinal.natCast_lt_omega0 k) 0
  rw [DynamicScaledEF] at h
  obtain ⟨y, hy⟩ := (h.2 _ hclock).1 (AFTraceKernel.unit : AFTraceKernel.Group H)
  have hp := scaledMatch_of_dynamicPosition _ hy
  have hu := (label_unit_iff hp none).mp rfl
  change y = AFTraceKernel.unit at hu
  rw [hu] at hy
  have heA :
      A.equiv ∘ (unitProfile RA RB).a =
        ExtendTuple (PEmpty.elim : PEmpty → AFTraceKernel.Group H) AFTraceKernel.unit := by
    funext i
    cases i with
    | none => exact A.unit_eq
    | some i => exact i.elim
  have heB :
      B.equiv ∘ (unitProfile RA RB).b =
        ExtendTuple (PEmpty.elim : PEmpty → AFTraceKernel.Group K) AFTraceKernel.unit := by
    funext i
    cases i with
    | none => exact B.unit_eq
    | some i => exact i.elim
  rwa [heA, heB]

/-- A position is allowed when valid and equipped with a scaled winning
continuation at omega*k on its named labels. -/
def strategyFromEmpty
    (sizeA : ∀ n j, 0 < RA.dim n j) (sizeB : ∀ n j, 0 < RB.dim n j)
    (surviveA : ∀ n j, blockClass RA n j ≠ 0) (surviveB : ∀ n j, blockClass RB n j ≠ 0)
    (h : DynamicScaledEF (Ordinal.omega0 * Ordinal.omega0) PEmpty
      (PEmpty.elim : PEmpty → AFTraceKernel.Group H)
      (PEmpty.elim : PEmpty → AFTraceKernel.Group K)) : Strategy RA RB A.trace B.trace where
  allowed k P := Valid RA RB A.trace B.trace P ∧
    DynamicScaledEF (Ordinal.omega0 * (k : Ordinal)) P.Block (A.equiv ∘ P.a) (B.equiv ∘ P.b)
  seed k := ⟨unitProfile RA RB, unitProfile_valid RA RB A B, unitProfile_at_clock RA RB A B h k⟩
  good h := h.1
  lower := by
    intro k l P hl hP
    have hclock : Ordinal.omega0 * (l : Ordinal) ≤ Ordinal.omega0 * (k : Ordinal) := by
      rcases hl.eq_or_lt with he | he
      · rw [he]
      · have hlt : (l : Ordinal) < (k : Ordinal) := by exact_mod_cast he
        simpa only [Nat.cast_zero, add_zero] using (batch_rank_lt hlt 0).le
    exact ⟨hP.1, dynamic_lower hclock hP.2⟩
  left := by
    intro k P hP n m _ hd
    obtain ⟨a, ha, he, hp⟩ := canonical_left_omega_round RA RB A B P n m
      (sizeA n) (surviveA n) hd k hP.2
    exact ⟨a, ⟨ha, hp⟩, he⟩
  right := by
    intro k P hP n m _ hd
    obtain ⟨a, ha, he, hp⟩ := canonical_right_omega_round RA RB A B P n m
      (sizeB n) (surviveB n) hd k hP.2
    exact ⟨a, ⟨ha, hp⟩, he⟩


/-- The padded tree theorem plugs into the same strategy object directly.
This is conditional on the two rank systems presenting the specified cone
and scale; it does not build those systems or their AF realizations. -/
def strategyFromPaddedTrees {X Y : Type} [LinearOrder X] [LinearOrder Y]
    (tag : ℕ → ℕ) (hx : HasLeastIndex X) (hy : HasLeastIndex Y)
    (E : QuotientIdentification RA
      (TreeG tag (Blocks X (Ordinal.omega0 * (Ordinal.omega0 * Ordinal.omega0)))))
    (F : QuotientIdentification RB
      (TreeG tag (Blocks Y (Ordinal.omega0 * (Ordinal.omega0 * Ordinal.omega0)))))
    (sizeA : ∀ n j, 0 < RA.dim n j) (sizeB : ∀ n j, 0 < RB.dim n j)
    (surviveA : ∀ n j, blockClass RA n j ≠ 0) (surviveB : ∀ n j, blockClass RB n j ≠ 0) :
    Strategy RA RB E.trace F.trace :=
  strategyFromEmpty RA RB E F sizeA sizeB surviveA surviveB
    (paddedTreeStrictTraceEF tag (Ordinal.omega0 * Ordinal.omega0) hx hy)

end
end CanonicalOmegaStrategy
end AFPrimeObstruction
#print axioms AFPrimeObstruction.CanonicalOmegaStrategy.unitProfile_valid
#print axioms AFPrimeObstruction.CanonicalOmegaStrategy.unitProfile_at_clock
#print axioms AFPrimeObstruction.CanonicalOmegaStrategy.strategyFromEmpty
#print axioms AFPrimeObstruction.CanonicalOmegaStrategy.strategyFromPaddedTrees
