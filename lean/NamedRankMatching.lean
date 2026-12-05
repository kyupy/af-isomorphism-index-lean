import StrictTraceGame
import FiniteTraceProfile

/-! A finite scaled matching gives a positive, unital, trace-preserving
rank tuple and preserves specified refinements. This is arithmetic local
to a named position, not a global game or AF realization. -/
namespace AFPrimeObstruction
namespace NamedRankMatching

open AFGroupGame AFTraceKernel
open scoped BigOperators

universe u
variable {I H K : Type u} [AddCommGroup H] [AddCommGroup K]

/-- A rank tuple with specified matrix block sizes, positive nonzero rank-one
classes, prescribed rational trace weights, and an exact unit equation. -/
structure NamedTuple [Fintype I] (d : I → ℕ) (r : I → ℚ)
    (a : I → AFTraceKernel.Group H) : Prop where
  positive : ∀ i, Pos (a i)
  nonzero : ∀ i, a i ≠ 0
  trace : ∀ i, traceQ (a i) = r i
  scale : (∑ i, d i • a i) = AFTraceKernel.unit

/-- Restrict the labels along an embedding. The other labels are genuinely
ignored, including in tests involving the distinguished unit. -/
theorem scaledMatch_restrict {J : Type u} (e : J ↪ I)
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) : ScaledMatch (a ∘ e) (b ∘ e) := by
  classical
  intro m s c
  let c' : I → ℤ := Function.extend e c (fun _ => 0)
  have hc (j : J) : c' (e j) = c j := e.injective.extend_apply _ _ _
  have he := h m (s.map e) c'
  simpa only [unitForm, Finset.sum_map, hc, Function.comp_apply] using he

private theorem form_single {A : Type u} [AddCommGroup A] (a : I → AFTraceKernel.Group A)
    (m n : ℤ) (i : I) :
    unitForm a m {i} (fun _ => n) = m • (AFTraceKernel.unit : AFTraceKernel.Group A) + n • a i := by
  rw [unitForm, Finset.sum_singleton]

theorem column_zero_iff {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) (i : I) : a i = 0 ↔ b i = 0 := by
  simpa only [form_single, zero_zsmul, one_zsmul, zero_add] using (h 0 {i} (fun _ => 1)).1

theorem column_positive_iff {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) (i : I) : Pos (a i) ↔ Pos (b i) := by
  simpa only [form_single, zero_zsmul, one_zsmul, zero_add] using (h 0 {i} (fun _ => 1)).2

private theorem trace_test_lt {A : Type u} [AddCommGroup A] (x : AFTraceKernel.Group A)
    (q : ℚ) (h : q < traceQ x) :
    Pos ((-q.num) • (AFTraceKernel.unit : AFTraceKernel.Group A) + q.den • x) := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [← q.num_div_den] at h
  have hm := (div_lt_iff₀ hd).mp h
  apply Or.inr
  change (0 : ℚ) < traceQ ((-q.num) • (AFTraceKernel.unit : AFTraceKernel.Group A) + q.den • x)
  simp only [map_add, map_nsmul, map_zsmul, zsmul_eq_mul, nsmul_eq_mul,
    traceQ_unit, mul_one, Int.cast_neg]
  linarith only [show (q.num : ℚ) < (q.den : ℚ) * traceQ x by simpa only [mul_comm] using hm]

private theorem trace_test_pos {A : Type u} [AddCommGroup A] (x : AFTraceKernel.Group A) (q : ℚ)
    (h : Pos ((-q.num) • (AFTraceKernel.unit : AFTraceKernel.Group A) + q.den • x)) :
    q ≤ traceQ x := by
  have he := le_trace h
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [← q.num_div_den]
  apply (div_le_iff₀ hd).mpr
  simp only [map_zero, map_add, map_nsmul, map_zsmul, zsmul_eq_mul, nsmul_eq_mul,
    traceQ_unit, mul_one, Int.cast_neg] at he
  linarith only [show (0 : ℚ) ≤ -(q.num : ℚ) + traceQ x * q.den by
    simpa only [mul_comm] using he]

/-- Positivity of affine tests alone forces equality of trace weights.
This is a recovery from rational cuts, not a copied-coordinate hypothesis. -/
theorem column_trace_eq {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) (i : I) : traceQ (a i) = traceQ (b i) := by
  have test (q : ℚ) :
      Pos ((-q.num) • (AFTraceKernel.unit : AFTraceKernel.Group H) + q.den • a i) ↔
      Pos ((-q.num) • (AFTraceKernel.unit : AFTraceKernel.Group K) + q.den • b i) := by
    simpa only [form_single, natCast_zsmul] using (h (-q.num) {i} (fun _ => (q.den : ℤ))).2
  apply _root_.le_antisymm
  · by_contra! hn
    obtain ⟨q, h₁, h₂⟩ := exists_between hn
    exact (not_le_of_gt h₁) (trace_test_pos _ q ((test q).mp (trace_test_lt _ q h₂)))
  · by_contra! hn
    obtain ⟨q, h₁, h₂⟩ := exists_between hn
    exact (not_le_of_gt h₁) (trace_test_pos _ q ((test q).mpr (trace_test_lt _ q h₂)))

theorem scale_eq_iff [Fintype I] {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) (d : I → ℕ) :
    (∑ i, d i • a i) = AFTraceKernel.unit ↔ (∑ i, d i • b i) = AFTraceKernel.unit := by
  have hz := (h (-1) Finset.univ (fun i => (d i : ℤ))).1
  rw [eq_comm (a := ∑ i, d i • a i), eq_comm (a := ∑ i, d i • b i)]
  simpa only [unitForm, neg_zsmul, one_zsmul, natCast_zsmul, neg_add_eq_zero] using hz

/-- A terminal scaled match transports every labeled finite rank witness. -/
theorem namedTuple_transfer [Fintype I]
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) {d : I → ℕ} {r : I → ℚ} (ha : NamedTuple d r a) :
    NamedTuple d r b :=
  ⟨fun i => (column_positive_iff h i).mp (ha.positive i),
   fun i e => ha.nonzero i ((column_zero_iff h i).mpr e),
   fun i => (column_trace_eq h i).symm.trans (ha.trace i),
   (scale_eq_iff h d).mp ha.scale⟩

theorem NamedTuple.occurs [Fintype I] {a : I → AFTraceKernel.Group H} {d : I → ℕ} {r : I → ℚ}
    (ha : NamedTuple d r a) :
    FiniteTraceProfile.Occurs d r (AFTraceKernel.unit : AFTraceKernel.Group H) :=
  ⟨a, fun i => ⟨ha.positive i, ha.nonzero i, ha.trace i⟩, ha.scale⟩


/-- An integer affine identity between two forms on the same finite list is
preserved and reflected by the partial match. -/
theorem affine_relation_iff [Fintype I]
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (h : ScaledMatch a b) (m n : ℤ) (c e : I → ℤ) :
    unitForm a m Finset.univ c = unitForm a n Finset.univ e ↔
      unitForm b m Finset.univ c = unitForm b n Finset.univ e := by
  have aux {A : Type u} [AddCommGroup A] (v : I → AFTraceKernel.Group A) :
      unitForm v (m-n) Finset.univ (fun i => c i-e i) =
        unitForm v m Finset.univ c - unitForm v n Finset.univ e := by
    simp only [unitForm, sub_zsmul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  simpa only [aux a, aux b, sub_eq_zero] using (h (m-n) Finset.univ (fun i => c i-e i)).1

section Refinement
variable {J : Type u} [Fintype I] [Fintype J] [DecidableEq I]

private def rowFormCoeff (i : I) (c : J → ℤ) : I ⊕ J → ℤ :=
  Sum.elim (fun k => if k = i then 1 else 0) (fun j => -c j)

private theorem rowForm {A : Type u} [AddCommGroup A]
    (a : I → AFTraceKernel.Group A) (v : J → AFTraceKernel.Group A) (i : I) (c : J → ℤ) :
    unitForm (Sum.elim a v) 0 Finset.univ (rowFormCoeff i c) = a i - ∑ j, c j • v j := by
  rw [unitForm, zero_zsmul, zero_add, Fintype.sum_sum_type]
  have hh : (∑ k, (if k = i then (1 : ℤ) else 0) • a k) = a i := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro k hk
      simp [hk]
  simp only [rowFormCoeff, Sum.elim_inl, Sum.elim_inr, neg_zsmul, Finset.sum_neg_distrib,
    sub_eq_add_neg, hh]

/-- One old rank-one class expands as the same integer linear combination of
the new labels on either side. This covers natural multiplicities by casting. -/
theorem refinement_row_iff
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    {v : J → AFTraceKernel.Group H} {w : J → AFTraceKernel.Group K}
    (h : ScaledMatch (Sum.elim a v) (Sum.elim b w)) (i : I) (c : J → ℤ) :
    a i = ∑ j, c j • v j ↔ b i = ∑ j, c j • w j := by
  simpa only [rowForm, sub_eq_zero] using (h 0 Finset.univ (rowFormCoeff i c)).1

/-- A joint match of old and new labels carries the entire chosen refinement:
both tuples remain positive, scaled, and trace preserving, with exactly the
same refinement multiplicities. -/
theorem named_refinement_transfer
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    {v : J → AFTraceKernel.Group H} {w : J → AFTraceKernel.Group K}
    (h : ScaledMatch (Sum.elim a v) (Sum.elim b w))
    {d : I → ℕ} {e : J → ℕ} {r : I → ℚ} {s : J → ℚ} (μ : I → J → ℕ)
    (ha : NamedTuple d r a) (hv : NamedTuple e s v)
    (hm : ∀ i, a i = ∑ j, μ i j • v j) :
    NamedTuple d r b ∧ NamedTuple e s w ∧ ∀ i, b i = ∑ j, μ i j • w j := by
  have hab : ScaledMatch a b :=
    scaledMatch_restrict (Function.Embedding.inl : I ↪ I ⊕ J) h
  have hvw : ScaledMatch v w :=
    scaledMatch_restrict (Function.Embedding.inr : J ↪ I ⊕ J) h
  refine ⟨namedTuple_transfer hab ha, namedTuple_transfer hvw hv, fun i => ?_⟩
  have hrow := refinement_row_iff h i (fun j => (μ i j : ℤ))
  simp only [natCast_zsmul] at hrow
  exact hrow.mp (hm i)


omit [DecidableEq I] in
/-- Refinement multiplicities pull back the new rank-one weights to the old
ones, using the unnormalized size of each copy. -/
theorem refinement_pulls_weights
    {a : I → AFTraceKernel.Group H} {v : J → AFTraceKernel.Group H}
    {d : I → ℕ} {e : J → ℕ} {r : I → ℚ} {s : J → ℚ} (μ : I → J → ℕ)
    (ha : NamedTuple d r a) (hv : NamedTuple e s v)
    (hm : ∀ i, a i = ∑ j, μ i j • v j) (i : I) :
    (∑ j, (μ i j : ℚ) * s j) = r i := by
  have he := congrArg traceQ (hm i)
  rw [ha.trace] at he
  simpa only [map_sum, map_nsmul, nsmul_eq_mul, hv.trace] using he.symm

end Refinement

/-- A position that admits a winning continuation already matches its current
named labels. At positive rank take one harmless move to rank zero and
restrict away the new label. This does not construct a winning strategy. -/
theorem scaledMatch_of_dynamicPosition
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (γ : Ordinal.{u}) (h : DynamicScaledEF γ I a b) : ScaledMatch a b := by
  rw [DynamicScaledEF] at h
  by_cases hz : γ = 0
  · exact h.1 hz
  · obtain ⟨y, hy⟩ := (h.2 0 (pos_iff_ne_zero.mpr hz)).1 0
    rw [DynamicScaledEF] at hy
    exact scaledMatch_restrict (Function.Embedding.some : I ↪ Option I) (hy.1 rfl)

/-- Direct interface to the canonical strict trace group-game positions. -/
theorem namedTuple_of_dynamicPosition [Fintype I]
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    (γ : Ordinal.{u}) (h : DynamicScaledEF γ I a b) {d : I → ℕ} {r : I → ℚ}
    (ha : NamedTuple d r a) : NamedTuple d r b :=
  namedTuple_transfer (scaledMatch_of_dynamicPosition γ h) ha


/-- The local refinement conclusion at a genuine dynamic scaled position
with the old and new rank labels both named. -/
theorem namedRefinement_of_dynamicPosition {J : Type u} [Fintype I] [Fintype J] [DecidableEq I]
    {a : I → AFTraceKernel.Group H} {b : I → AFTraceKernel.Group K}
    {v : J → AFTraceKernel.Group H} {w : J → AFTraceKernel.Group K}
    (γ : Ordinal.{u}) (h : DynamicScaledEF γ (I ⊕ J) (Sum.elim a v) (Sum.elim b w))
    {d : I → ℕ} {e : J → ℕ} {r : I → ℚ} {s : J → ℚ} (μ : I → J → ℕ)
    (ha : NamedTuple d r a) (hv : NamedTuple e s v)
    (hm : ∀ i, a i = ∑ j, μ i j • v j) :
    NamedTuple d r b ∧ NamedTuple e s w ∧
      (∀ i, b i = ∑ j, μ i j • w j) ∧
      ∀ i, (∑ j, (μ i j : ℚ) * s j) = r i := by
  obtain ⟨hb, hw, hm'⟩ := named_refinement_transfer (scaledMatch_of_dynamicPosition γ h) μ ha hv hm
  exact ⟨hb, hw, hm', refinement_pulls_weights μ hb hw hm'⟩

end NamedRankMatching
end AFPrimeObstruction
#print axioms AFPrimeObstruction.NamedRankMatching.scaledMatch_restrict
#print axioms AFPrimeObstruction.NamedRankMatching.column_trace_eq
#print axioms AFPrimeObstruction.NamedRankMatching.scale_eq_iff
#print axioms AFPrimeObstruction.NamedRankMatching.namedTuple_transfer
#print axioms AFPrimeObstruction.NamedRankMatching.affine_relation_iff
#print axioms AFPrimeObstruction.NamedRankMatching.refinement_row_iff
#print axioms AFPrimeObstruction.NamedRankMatching.named_refinement_transfer
#print axioms AFPrimeObstruction.NamedRankMatching.scaledMatch_of_dynamicPosition
#print axioms AFPrimeObstruction.NamedRankMatching.namedTuple_of_dynamicPosition
#print axioms AFPrimeObstruction.NamedRankMatching.refinement_pulls_weights
#print axioms AFPrimeObstruction.NamedRankMatching.namedRefinement_of_dynamicPosition
