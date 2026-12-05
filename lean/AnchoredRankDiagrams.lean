import FiniteStageExtraction

/-! Finite equalities in a rank direct limit can be made exact at one later
stage, while keeping the unit and weights. No K₀ realization is asserted. -/
namespace AFPrimeObstruction
namespace FiniteStageExtraction
noncomputable section

open scoped BigOperators
variable {B : ℕ → Type*} (T : RankSystem B)

/-- The canonical quotient criterion for a pair from different named stages. -/
theorem rankLeg_eq_iff_eventual_between {l r : ℕ} (x : Rank B l) (y : Rank B r) :
    rankLeg T l x = rankLeg T r y ↔
      ∃ k : ℕ, ∃ hl : l ≤ k, ∃ hr : r ≤ k, T.move hl x = T.move hr y := by
  constructor
  · intro h
    exact Quotient.exact h
  · rintro ⟨k, hl, hr, hk⟩
    rw [← rankLeg_coherent T hl x, ← rankLeg_coherent T hr y, hk]

/-- Any finite list of already-equal rank classes, even with different
initial left and right stages, becomes simultaneously equal at some stage
beyond an arbitrary floor. -/
theorem finite_rank_equalities_caught {I : Type*} [Fintype I] (floor : ℕ)
    (l r : I → ℕ) (x : ∀ i, Rank B (l i)) (y : ∀ i, Rank B (r i))
    (h : ∀ i, rankLeg T (l i) (x i) = rankLeg T (r i) (y i)) :
    ∃ k : ℕ, floor ≤ k ∧ ∃ hl : ∀ i, l i ≤ k, ∃ hr : ∀ i, r i ≤ k,
      ∀ i, T.move (hl i) (x i) = T.move (hr i) (y i) := by
  classical
  choose n hl hr hn using (fun i => (rankLeg_eq_iff_eventual_between T (x i) (y i)).mp (h i))
  let k := max floor (Finset.univ.sup n)
  have hnk (i : I) : n i ≤ k :=
    (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨k, le_max_left _ _, fun i => (hl i).trans (hnk i), fun i => (hr i).trans (hnk i), ?_⟩
  intro i
  rw [← T.move_trans (hl i) (hnk i), ← T.move_trans (hr i) (hnk i), hn i]

/-- An additive map on a finite free rank group is determined by its
columns. The weights formula below uses the same decomposition. -/
theorem rank_vector_decomposition {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℤ) :
    (∑ i, v i • Pi.single (M := fun _ : I => ℤ) i 1) = v := by
  have h (i : I) : v i • Pi.single (M := fun _ : I => ℤ) i 1 = Pi.single i (v i) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hij]
  simp only [h, Finset.univ_sum_single]

theorem rank_hom_ext_columns {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {f g : (I → ℤ) →+ A}
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply AddMonoidHom.ext
  intro v
  rw [← rank_vector_decomposition v, map_sum, map_sum]
  simp only [map_zsmul, h]

/-- Simultaneously exactify finitely many commuting diagrams on finite free
rank groups. Checking equality on the basis at the quotient is enough;
the output is equality of whole additive maps at the selected stage. -/
theorem finite_rank_composites_caught {I : Type*} [Fintype I] {C : I → Type*}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] (floor l r : ℕ)
    (f : ∀ i, (C i → ℤ) →+ Rank B l) (g : ∀ i, (C i → ℤ) →+ Rank B r)
    (h : ∀ i j, rankLeg T l (f i (Pi.single j 1)) = rankLeg T r (g i (Pi.single j 1))) :
    ∃ k : ℕ, floor ≤ k ∧ ∃ hl : l ≤ k, ∃ hr : r ≤ k,
      ∀ i, (T.move hl).comp (f i) = (T.move hr).comp (g i) := by
  let K := Σ i, C i
  obtain ⟨k, hk, hl, hr, he⟩ := finite_rank_equalities_caught T (I := K) (max floor (max l r))
    (fun _ => l) (fun _ => r) (fun i => f i.1 (Pi.single i.2 1))
    (fun i => g i.1 (Pi.single i.2 1)) (fun i => h i.1 i.2)
  have hf : floor ≤ k := (le_max_left _ _).trans hk
  have hl' : l ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hr' : r ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  exact ⟨k, hf, hl', hr', fun i => rank_hom_ext_columns (fun j => he ⟨i,j⟩)⟩

/-- A quotient trace determines all its stage weights by looking at one
coordinate basis vector at a time. -/
def quotientWeights [∀ n, DecidableEq (B n)] (τ : RankLimit T →+ ℚ) (n : ℕ) (j : B n) :
    ℚ := τ (rankLeg T n (Pi.single j 1))

theorem quotient_weight_formula [∀ n, DecidableEq (B n)] [∀ n, Fintype (B n)]
    (τ : RankLimit T →+ ℚ) (n : ℕ) (x : Rank B n) :
    τ (rankLeg T n x) = ∑ j, quotientWeights T τ n j * (x j : ℚ) := by
  let f := τ.comp (rankLeg T n)
  change f x = _
  have h := congrArg f (rank_vector_decomposition x)
  rw [map_sum] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, zsmul_eq_mul, mul_comm]
  rfl


section Profile

variable {I K : Type*} [Fintype I] [Fintype K]
variable [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)]

/-- A finite positive profile can be caught together with arbitrarily many
specified finite linear anchors. Each anchor records a rank vector at an
already named stage and an integral combination of the new profile columns
having that same class in the limit. At the output stage those equalities
hold exactly; the row dimensions and trace weights hold there as well. -/
theorem anchored_profile_caught (τ : RankLimit T →+ ℚ) (floor : ℕ)
    (d : I → ℕ) (a : I → RankLimit T) (ha : ∀ i, LimitCone T (a i))
    (hsum : (∑ i, d i • a i) = rankUnit T)
    (w : K → I → ℤ) (s : K → ℕ) (anchor : ∀ k, Rank B (s k))
    (hanchor : ∀ k, (∑ i, w k i • a i) = rankLeg T (s k) (anchor k)) :
    ∃ n : ℕ, floor ≤ n ∧ ∃ hsn : ∀ k, s k ≤ n, ∃ v : I → Dim B n,
      (∀ i, rankLeg T n (castRank (v i)) = a i) ∧
      (∀ j, (∑ i, v i j * d i) = T.dim n j) ∧
      (∀ i, (∑ j, quotientWeights T τ n j * (v i j : ℚ)) = τ (a i)) ∧
      ∀ k, (∑ i, w k i • castRank (v i)) = T.move (hsn k) (anchor k) := by
  classical
  obtain ⟨q, hq, c, hc, hdim⟩ := finite_common_stage T (canonicalLimit T) floor d a ha hsum
  change (∀ i, rankLeg T q (castRank (c i)) = a i) at hc
  have heq (k : K) :
      rankLeg T q (∑ i, w k i • castRank (c i)) = rankLeg T (s k) (anchor k) := by
    simp only [map_sum, map_zsmul, hc, hanchor]
  obtain ⟨n, hn, hl, hr, he⟩ := finite_rank_equalities_caught T (max floor q)
    (fun _ => q) s (fun k => ∑ i, w k i • castRank (c i)) anchor heq
  have hqn : q ≤ n := (le_max_right _ _).trans hn
  choose v hv using (fun i => lift_natural_toLater T hqn (c i))
  have hvLeg (i : I) : rankLeg T n (castRank (v i)) = a i := by
    rw [hv i, rankLeg_coherent, hc]
  refine ⟨n, (le_max_left _ _).trans hn, hr, v, hvLeg, ?_, ?_, ?_⟩
  · have hdim' : (∑ i, d i • castRank (c i)) = castRank (T.dim q) := by
      funext j
      simp only [Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, castRank]
      exact_mod_cast (show (∑ i, d i * c i j) = T.dim q j by simpa only [mul_comm] using hdim j)
    have hn' : (∑ i, d i • castRank (v i)) = castRank (T.dim n) := by
      calc
        _ = T.move hqn (∑ i, d i • castRank (c i)) := by simp only [map_sum, map_nsmul, hv]
        _ = _ := by rw [hdim', T.move_dim]
    intro j
    have hj := congrFun hn' j
    simp only [Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, castRank] at hj
    exact_mod_cast (show (∑ i, (v i j : ℤ) * (d i : ℤ)) = (T.dim n j : ℤ) by
      simpa only [mul_comm] using hj)
  · intro i
    have h := quotient_weight_formula T τ n (castRank (v i))
    rw [hvLeg] at h
    simpa only [castRank, Int.cast_natCast] using h.symm
  · intro k
    have hk := he k
    rw [map_sum] at hk
    simpa only [map_zsmul, hv] using hk

/-- Exact pulled-back weights are unchanged by further stage transitions. -/
theorem quotient_weight_move (τ : RankLimit T →+ ℚ) {l r : ℕ} (h : l ≤ r) (v : Rank B l) :
    (∑ j, quotientWeights T τ r j * (T.move h v j : ℚ)) =
      ∑ i, quotientWeights T τ l i * (v i : ℚ) := by
  rw [← quotient_weight_formula, ← quotient_weight_formula, rankLeg_coherent]


/-- The additive map with the given ordered list of columns. -/
def rankColumns {ι A : Type*} [Fintype ι] [AddCommGroup A] (v : ι → A) : (ι → ℤ) →+ A where
  toFun x := ∑ i, x i • v i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

@[simp] theorem rankColumns_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (v : ι → A) (i : ι) : rankColumns v (Pi.single i 1) = v i := by
  change (∑ j, Pi.single (M := fun _ : ι => ℤ) i 1 j • v j) = _
  rw [Fintype.sum_eq_single i (fun j hj => by rw [Pi.single_eq_of_ne hj, zero_smul])]
  simp

/-- Diagram version: already named finite source legs factor through a new
positive, unital, exactly weighted stage map, and simultaneously commute
with the old named target legs after moving to a common later stage. -/
theorem anchored_diagrams_caught {C : K → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (τ : RankLimit T →+ ℚ) (floor : ℕ)
    (d : I → ℕ) (a : I → RankLimit T) (ha : ∀ i, LimitCone T (a i))
    (hsum : (∑ i, d i • a i) = rankUnit T) (s : K → ℕ)
    (oldSource : ∀ k, (C k → ℤ) →+ (I → ℤ))
    (oldTarget : ∀ k, (C k → ℤ) →+ Rank B (s k))
    (h : ∀ k, (rankColumns a).comp (oldSource k) = (rankLeg T (s k)).comp (oldTarget k)) :
    ∃ n : ℕ, floor ≤ n ∧ ∃ hsn : ∀ k, s k ≤ n, ∃ v : I → Dim B n,
      (∀ i, rankLeg T n (castRank (v i)) = a i) ∧
      (∀ j, (∑ i, v i j * d i) = T.dim n j) ∧
      (∀ i, (∑ j, quotientWeights T τ n j * (v i j : ℚ)) = τ (a i)) ∧
      ∀ k, (rankColumns (fun i => castRank (v i))).comp (oldSource k) =
        (T.move (hsn k)).comp (oldTarget k) := by
  let Q := Σ k, C k
  obtain ⟨n, hn, hsn, v, hv, hd, hw, he⟩ := anchored_profile_caught T (K := Q)
    τ (max floor (Finset.univ.sup s)) d a ha hsum
    (fun q => oldSource q.1 (Pi.single q.2 1)) (fun q => s q.1)
    (fun q => oldTarget q.1 (Pi.single q.2 1))
    (fun q => DFunLike.congr_fun (h q.1) (Pi.single q.2 1))
  have hsn' (k : K) : s k ≤ n :=
    (Finset.le_sup (f := s) (Finset.mem_univ k)).trans ((le_max_right _ _).trans hn)
  refine ⟨n, (le_max_left _ _).trans hn, hsn', v, hv, hd, hw, fun k => ?_⟩
  apply rank_hom_ext_columns
  intro j
  exact he ⟨k,j⟩

end Profile

end
end FiniteStageExtraction
end AFPrimeObstruction
#print axioms AFPrimeObstruction.FiniteStageExtraction.rankLeg_eq_iff_eventual_between
#print axioms AFPrimeObstruction.FiniteStageExtraction.finite_rank_equalities_caught
#print axioms AFPrimeObstruction.FiniteStageExtraction.rank_vector_decomposition
#print axioms AFPrimeObstruction.FiniteStageExtraction.rank_hom_ext_columns
#print axioms AFPrimeObstruction.FiniteStageExtraction.finite_rank_composites_caught
#print axioms AFPrimeObstruction.FiniteStageExtraction.quotient_weight_formula
#print axioms AFPrimeObstruction.FiniteStageExtraction.anchored_profile_caught
#print axioms AFPrimeObstruction.FiniteStageExtraction.quotient_weight_move
#print axioms AFPrimeObstruction.FiniteStageExtraction.anchored_diagrams_caught
