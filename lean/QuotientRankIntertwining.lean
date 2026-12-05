import AnchoredRankDiagrams

/-! Exact alternating refinements on canonical rank systems.
No AF realization or metric chart is constructed here. -/
namespace AFPrimeObstruction
namespace QuotientRankIntertwining
noncomputable section

open FiniteStageExtraction
open scoped BigOperators

variable {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
  [∀ n, DecidableEq (A n)] [∀ n, DecidableEq (B n)]
variable (RA : RankSystem A) (RB : RankSystem B)

/-- An order-unit isomorphism of the two canonical scaled rank quotients. -/
structure ConeUnitIso where
  equiv : RankLimit RA ≃+ RankLimit RB
  cone_iff : ∀ x, LimitCone RA x ↔ LimitCone RB (equiv x)
  map_unit : equiv (rankUnit RA) = rankUnit RB

def ConeUnitIso.symm (E : ConeUnitIso RA RB) : ConeUnitIso RB RA where
  equiv := E.equiv.symm
  cone_iff x := by simpa only [E.equiv.apply_symm_apply] using (E.cone_iff (E.equiv.symm x)).symm
  map_unit := E.equiv.symm_apply_eq.mpr E.map_unit.symm

omit [∀ n, Fintype (A n)] in
private theorem basis_is_positive (n : ℕ) (k : A n) :
    LimitCone RA (rankLeg RA n (Pi.single k 1)) := by
  refine ⟨n, (fun l => if l = k then 1 else 0), ?_⟩
  change rankLeg RA n (castRank (fun l => if l = k then 1 else 0)) = _
  congr 1
  funext l
  by_cases h : l = k <;> simp [h, castRank]

private theorem basis_scale (n : ℕ) :
    (∑ k, RA.dim n k • rankLeg RA n (Pi.single k 1)) = rankUnit RA := by
  have h := rank_vector_decomposition (castRank (RA.dim n))
  have hh := congrArg (rankLeg RA n) h
  rw [map_sum, rankLeg_dim] at hh
  simpa only [map_zsmul, map_nsmul, castRank, natCast_zsmul] using hh

/-- A natural multiplicity leg that realizes the ordered quotient map on
each basis element and carries the exact finite dimension vector. -/
structure Leg (E : ConeUnitIso RA RB) (i j : ℕ) where
  col : A i → Dim B j
  dim_eq : ∀ l, (∑ k, col k l * RA.dim i k) = RB.dim j l
  label : ∀ k, rankLeg RB j (castRank (col k)) = E.equiv (rankLeg RA i (Pi.single k 1))

variable {RA RB} {E : ConeUnitIso RA RB} {i j : ℕ}

def Leg.hom (F : Leg RA RB E i j) : Rank A i →+ Rank B j :=
  rankColumns (fun k => castRank (F.col k))

omit [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)] in
theorem Leg.on_basis (F : Leg RA RB E i j) (k : A i) :
    F.hom (Pi.single k 1) = castRank (F.col k) :=
  rankColumns_single _ _

omit [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)] in
theorem Leg.commutes (F : Leg RA RB E i j) :
    (rankLeg RB j).comp F.hom = E.equiv.toAddMonoidHom.comp (rankLeg RA i) := by
  apply rank_hom_ext_columns
  intro k
  exact (congrArg (rankLeg RB j) (F.on_basis k)).trans (F.label k)

omit [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)] in
theorem Leg.unit (F : Leg RA RB E i j) :
    F.hom (castRank (RA.dim i)) = castRank (RB.dim j) := by
  funext l
  change (∑ k, (castRank (RA.dim i) k) • castRank (F.col k)) l = castRank (RB.dim j) l
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_id, castRank]
  simpa only [Nat.cast_sum, Nat.cast_mul, mul_comm] using congrArg (Nat.cast : ℕ → ℤ) (F.dim_eq l)

/-- The trace pullback is exact on every integer vector. No analytic trace
on a matrix chain is needed; the functional can be any rational additive
functional on the target quotient. -/
theorem Leg.pullback_weights (F : Leg RA RB E i j) (τ : RankLimit RB →+ ℚ)
    (x : Rank A i) :
    (∑ l, quotientWeights RB τ j l * (F.hom x l : ℚ)) =
      ∑ k, quotientWeights RA (τ.comp E.equiv.toAddMonoidHom) i k * (x k : ℚ) := by
  rw [← quotient_weight_formula, ← quotient_weight_formula]
  exact congrArg τ (DFunLike.congr_fun F.commutes x)

omit [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)] in
private theorem columns_label (E : ConeUnitIso RA RB) (i : ℕ) :
    rankColumns (fun k => E.equiv (rankLeg RA i (Pi.single k 1))) =
      E.equiv.toAddMonoidHom.comp (rankLeg RA i) := by
  apply rank_hom_ext_columns
  intro k
  rw [rankColumns_single]
  rfl

omit [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)] in
/-- An initial positive multiplicity leg realizing the quotient isomorphism
can be chosen into any sufficiently late stage on the other side. -/
theorem initial_leg (E : ConeUnitIso RA RB) (i floor : ℕ) :
    ∃ j : ℕ, floor ≤ j ∧ Nonempty (Leg RA RB E i j) := by
  let a (k : A i) := E.equiv (rankLeg RA i (Pi.single k 1))
  have hp (k : A i) : LimitCone RB (a k) := (E.cone_iff _).mp (basis_is_positive RA i k)
  have hu : (∑ k, RA.dim i k • a k) = rankUnit RB := by
    have h := congrArg E.equiv (basis_scale RA i)
    simpa only [map_sum, map_nsmul, E.map_unit] using h
  obtain ⟨j, hj, v, hv, hd⟩ := finite_common_stage RB (canonicalLimit RB) floor (RA.dim i) a hp hu
  exact ⟨j, hj, ⟨⟨v, hd, hv⟩⟩⟩

/-- Extend one old leg on the opposite side. The exact composite equals the
actual connecting rank map, not merely its image in the quotient. -/
theorem opposite_leg (F : Leg RA RB E i j) (floor : ℕ) :
    ∃ k : ℕ, floor ≤ k ∧ ∃ h : i ≤ k, ∃ G : Leg RB RA E.symm j k,
      G.hom.comp F.hom = RA.move h := by
  let a (l : B j) := E.equiv.symm (rankLeg RB j (Pi.single l 1))
  have hp (l : B j) : LimitCone RA (a l) :=
    (E.symm.cone_iff _).mp (basis_is_positive RB j l)
  have hu : (∑ l, RB.dim j l • a l) = rankUnit RA := by
    have h := congrArg E.equiv.symm (basis_scale RB j)
    have he : E.equiv.symm (rankUnit RB) = rankUnit RA := E.symm.map_unit
    simpa only [map_sum, map_nsmul, he] using h
  have he : (rankColumns a).comp F.hom = (rankLeg RA i).comp (AddMonoidHom.id (Rank A i)) := by
    apply AddMonoidHom.ext
    intro x
    change rankColumns a (F.hom x) = rankLeg RA i x
    rw [show rankColumns a = E.equiv.symm.toAddMonoidHom.comp (rankLeg RB j) from columns_label E.symm j]
    have hh := DFunLike.congr_fun F.commutes x
    change rankLeg RB j (F.hom x) = E.equiv (rankLeg RA i x) at hh
    rw [AddMonoidHom.comp_apply, hh]
    exact E.equiv.symm_apply_apply _
  obtain ⟨k, hk, hk', v, hv, hd, _, hq⟩ :=
    anchored_diagrams_caught RA (K := PUnit.{1}) (C := fun _ => A i)
      (0 : RankLimit RA →+ ℚ) floor (RB.dim j) a hp hu (fun _ => i)
      (fun _ => F.hom) (fun _ => AddMonoidHom.id (Rank A i)) (fun _ => he)
  refine ⟨k, hk, hk' PUnit.unit, ⟨v, hd, hv⟩, ?_⟩
  exact hq PUnit.unit


omit [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)] in
/-- Every nonzero source basis class has a nonzero representing column in
a compatible leg. In an actual matrix presentation this gives the usual
nonzero-column condition for the positive multiplicity matrix. -/
theorem Leg.column_nonzero (F : Leg RA RB E i j) (k : A i)
    (hk : rankLeg RA i (Pi.single k 1) ≠ 0) : F.col k ≠ 0 := by
  intro hz
  have hl := F.label k
  rw [hz] at hl
  have hcast : castRank (0 : Dim B j) = 0 := by funext _; rfl
  rw [hcast, map_zero] at hl
  exact hk (E.equiv.injective (hl.symm.trans (map_zero E.equiv).symm))

/-- One full alternating cofinal cycle. Both indices are strictly greater
than the previous indices and can exceed arbitrary input floors. The two
triangles commute exactly on finite rank vectors. -/
theorem alternating_cycle (F : Leg RA RB E i j) (floorA floorB : ℕ) :
    ∃ k l : ℕ, floorA ≤ k ∧ floorB ≤ l ∧ ∃ hik : i < k, ∃ hjl : j < l,
      ∃ G : Leg RB RA E.symm j k, ∃ F' : Leg RA RB E k l,
        G.hom.comp F.hom = RA.move hik.le ∧ F'.hom.comp G.hom = RB.move hjl.le := by
  obtain ⟨k, hk, hik, G, hg⟩ := opposite_leg F (max floorA (i+1))
  obtain ⟨l, hl, hjl, F', hf⟩ := opposite_leg G (max floorB (j+1))
  have hki : i < k := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hk)
  have hlj : j < l := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hl)
  let F'' : Leg RA RB E k l := F'
  exact ⟨k, l, (le_max_left _ _).trans hk, (le_max_left _ _).trans hl,
    hki, hlj, G, F'', hg, hf⟩

/-- Finite state retaining exactly a chosen forward leg and both its stage
indices; an extension carries the intermediate backward leg. -/
structure State (E : ConeUnitIso RA RB) where
  left : ℕ
  right : ℕ
  forward : Leg RA RB E left right

structure Extension (E : ConeUnitIso RA RB) (s t : State E) where
  left_lt : s.left < t.left
  right_lt : s.right < t.right
  backward : Leg RB RA E.symm s.right t.left
  left_commutes : backward.hom.comp s.forward.hom = RA.move left_lt.le
  right_commutes : t.forward.hom.comp backward.hom = RB.move right_lt.le

omit [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)] in
theorem state_initial (E : ConeUnitIso RA RB) (floorA floorB : ℕ) :
    ∃ s : State E, floorA ≤ s.left ∧ floorB ≤ s.right := by
  obtain ⟨j, hj, ⟨F⟩⟩ := initial_leg E floorA floorB
  exact ⟨⟨floorA, j, F⟩, le_rfl, hj⟩

theorem state_extend (s : State E) (floorA floorB : ℕ) :
    ∃ t : State E, floorA ≤ t.left ∧ floorB ≤ t.right ∧ Nonempty (Extension E s t) := by
  obtain ⟨k, l, hk, hl, hi, hj, G, F', hg, hf⟩ := alternating_cycle s.forward floorA floorB
  exact ⟨⟨k, l, F'⟩, hk, hl, ⟨⟨hi, hj, G, hg, hf⟩⟩⟩

end
end QuotientRankIntertwining
end AFPrimeObstruction
#print axioms AFPrimeObstruction.QuotientRankIntertwining.Leg.commutes
#print axioms AFPrimeObstruction.QuotientRankIntertwining.Leg.unit
#print axioms AFPrimeObstruction.QuotientRankIntertwining.Leg.pullback_weights
#print axioms AFPrimeObstruction.QuotientRankIntertwining.Leg.column_nonzero
#print axioms AFPrimeObstruction.QuotientRankIntertwining.initial_leg
#print axioms AFPrimeObstruction.QuotientRankIntertwining.opposite_leg
#print axioms AFPrimeObstruction.QuotientRankIntertwining.alternating_cycle
#print axioms AFPrimeObstruction.QuotientRankIntertwining.state_initial
#print axioms AFPrimeObstruction.QuotientRankIntertwining.state_extend
