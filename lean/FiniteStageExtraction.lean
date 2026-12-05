import FiniteRankLift
import Mathlib.Algebra.Colimit.DirectLimit

/-! Simultaneous finite representatives from a sequential dimension-group
limit. Equality is only reflected eventually and only for a specified pair;
no injectivity of individual stage maps is assumed. -/
namespace AFPrimeObstruction
namespace FiniteStageExtraction

open scoped BigOperators

abbrev Rank (B : ℕ → Type*) (n : ℕ) := B n → ℤ
abbrev Dim (B : ℕ → Type*) (n : ℕ) := B n → ℕ

def castRank {B : ℕ → Type*} {n : ℕ} (d : Dim B n) : Rank B n :=
  fun j => (d j : ℤ)

structure RankSystem (B : ℕ → Type*) where
  dim : ∀ n, Dim B n
  move : ∀ {n m : ℕ}, n ≤ m → Rank B n →+ Rank B m
  move_refl : ∀ {n : ℕ} (x : Rank B n), move (le_refl n) x = x
  move_trans : ∀ {n m k : ℕ} (h : n ≤ m) (g : m ≤ k) (x : Rank B n),
    move g (move h x) = move (h.trans g) x
  move_nonneg : ∀ {n m : ℕ} (h : n ≤ m) {x : Rank B n},
    (∀ j, 0 ≤ x j) → ∀ j, 0 ≤ move h x j
  move_dim : ∀ {n m : ℕ} (h : n ≤ m), move h (castRank (dim n)) = castRank (dim m)

/-- Additive legs of a sequential direct limit with the standard elementary
properties of the colimit quotient, and the compatible dimension vector. -/
structure LimitInterface {B : ℕ → Type*} (T : RankSystem B)
    (G : Type*) [AddCommGroup G] where
  leg : ∀ n, Rank B n →+ G
  unit : G
  leg_dim : ∀ n, leg n (castRank (T.dim n)) = unit
  coherent : ∀ {n m : ℕ} (h : n ≤ m) (x : Rank B n), leg m (T.move h x) = leg n x
  eventually_equal : ∀ (n : ℕ) (x y : Rank B n), leg n x = leg n y →
    ∃ m : ℕ, ∃ h : n ≤ m, T.move h x = T.move h y

variable {B : ℕ → Type*} (T : RankSystem B)
variable {G : Type*} [AddCommGroup G] (L : LimitInterface T G)

/-- A positive lift is an occurrence of a nonnegative coordinate vector at
some stage (possibly a different stage for each element of the list). -/
def PositivelyRepresented (x : G) : Prop :=
  ∃ n : ℕ, ∃ v : Dim B n, L.leg n (castRank v) = x

theorem lift_natural_toLater {n m : ℕ} (h : n ≤ m) (x : Dim B n) :
    ∃ y : Dim B m, castRank y = T.move h (castRank x) := by
  refine ⟨fun j => (T.move h (castRank x) j).toNat, ?_⟩
  funext j
  exact Int.toNat_of_nonneg (T.move_nonneg h (fun j => Int.natCast_nonneg (x j)) j)

/-- A finite list of individually positive representatives can be realized
simultaneously, arbitrarily late. If its multiplicity-weighted sum is the limit
unit, one further stage suffices to make that equality exact on rank vectors. -/
theorem finite_common_stage {I : Type*} [Fintype I] (floor : ℕ)
    (d : I → ℕ) (a : I → G) (hp : ∀ i, PositivelyRepresented T L (a i))
    (hs : (∑ i, d i • a i) = L.unit) :
    ∃ n : ℕ, floor ≤ n ∧ ∃ v : I → Dim B n,
      (∀ i, L.leg n (castRank (v i)) = a i) ∧
      ∀ j, (∑ i, v i j * d i) = T.dim n j := by
  classical
  choose n z hn using hp
  let s := max floor (Finset.univ.sup n)
  have hns (i : I) : n i ≤ s := (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (le_max_right _ _)
  let x (i : I) : Rank B s := T.move (hns i) (castRank (z i))
  have hx (i : I) : L.leg s (x i) = a i := (L.coherent (hns i) _).trans (hn i)
  have hs' : L.leg s (∑ i, d i • x i) = L.leg s (castRank (T.dim s)) := by
    simp only [map_sum, map_nsmul, hx, hs, L.leg_dim]
  obtain ⟨m, hm, he⟩ := L.eventually_equal s _ _ hs'
  choose v hv using (fun i => lift_natural_toLater T ((hns i).trans hm) (z i))
  have hvx (i : I) : castRank (v i) = T.move hm (x i) :=
    (hv i).trans (T.move_trans (hns i) hm _).symm
  refine ⟨m, (le_max_left _ _).trans hm, v, fun i => ?_, fun j => ?_⟩
  · rw [hvx i, L.coherent hm, hx]
  · rw [map_sum, T.move_dim] at he
    have hsum : (∑ i, d i • castRank (v i)) = castRank (T.dim m) := by
      simpa only [map_nsmul, hvx] using he
    have hj := congrFun hsum j
    simp only [Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, castRank] at hj
    exact_mod_cast (show (∑ i, (v i j : ℤ) * (d i : ℤ)) = (T.dim m j : ℤ) by
      simpa only [mul_comm] using hj)



section QuotientLimit
noncomputable section

/-- Package the exact transition maps as a Mathlib directed system. -/
instance (T : RankSystem B) :
    DirectedSystem (Rank B) (fun {_ _} h => T.move h) where
  map_self := by intro n x; exact T.move_refl x
  map_map := by intro k j i h g x; exact T.move_trans h g x

abbrev RankLimit (T : RankSystem B) :=
  DirectLimit (Rank B) (fun _ _ h => T.move h)

def rankLeg (T : RankSystem B) (n : ℕ) : Rank B n →+ RankLimit T where
  toFun x := Quotient.mk _ ⟨n, x⟩
  map_zero' := (DirectLimit.zero_def (f := fun _ _ h => T.move h) n).symm
  map_add' x y := (DirectLimit.add_def (f := fun _ _ h => T.move h) n x y).symm

theorem rankLeg_coherent (T : RankSystem B) {n m : ℕ} (h : n ≤ m) (x : Rank B n) :
    rankLeg T m (T.move h x) = rankLeg T n x :=
  DirectLimit.mk_apply (f := fun _ _ g => T.move g) n m x h

/-- The equality interface is an exact theorem for the actual Mathlib
direct-limit quotient of the additive groups. -/
theorem rankLeg_eq_iff_eventual (T : RankSystem B) (n : ℕ) (x y : Rank B n) :
    rankLeg T n x = rankLeg T n y ↔
      ∃ m : ℕ, ∃ h : n ≤ m, T.move h x = T.move h y := by
  constructor
  · intro hh
    have he := Quotient.exact hh
    change ∃ m : ℕ, ∃ hx : n ≤ m, ∃ hy : n ≤ m, T.move hx x = T.move hy y at he
    obtain ⟨m, hx, _, hm⟩ := he
    exact ⟨m, hx, hm⟩
  · rintro ⟨m, h, he⟩
    rw [← rankLeg_coherent T h x, ← rankLeg_coherent T h y, he]

/-- The compatible dimension class in the direct limit. -/
def rankUnit (T : RankSystem B) : RankLimit T := rankLeg T 0 (castRank (T.dim 0))

theorem rankLeg_dim (T : RankSystem B) (n : ℕ) :
    rankLeg T n (castRank (T.dim n)) = rankUnit T := by
  rw [← T.move_dim (Nat.zero_le n), rankLeg_coherent]
  rfl

def canonicalLimit (T : RankSystem B) : LimitInterface T (RankLimit T) where
  leg := rankLeg T
  unit := rankUnit T
  leg_dim := rankLeg_dim T
  coherent := rankLeg_coherent T
  eventually_equal n x y := (rankLeg_eq_iff_eventual T n x y).mp

/-- The usual direct-limit cone: classes of nonnegative finite vectors. -/
def LimitCone (T : RankSystem B) (x : RankLimit T) : Prop :=
  PositivelyRepresented T (canonicalLimit T) x

theorem rankLimitCone_add (T : RankSystem B) {x y : RankLimit T}
    (hx : LimitCone T x) (hy : LimitCone T y) : LimitCone T (x+y) := by
  obtain ⟨n, a, ha⟩ := hx
  obtain ⟨m, b, hb⟩ := hy
  let k := max n m
  obtain ⟨a', ha'⟩ := lift_natural_toLater T (le_max_left n m) a
  obtain ⟨b', hb'⟩ := lift_natural_toLater T (le_max_right n m) b
  refine ⟨k, fun j => a' j + b' j, ?_⟩
  change rankLeg T k (castRank (fun j => a' j + b' j)) = _
  have hab : castRank (fun j => a' j + b' j) = castRank a' + castRank b' :=
    funext (fun _ => Int.natCast_add _ _)
  rw [hab, map_add, ha', hb', rankLeg_coherent, rankLeg_coherent]
  exact congrArg₂ (· + ·) ha hb

theorem rankLimitCone_proper (T : RankSystem B) {x : RankLimit T}
    (hx : LimitCone T x) (hy : LimitCone T (-x)) : x = 0 := by
  obtain ⟨n, a, ha⟩ := hx
  obtain ⟨m, b, hb⟩ := hy
  let k := max n m
  let a' := T.move (le_max_left n m) (castRank a)
  let b' := T.move (le_max_right n m) (castRank b)
  have haz : rankLeg T k a' = x := (rankLeg_coherent T (le_max_left n m) _).trans ha
  have hbz : rankLeg T k b' = -x := (rankLeg_coherent T (le_max_right n m) _).trans hb
  have hsum : rankLeg T k (a'+b') = rankLeg T k 0 := by
    rw [map_add, haz, hbz, add_neg_cancel, map_zero]
  obtain ⟨p, hp, he⟩ := (rankLeg_eq_iff_eventual T k _ _).mp hsum
  have hzero : T.move hp a' = 0 := by
    funext j
    have ha' : 0 ≤ T.move hp a' j :=
      T.move_nonneg hp (T.move_nonneg (le_max_left n m) (fun j => Int.natCast_nonneg (a j))) j
    have hb' : 0 ≤ T.move hp b' j :=
      T.move_nonneg hp (T.move_nonneg (le_max_right n m) (fun j => Int.natCast_nonneg (b j))) j
    have hj := congrFun he j
    rw [map_add, map_zero, Pi.add_apply, Pi.zero_apply] at hj
    change T.move hp a' j = 0
    omega
  have he' := rankLeg_coherent T hp a'
  rw [hzero, map_zero, haz] at he'
  exact he'.symm

/-- Transferring a rank-limit presentation through an additive equivalence
does not change the stage equality criterion. -/
def mapLimit (T : RankSystem B) {A : Type*} [AddCommGroup A] (E : RankLimit T ≃+ A) :
    LimitInterface T A where
  leg n := E.toAddMonoidHom.comp (rankLeg T n)
  unit := E (rankUnit T)
  leg_dim n := congrArg E (rankLeg_dim T n)
  coherent h x := congrArg E (rankLeg_coherent T h x)
  eventually_equal n x y h := (rankLeg_eq_iff_eventual T n x y).mp (E.injective h)

theorem mapLimit_positive_iff (T : RankSystem B) {A : Type*} [AddCommGroup A]
    (E : RankLimit T ≃+ A) (x : A) :
    PositivelyRepresented T (mapLimit T E) x ↔ LimitCone T (E.symm x) := by
  constructor
  · rintro ⟨n, d, h⟩
    refine ⟨n, d, ?_⟩
    exact E.injective (h.trans (E.apply_symm_apply x).symm)
  · rintro ⟨n, d, h⟩
    exact ⟨n, d, (congrArg E h).trans (E.apply_symm_apply x)⟩

end
end QuotientLimit

section TraceLift

open AFTraceKernel FiniteRankLift
variable {I H : Type*} [Fintype I] [DecidableEq I] [AddCommGroup H]
variable [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)]

/-- From the direct-limit interface all the way to an actual weighted-trace
finite matrix embedding, without assuming the selected stage leg injective. -/
theorem lift_into_later_stage
    (L : LimitInterface T (AFTraceKernel.Group H)) (floor : ℕ)
    (d : I → ℕ) (r : I → ℚ) (a : I → AFTraceKernel.Group H)
    (hp : ∀ i, PositivelyRepresented T L (a i))
    (hr : ∀ i, traceQ (a i) = r i) (hne : ∀ i, a i ≠ 0)
    (hs : (∑ i, d i • a i) = L.unit) :
    ∃ n : ℕ, floor ≤ n ∧
      ∃ v : I → Dim B n, (∀ i, L.leg n (castRank (v i)) = a i) ∧
        ∃ F : Stage d →⋆ₐ[ℂ] Stage (T.dim n), Function.Injective F ∧
          ∀ x, weightedTrace (rankWeights (L.leg n)) (F x) = weightedTrace r x := by
  obtain ⟨n, hn, v, hv, hdim⟩ := finite_common_stage T L floor d a hp hs
  let m := fun j i => v i j
  have hrank (i : I) : (∑ j, rankWeights (L.leg n) j * (m j i : ℚ)) = r i := by
    have h := rank_trace_formula (L.leg n) (castRank (v i))
    rw [hv, hr] at h
    simpa only [castRank, Int.cast_natCast, m] using h.symm
  have hcol (i : I) : ∃ j, 0 < m j i := by
    by_contra! hh
    have hv0 : castRank (v i) = 0 := by
      funext j
      simpa only [castRank, Pi.zero_apply, Int.natCast_eq_zero] using
        Nat.eq_zero_of_le_zero (hh j)
    exact hne i (by rw [← hv i, hv0, map_zero])
  exact ⟨n, hn, v, hv, blockLift d (T.dim n) m hdim,
    blockLift_injective d (T.dim n) m hdim hcol,
    blockLift_weightedTrace d (T.dim n) m hdim _ r hrank⟩


/-- If a concrete ordered group is identified with the quotient by its scale
and positive cone, a finite occurrence profile lifts to an arbitrarily late
finite complex matrix stage with its exact rank-one trace weights. -/
theorem lift_from_quotient_scaled
    (E : RankLimit T ≃+ AFTraceKernel.Group H) (u : AFTraceKernel.Group H)
    (hunit : E (rankUnit T) = u) (hpos : ∀ x, Pos x → LimitCone T (E.symm x))
    (floor : ℕ) (d : I → ℕ) (r : I → ℚ) (h : FiniteTraceProfile.Occurs d r u) :
    ∃ n : ℕ, floor ≤ n ∧
      ∃ F : Stage d →⋆ₐ[ℂ] Stage (T.dim n), Function.Injective F ∧
        ∀ x, weightedTrace (rankWeights (E.toAddMonoidHom.comp (rankLeg T n))) (F x) =
          weightedTrace r x := by
  obtain ⟨a, ha, hs⟩ := h
  let L := mapLimit T E
  have hp (i : I) : PositivelyRepresented T L (a i) :=
    (mapLimit_positive_iff T E (a i)).mpr (hpos _ (ha i).1)
  obtain ⟨n, hn, _, _, F, hF, ht⟩ :=
    lift_into_later_stage T L floor d r a hp (fun i => (ha i).2.2) (fun i => (ha i).2.1) (hs.trans hunit.symm)
  exact ⟨n, hn, F, hF, ht⟩

end TraceLift

end FiniteStageExtraction
end AFPrimeObstruction
#print axioms AFPrimeObstruction.FiniteStageExtraction.finite_common_stage
#print axioms AFPrimeObstruction.FiniteStageExtraction.rankLeg_eq_iff_eventual
#print axioms AFPrimeObstruction.FiniteStageExtraction.rankLeg_dim
#print axioms AFPrimeObstruction.FiniteStageExtraction.rankLimitCone_add
#print axioms AFPrimeObstruction.FiniteStageExtraction.rankLimitCone_proper
#print axioms AFPrimeObstruction.FiniteStageExtraction.mapLimit_positive_iff
#print axioms AFPrimeObstruction.FiniteStageExtraction.lift_into_later_stage
#print axioms AFPrimeObstruction.FiniteStageExtraction.lift_from_quotient_scaled
