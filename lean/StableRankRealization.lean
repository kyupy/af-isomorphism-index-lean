import FixedAmplifiedRankComparison
import StableMatrixProjections
import CompletedRankIso

/-! Concrete stabilized projection ranks of a dense finite matrix
presentation, and their invariance under any ambient unital star iso. -/
namespace AFPrimeObstruction.StableRankRealization
open scoped BigOperators ComplexOrder CStarAlgebra
open Matrix AFBratteli AFFiniteConjugacy
open AFAlgebraicLimit.Amplification
open AFPrimeObstruction.FiniteRankLift (CStage)
open FiniteStageExtraction AFContinuousGame AFContinuousGame.CanonicalRankGame
open StableRankCone StableMatrixProjections AmplifiedStageRanks StageMVN
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {R : RankSystem I}
variable {A : Type} [CStarAlgebra A]
variable {C : TracialStageChain A} {t : RankLimit R →+ ℚ} {τ : A →ₗ[ℂ] ℂ}
variable (L : MatrixChainRealization R C t τ)
local instance ambientOrder : PartialOrder A := CStarAlgebra.spectralOrder _
local instance ambientOrdered : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _

structure NamedProjection (R : RankSystem I) where
  stage : ℕ
  size : ℕ
  val : FinMatrix (CStage (R.dim stage)) size
  isProj : IsStarProjection val

def NamedProjection.image (s : NamedProjection R) : SizedProjection A :=
  ⟨s.size, (fixedTower L s.size).leg s.stage s.val, s.isProj.map _⟩

def NamedProjection.class (s : NamedProjection R) : naturalRankCone R :=
  ⟨rankLeg R s.stage (fixedRanks (R := R) s.val),
    ⟨s.stage, fun k => (flatten s.size (R.dim s.stage) s.val k).rank, rfl⟩⟩

private theorem stage_padding {m k i : ℕ} (h : m ≤ k) (p : FinMatrix (CStage (R.dim i)) m) :
    (fixedTower L k).leg i (padTo h p) = padTo h ((fixedTower L m).leg i p) :=
  matrixMap_padTo h ((normedStages L).leg i) p

/-- Stable equivalence of named projection images is exactly equality of
the canonical rank classes. Padding and cofinal stage movement are kept
separate in both directions. -/
theorem named_class_iff (s u : NamedProjection R) :
    s.class = u.class ↔ (s.image L).rel (u.image L) := by
  constructor
  · intro h
    let k := max s.size u.size
    have hs : s.size ≤ k := le_max_left _ _
    have hu : u.size ≤ k := le_max_right _ _
    have ht := congrArg Subtype.val h
    change rankLeg R s.stage (fixedRanks (R := R) s.val) =
      rankLeg R u.stage (fixedRanks (R := R) u.val) at ht
    have hx : rankLeg R s.stage (fixedRanks (R := R) (padTo hs s.val)) =
        rankLeg R u.stage (fixedRanks (R := R) (padTo hu u.val)) := by
      rw [fixedRanks_padTo _ s.isProj, fixedRanks_padTo _ u.isProj, ht]
    have he := (fixed_class_eq_iff_ambient_mvn L
      (projection_padTo hs s.isProj) (projection_padTo hu u.isProj)).mp hx
    refine ⟨k, hs, hu, ?_⟩
    rw [stage_padding L hs, stage_padding L hu] at he
    exact he
  · rintro ⟨k, hs, hu, h⟩
    change s.size ≤ k at hs
    change u.size ≤ k at hu
    change MVN (padTo hs ((fixedTower L s.size).leg s.stage s.val))
      (padTo hu ((fixedTower L u.size).leg u.stage u.val)) at h
    rw [← stage_padding L hs, ← stage_padding L hu] at h
    have he := (fixed_class_eq_iff_ambient_mvn L
      (projection_padTo hs s.isProj) (projection_padTo hu u.isProj)).mpr h
    rw [fixedRanks_padTo _ s.isProj, fixedRanks_padTo _ u.isProj] at he
    exact Subtype.ext he

def joinStage (s u : NamedProjection R) : NamedProjection R where
  stage := max s.stage u.stage
  size := s.size + u.size
  val := blockAdd ((fixedTower L s.size).transition (le_max_left _ _) s.val)
      ((fixedTower L u.size).transition (le_max_right _ _) u.val)
  isProj := projection_blockAdd (s.isProj.map ((fixedTower L s.size).transition _))
    (u.isProj.map ((fixedTower L u.size).transition _))

theorem joinStage_image (s u : NamedProjection R) :
    (joinStage L s u).image L = (s.image L).block (u.image L) := by
  dsimp only [joinStage, NamedProjection.image, SizedProjection.block]
  congr 1
  let n := max s.stage u.stage
  have hl := DFunLike.congr_fun ((fixedTower L s.size).coherent (le_max_left s.stage u.stage)) s.val
  have hr := DFunLike.congr_fun ((fixedTower L u.size).coherent (le_max_right s.stage u.stage)) u.val
  change matrixMap (Fin (s.size + u.size)) ((normedStages L).leg n)
    (blockAdd ((fixedTower L s.size).transition (le_max_left _ _) s.val)
      ((fixedTower L u.size).transition (le_max_right _ _) u.val)) = _
  rw [matrixMap_blockAdd]
  change blockAdd ((fixedTower L s.size).leg n ((fixedTower L s.size).transition (le_max_left _ _) s.val))
    ((fixedTower L u.size).leg n ((fixedTower L u.size).transition (le_max_right _ _) u.val)) = _
  simp only [StarAlgHom.comp_apply] at hl hr
  rw [hl, hr]

theorem joinStage_class (s u : NamedProjection R) :
    (joinStage L s u).class = s.class + u.class := by
  apply Subtype.ext
  change rankLeg R (max s.stage u.stage) (fixedRanks (R := R)
    (blockAdd ((fixedTower L s.size).transition (le_max_left _ _) s.val)
      ((fixedTower L u.size).transition (le_max_right _ _) u.val))) =
    rankLeg R s.stage (fixedRanks (R := R) s.val) + rankLeg R u.stage (fixedRanks (R := R) u.val)
  rw [fixedRanks_blockAdd (s.isProj.map _) (u.isProj.map _), map_add,
    ← fixedRanks_move L _ s.isProj, ← fixedRanks_move L _ u.isProj,
    rankLeg_coherent, rankLeg_coherent]

private def prefixProjection (d r : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i => if i.val < r then 1 else 0)

private theorem prefixProjection_isProj (d r : ℕ) : IsStarProjection (prefixProjection d r) := by
  refine ⟨?_, ?_⟩
  · change prefixProjection d r * prefixProjection d r = prefixProjection d r
    rw [prefixProjection, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i.val < r <;> simp [h]
  · change star (prefixProjection d r) = prefixProjection d r
    ext a b
    by_cases h : a = b
    · subst b
      by_cases h : a.val < r <;> simp [prefixProjection, Matrix.star_apply, h]
    · simp [prefixProjection, Matrix.star_apply, h, Ne.symm h]

private theorem prefixProjection_rank {d r : ℕ} (h : r ≤ d) :
    (prefixProjection d r).rank = r := by
  let e : Fin r ≃ {a : Fin d // a.val < r} :=
    ⟨fun a => ⟨⟨a.val, a.isLt.trans_le h⟩, a.isLt⟩,
      fun a => ⟨a.val.val, a.property⟩, fun _ => rfl, fun _ => rfl⟩
  have ht := trace_projection_eq_rank (prefixProjection_isProj d r)
  rw [prefixProjection, trace_diagonal, Finset.sum_boole, ← Fintype.card_subtype, ← Fintype.card_congr e,
    Fintype.card_fin] at ht
  apply (Nat.cast_injective (R := ℂ))
  exact ht.symm

include L in
theorem named_class_onto : Function.Surjective (NamedProjection.class (R := R)) := by
  intro a
  obtain ⟨i, z, hz⟩ := a.property
  let m := Finset.univ.sup z
  let p : Stage (fun k => m * R.dim i k) := fun k => prefixProjection _ (z k)
  have hp : IsStarProjection p := ⟨funext (fun k => (prefixProjection_isProj _ _).isIdempotentElem.eq),
    funext (fun k => (prefixProjection_isProj _ _).isSelfAdjoint.star_eq)⟩
  let F := flatten m (R.dim i)
  let s : NamedProjection R := ⟨i, m, F.symm p, hp.map F.symm⟩
  refine ⟨s, Subtype.ext ?_⟩
  change rankLeg R i (fixedRanks (R := R) (F.symm p)) = a.val
  rw [← hz]
  congr 1
  funext k
  change ((F (F.symm p) k).rank : ℤ) = (z k : ℤ)
  rw [StarAlgEquiv.apply_symm_apply]
  have hm := Finset.le_sup (f := z) (Finset.mem_univ k)
  exact congrArg (Nat.cast : ℕ → ℤ)
    (prefixProjection_rank (hm.trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (L.point i k).isLt))))

def namedUnit (R : RankSystem I) : NamedProjection R := ⟨0, 1, 1, IsStarProjection.one _⟩

omit [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] in
theorem namedUnit_class : (namedUnit R).class = naturalRankUnit R := by
  apply Subtype.ext
  change rankLeg R 0 (fixedRanks (R := R) (1 : FinMatrix (CStage (R.dim 0)) 1)) = rankUnit R
  rw [← rankLeg_dim R 0]
  congr 1
  funext k
  change ((flatten 1 (R.dim 0) 1 k).rank : ℤ) = (R.dim 0 k : ℤ)
  simp only [map_one, Pi.one_apply, Matrix.rank_one, Fintype.card_fin, one_mul]

theorem namedUnit_image : (namedUnit R).image L = SizedProjection.unit A := by
  dsimp only [namedUnit, NamedProjection.image, SizedProjection.unit]
  congr 1
  exact map_one ((fixedTower L 1).leg 0)

theorem named_approximate (p : SizedProjection A) : ∃ s : NamedProjection R, p.rel (s.image L) := by
  let D := fixedTower L p.size
  obtain ⟨i, q, hq, hn⟩ := AFAlgebraicLimit.ProjectionApproximation.projection_approx_of_dense_ranges
    D.leg (fun n => NonUnitalStarAlgHom.isometry _ (D.injective n)) D.dense p.isProj
    (show (0:ℝ) < 1 by norm_num)
  have hnv : ‖p.val-D.leg i q‖ < 1 := by rwa [norm_sub_rev]
  obtain ⟨v, hpv, hqv⟩ := ProjectionPerturbation.murray_von_neumann_of_norm_sub_lt_one
    p.isProj (hq.map (D.leg i)) hnv
  refine ⟨⟨i, p.size, q, hq⟩, p.size, le_rfl, le_rfl, ?_⟩
  change MVN (padTo (le_refl p.size) p.val) (padTo (le_refl p.size) (D.leg i q))
  simp only [padTo_refl]
  exact ⟨v, hpv, hqv⟩

def model : Model (naturalRankCone R) (naturalRankUnit R) where
  Projection := SizedProjection A
  StageProjection := NamedProjection R
  rel := SizedProjection.setoid
  image := NamedProjection.image L
  ranks := NamedProjection.class
  approximate := named_approximate L
  rank_iff := named_class_iff L
  ranks_onto := named_class_onto L
  sumProjection := SizedProjection.block
  sum_respects := SizedProjection.rel_block
  sumStage := joinStage L
  sum_image s u := (joinStage_image L s u) ▸ SizedProjection.rel_refl _
  sum_ranks := joinStage_class L
  unitStage := namedUnit R
  unit_ranks := namedUnit_class

section Transport
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable {Q : RankSystem J}
variable {B : Type} [CStarAlgebra B] {CB : TracialStageChain B}
variable {tB : RankLimit Q →+ ℚ} {τB : B →ₗ[ℂ] ℂ}
variable (N : MatrixChainRealization Q CB tB τB)

def transport (F : A ≃⋆ₐ[ℂ] B) : Transport (model L) (model N) where
  equiv := SizedProjection.iso F
  rel_iff := SizedProjection.iso_rel_iff F
  sum_rel p q := (SizedProjection.iso_block F p q) ▸ SizedProjection.rel_refl _
  unit_rel := by
    change ((SizedProjection.iso F) ((namedUnit R).image L)).rel ((namedUnit Q).image N)
    rw [namedUnit_image, namedUnit_image, SizedProjection.iso_unit]
    exact SizedProjection.rel_refl _

/-- The concrete canonical rank cone, group and unit are invariant under
any ambient unital complex star isomorphism of supplied dense presentations. -/
def rankIso_of_ambient_starIso (F : A ≃⋆ₐ[ℂ] B) :
    QuotientRankIntertwining.ConeUnitIso R Q :=
  (transport L N F).canonicalConeUnitIso

include L N in
/-- Two supplied dense matrix presentations have isomorphic ambient
algebras exactly when their canonical scaled ordered rank groups agree. -/
theorem ambient_starIso_iff_rankIso :
    Nonempty (A ≃⋆ₐ[ℂ] B) ↔ Nonempty (QuotientRankIntertwining.ConeUnitIso R Q) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨rankIso_of_ambient_starIso L N F⟩
  · rintro ⟨G⟩
    obtain ⟨F, _⟩ := QuotientRankIntertwining.completed_star_iso_of_rank_iso G L N
    exact ⟨F⟩

end Transport
end
end AFPrimeObstruction.StableRankRealization

#print axioms AFPrimeObstruction.StableRankRealization.named_class_iff
#print axioms AFPrimeObstruction.StableRankRealization.named_class_onto
#print axioms AFPrimeObstruction.StableRankRealization.rankIso_of_ambient_starIso

#print axioms AFPrimeObstruction.StableRankRealization.ambient_starIso_iff_rankIso
