import QuotientRankIntertwining

/-! Abstract stabilized projection model: stagewise approximation and
faithful finite ranks give a functorial cone and a scaled group.
The concrete matrix amplifier and its geometry are separate inputs. -/
namespace AFPrimeObstruction.StableRankCone
open FiniteStageExtraction QuotientRankIntertwining
noncomputable section

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {C : AddSubmonoid X} {D : AddSubmonoid Y}

/-- The checked seam from stabilized projection representatives to the
concrete natural-rank cone. `rel` is the stabilized MvN relation;
the interface assumes neither an ambient cone isomorphism nor a K₀ functor. -/
structure Model {X : Type*} [AddCommGroup X] (C : AddSubmonoid X) (u : C) where
  Projection : Type*
  StageProjection : Type*
  rel : Setoid Projection
  image : StageProjection → Projection
  ranks : StageProjection → C
  approximate : ∀ p, ∃ s, rel.r p (image s)
  rank_iff : ∀ s t, ranks s = ranks t ↔ rel.r (image s) (image t)
  ranks_onto : Function.Surjective ranks
  sumProjection : Projection → Projection → Projection
  sum_respects : ∀ {p q r s}, rel.r p q → rel.r r s →
    rel.r (sumProjection p r) (sumProjection q s)
  sumStage : StageProjection → StageProjection → StageProjection
  sum_image : ∀ s t, rel.r (image (sumStage s t)) (sumProjection (image s) (image t))
  sum_ranks : ∀ s t, ranks (sumStage s t) = ranks s + ranks t
  unitStage : StageProjection
  unit_ranks : ranks unitStage = u

variable {u : C} {v : D}

def Model.classOf (M : Model C u) (p : M.Projection) : C :=
  M.ranks (Classical.choose (M.approximate p))

theorem Model.classOf_eq_iff (M : Model C u) (p q : M.Projection) :
    M.classOf p = M.classOf q ↔ M.rel.r p q := by
  rw [Model.classOf, Model.classOf, M.rank_iff]
  have hp := Classical.choose_spec (M.approximate p)
  have hq := Classical.choose_spec (M.approximate q)
  exact ⟨fun h => M.rel.iseqv.trans hp (M.rel.iseqv.trans h (M.rel.iseqv.symm hq)),
    fun h => M.rel.iseqv.trans (M.rel.iseqv.symm hp) (M.rel.iseqv.trans h hq)⟩

theorem Model.classOf_image (M : Model C u) (s : M.StageProjection) :
    M.classOf (M.image s) = M.ranks s :=
  (M.rank_iff _ _).mpr (M.rel.iseqv.symm (Classical.choose_spec (M.approximate (M.image s))))

def Model.represent (M : Model C u) (a : C) : M.Projection :=
  M.image (Classical.choose (M.ranks_onto a))

theorem Model.represent_class (M : Model C u) (a : C) : M.classOf (M.represent a) = a :=
  (M.classOf_image _).trans (Classical.choose_spec (M.ranks_onto a))

theorem Model.classOf_sum (M : Model C u) (p q : M.Projection) :
    M.classOf (M.sumProjection p q) = M.classOf p + M.classOf q := by
  let s := Classical.choose (M.approximate p)
  let t := Classical.choose (M.approximate q)
  have h₀ := M.sum_respects (Classical.choose_spec (M.approximate p))
    (Classical.choose_spec (M.approximate q))
  have h₁ := M.rel.iseqv.trans h₀ (M.rel.iseqv.symm (M.sum_image s t))
  rw [(M.classOf_eq_iff _ _).mpr h₁, M.classOf_image, M.sum_ranks]
  rfl

theorem Model.classOf_unit (M : Model C u) : M.classOf (M.image M.unitStage) = u :=
  (M.classOf_image _).trans M.unit_ranks

/-- Entrywise transport by a proposed ambient star isomorphism has
exactly these three stable compatibility checks. -/
structure Transport (M : Model C u) (N : Model D v) where
  equiv : M.Projection ≃ N.Projection
  rel_iff : ∀ p q, M.rel.r p q ↔ N.rel.r (equiv p) (equiv q)
  sum_rel : ∀ p q, N.rel.r (equiv (M.sumProjection p q)) (N.sumProjection (equiv p) (equiv q))
  unit_rel : N.rel.r (equiv (M.image M.unitStage)) (N.image N.unitStage)

variable {M : Model C u} {N : Model D v} (F : Transport M N)

private def Transport.mapCone (a : C) : D := N.classOf (F.equiv (M.represent a))
private def Transport.invCone (b : D) : C := M.classOf (F.equiv.symm (N.represent b))

private theorem mapCone_class (p : M.Projection) :
    F.mapCone (M.classOf p) = N.classOf (F.equiv p) :=
  (N.classOf_eq_iff _ _).mpr ((F.rel_iff _ _).mp
    ((M.classOf_eq_iff _ _).mp (M.represent_class (M.classOf p))))

private theorem invCone_class (q : N.Projection) :
    F.invCone (N.classOf q) = M.classOf (F.equiv.symm q) := by
  apply (M.classOf_eq_iff _ _).mpr
  apply (F.rel_iff _ _).mpr
  simp only [Equiv.apply_symm_apply]
  exact (N.classOf_eq_iff _ _).mp (N.represent_class (N.classOf q))

/-- Approximation, eventual rank reflection and block sum alone identify
the positive monoids, functorially under a transport of projections. -/
def Transport.coneEquiv : C ≃+ D where
  toFun := F.mapCone
  invFun := F.invCone
  left_inv a := by
    change F.invCone (N.classOf (F.equiv (M.represent a))) = a
    rw [invCone_class, Equiv.symm_apply_apply, M.represent_class]
  right_inv b := by
    change F.mapCone (M.classOf (F.equiv.symm (N.represent b))) = b
    rw [mapCone_class, Equiv.apply_symm_apply, N.represent_class]
  map_add' a b := by
    let p := M.represent a
    let q := M.represent b
    have hp : M.classOf p = a := M.represent_class a
    have hq : M.classOf q = b := M.represent_class b
    change F.mapCone (a+b) = F.mapCone a + F.mapCone b
    rw [← hp, ← hq, ← M.classOf_sum, mapCone_class, mapCone_class, mapCone_class,
      (N.classOf_eq_iff _ _).mpr (F.sum_rel p q), N.classOf_sum]

theorem Transport.coneEquiv_unit : F.coneEquiv u = v := by
  change F.mapCone u = v
  exact (congrArg (mapCone F) (M.classOf_unit).symm).trans
    ((mapCone_class F _).trans (((N.classOf_eq_iff _ _).mpr F.unit_rel).trans N.classOf_unit))

/-- Difference generation, expressed without an order instance. -/
def Generates (C : AddSubmonoid X) : Prop :=
  ∀ x : X, ∃ a b : C, (a : X) - (b : X) = x

private def differenceMap (e : C ≃+ D) (g : Generates C) (x : X) : Y :=
  (e (Classical.choose (g x)) : Y) - (e (Classical.choose (Classical.choose_spec (g x))) : Y)

private theorem differenceMap_spec (e : C ≃+ D) (g : Generates C) (a b : C) :
    differenceMap e g ((a : X) - (b : X)) = (e a : Y) - (e b : Y) := by
  let p := Classical.choose (g ((a : X) - (b : X)))
  let q := Classical.choose (Classical.choose_spec (g ((a : X) - (b : X))))
  have h : (p : X) - (q : X) = (a : X) - (b : X) :=
    Classical.choose_spec (Classical.choose_spec (g ((a : X) - (b : X))))
  have h₁ : p + b = a + q := Subtype.ext (sub_eq_sub_iff_add_eq_add.mp h)
  have h₂ : (e p : Y) + (e b : Y) = (e a : Y) + (e q : Y) := by
    simpa only [map_add, AddSubmonoid.coe_add] using congrArg (fun c : C => (e c : Y)) h₁
  exact sub_eq_sub_iff_add_eq_add.mpr h₂

/-- For a generating positive monoid, an additive equivalence of cones
extends uniquely on differences. -/
def extendDifferences (e : C ≃+ D) (g : Generates C) (h : Generates D) : X ≃+ Y where
  toFun := differenceMap e g
  invFun := differenceMap e.symm h
  left_inv x := by
    obtain ⟨a, b, rfl⟩ := g x
    rw [differenceMap_spec, differenceMap_spec, e.symm_apply_apply, e.symm_apply_apply]
  right_inv y := by
    obtain ⟨a, b, rfl⟩ := h y
    rw [differenceMap_spec, differenceMap_spec, e.apply_symm_apply, e.apply_symm_apply]
  map_add' x y := by
    obtain ⟨a, b, rfl⟩ := g x
    obtain ⟨c, d, rfl⟩ := g y
    rw [show ((a : X) - (b : X)) + ((c : X) - (d : X)) =
      ((a+c : C) : X) - ((b+d : C) : X) by simp only [AddSubmonoid.coe_add]; abel,
      differenceMap_spec, differenceMap_spec, differenceMap_spec, map_add, map_add,
      AddSubmonoid.coe_add, AddSubmonoid.coe_add]
    abel

theorem extendDifferences_coe (e : C ≃+ D) (g : Generates C) (h : Generates D) (a : C) :
    extendDifferences e g h (a : X) = (e a : Y) := by
  change differenceMap e g (a : X) = _
  simpa using differenceMap_spec e g a 0

theorem extendDifferences_cone (e : C ≃+ D) (g : Generates C) (h : Generates D) (x : X) :
    x ∈ C ↔ extendDifferences e g h x ∈ D := by
  constructor
  · intro hx
    have he := extendDifferences_coe e g h ⟨x, hx⟩
    exact he ▸ (e ⟨x, hx⟩).property
  · intro hy
    let y : D := ⟨extendDifferences e g h x, hy⟩
    have he := extendDifferences_coe e.symm h g y
    change (extendDifferences e g h).symm ((extendDifferences e g h) x) = (e.symm y : X) at he
    rw [AddEquiv.symm_apply_apply] at he
    exact he ▸ (e.symm y).property

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]

def naturalRankCone (R : RankSystem I) : AddSubmonoid (RankLimit R) where
  carrier := {x | LimitCone R x}
  zero_mem' := ⟨0, 0, by
    rw [show castRank (0 : Dim I 0) = 0 by funext i; rfl, map_zero]⟩
  add_mem' := rankLimitCone_add R

def naturalRankUnit (R : RankSystem I) : naturalRankCone R :=
  ⟨rankUnit R, ⟨0, R.dim 0, rfl⟩⟩

omit [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] in
theorem naturalRankCone_generates (R : RankSystem I) : Generates (naturalRankCone R) := by
  intro x
  induction x using Quotient.ind with
  | _ w =>
    obtain ⟨n, z⟩ := w
    let a : Dim I n := fun i => (z i).toNat
    let b : Dim I n := fun i => (-z i).toNat
    have h : castRank a - castRank b = z := by
      funext i
      change ((z i).toNat : ℤ) - ((-z i).toNat : ℤ) = z i
      by_cases hi : 0 ≤ z i
      · rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonpos (by omega : -z i ≤ 0)]
        simp
      · rw [Int.toNat_of_nonpos (by omega : z i ≤ 0), Int.toNat_of_nonneg (by omega : 0 ≤ -z i)]
        simp
    refine ⟨⟨rankLeg R n (castRank a), ⟨n, a, rfl⟩⟩, ⟨rankLeg R n (castRank b), ⟨n, b, rfl⟩⟩, ?_⟩
    change rankLeg R n (castRank a) - rankLeg R n (castRank b) = rankLeg R n z
    rw [← map_sub, h]

/-- Once the concrete stabilized stage model is furnished on both sides,
transport of stable projections gives the exact scaled rank isomorphism. -/
def Transport.canonicalConeUnitIso {RA : RankSystem I} {RB : RankSystem J}
    {M : Model (naturalRankCone RA) (naturalRankUnit RA)}
    {N : Model (naturalRankCone RB) (naturalRankUnit RB)} (T : Transport M N) :
    ConeUnitIso RA RB where
  equiv := extendDifferences T.coneEquiv (naturalRankCone_generates RA) (naturalRankCone_generates RB)
  cone_iff := extendDifferences_cone T.coneEquiv (naturalRankCone_generates RA)
    (naturalRankCone_generates RB)
  map_unit := (extendDifferences_coe T.coneEquiv (naturalRankCone_generates RA)
    (naturalRankCone_generates RB) (naturalRankUnit RA)).trans
    (congrArg Subtype.val T.coneEquiv_unit)

end
end AFPrimeObstruction.StableRankCone

#print axioms AFPrimeObstruction.StableRankCone.Transport.coneEquiv
#print axioms AFPrimeObstruction.StableRankCone.Transport.coneEquiv_unit

#print axioms AFPrimeObstruction.StableRankCone.naturalRankCone_generates
#print axioms AFPrimeObstruction.StableRankCone.Transport.canonicalConeUnitIso
