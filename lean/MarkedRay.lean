import DescendingBridge
import Mathlib.Data.Finsupp.Basic

/-! A fixed marked source for the algebraic embeddability reduction.
The source tree is a single ray (exactly one vertex at every depth). -/
namespace AFPrimeObstruction
noncomputable section

/-- The tree with exactly one vertex at each depth. -/
def ray : Grading ℕ where
  depth := id
  parent := Nat.pred
  depth_parent v h := by
    change 0 < v at h
    change v.pred + 1 = v
    cases v <;> simp_all

abbrev RayGroup (P : PrimeTags) := treeGroup ray P

/-- The unit basis vector of a vertex, viewed as an element of the tree group. -/
def vertexElt {V : Type*} (T : Grading V) (P : PrimeTags) (v : V) : treeGroup T P :=
  ⟨Finsupp.single v 1, AddSubgroup.subset_closure (by
    simpa [unitFrac] using (Atom.vertex (T := T) (P := P) v 0))⟩

@[simp] theorem vertexElt_coe {V : Type*} (T : Grading V) (P : PrimeTags) (v : V) :
    ((vertexElt T P v : treeGroup T P) : V →₀ ℚ) = Finsupp.single v 1 := rfl

theorem vertexElt_ne_zero {V : Type*} (T : Grading V) (P : PrimeTags) (v : V) :
    vertexElt T P v ≠ 0 := by
  intro h
  exact one_ne_zero (Finsupp.single_eq_zero.mp (congrArg Subtype.val h))

abbrev rayRoot (P : PrimeTags) : RayGroup P := vertexElt ray P 0

/-- A branch through the given level-zero vertex. We need not assume that
the grading has only one vertex at level zero. -/
def Grading.HasPathFrom {V : Type*} (T : Grading V) (r : V) : Prop :=
  ∃ b : ℕ → V, b 0 = r ∧ (∀ n, T.depth (b n) = n) ∧
    ∀ n, T.parent (b (n+1)) = b n

section
variable {V : Type*} (T : Grading V) (P : PrimeTags)

private def rayRelabel (b : ℕ → V) : (ℕ →₀ ℚ) →+ (V →₀ ℚ) :=
  Finsupp.mapDomain.addMonoidHom b

@[simp] private theorem rayRelabel_single (b : ℕ → V) (n : ℕ) (q : ℚ) :
    rayRelabel b (Finsupp.single n q) = Finsupp.single (b n) q :=
  Finsupp.mapDomain_single

private theorem path_parent (b : ℕ → V) (hp : ∀ n, T.parent (b (n+1)) = b n)
    (n : ℕ) (hn : 0 < n) : b (ray.parent n) = T.parent (b n) := by
  cases n with
  | zero => omega
  | succ n => exact (hp n).symm

private theorem rayRelabel_mem (b : ℕ → V) (hd : ∀ n, T.depth (b n) = n)
    (hp : ∀ n, T.parent (b (n+1)) = b n)
    (x : ℕ →₀ ℚ) (hx : x ∈ RayGroup P) :
    rayRelabel b x ∈ treeGroup T P := by
  apply (show RayGroup P ≤ (treeGroup T P).comap (rayRelabel b) from ?_) hx
  apply (AddSubgroup.closure_le _).mpr
  intro a ha
  change Atom ray P a at ha
  apply AddSubgroup.subset_closure
  change Atom T P (rayRelabel b a)
  cases ha with
  | vertex n k =>
    simpa [hd, ray] using (Atom.vertex (T := T) (P := P) (b n) k)
  | edge n hn k =>
    change 0 < n at hn
    have hbn : 0 < T.depth (b n) := by rw [hd]; exact hn
    simpa only [map_add, rayRelabel_single, path_parent T b hp n hn, hd, show ray.depth n = n from rfl]
      using (Atom.edge (T := T) (P := P) (b n) hbn k)

/-- Extend the coordinate map along a branch to the entire ray group.
It maps both kinds of generators, including every denominator power. -/
def rayMap (b : ℕ → V) (hd : ∀ n, T.depth (b n) = n)
    (hp : ∀ n, T.parent (b (n+1)) = b n) : RayGroup P →+ treeGroup T P where
  toFun x := ⟨rayRelabel b x.val, rayRelabel_mem T P b hd hp x.val x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

theorem rayMap_injective (b : ℕ → V) (hd : ∀ n, T.depth (b n) = n)
    (hp : ∀ n, T.parent (b (n+1)) = b n) :
    Function.Injective (rayMap T P b hd hp) := by
  have hb : Function.Injective b := fun x y h => by rw [← hd x, h, hd y]
  intro x y h
  exact Subtype.ext (Finsupp.mapDomain_injective hb (congrArg Subtype.val h))

@[simp] theorem rayMap_vertex (b : ℕ → V) (hd : ∀ n, T.depth (b n) = n)
    (hp : ∀ n, T.parent (b (n+1)) = b n) (n : ℕ) :
    rayMap T P b hd hp (vertexElt ray P n) = vertexElt T P (b n) :=
  Subtype.ext (rayRelabel_single b n 1)

private theorem ray_even_height (n : ℕ) : Height (P.tag (2*n)) (vertexElt ray P n) :=
  height_subtype.mpr (vertex_height ray P n)

private theorem ray_odd_height (n : ℕ) :
    Height (P.tag (2*n+1)) (vertexElt ray P n + vertexElt ray P (n+1)) := by
  apply height_subtype.mpr
  have htag : 2*ray.depth (n+1)-1 = 2*n+1 := by change 2*(n+1)-1 = _; omega
  change InfiniteHeight (RayGroup P) (P.tag (2*n+1))
    (Finsupp.single n 1 + Finsupp.single (n+1) 1)
  simpa only [htag, show ray.parent (n+1) = n from rfl] using edge_height ray P (n+1) (by
    change 0 < n+1
    omega)

/-- Branch extraction with specified start and no injectivity premise on the
group map. Marking the root guarantees a nonzero starting coefficient there. -/
theorem pathFrom_of_markedHom {r : V} (f : RayGroup P →+ treeGroup T P)
    (hf : f (rayRoot P) = vertexElt T P r) : T.HasPathFrom r := by
  classical
  let x (n : ℕ) : V →₀ ℚ := f (vertexElt ray P n)
  have hv (n : ℕ) : InfiniteHeight (treeGroup T P) (P.tag (2*n)) (x n) :=
    height_subtype.mp ((ray_even_height P n).map f)
  have he (n : ℕ) : InfiniteHeight (treeGroup T P) (P.tag (2*n+1)) (x n + x (n+1)) := by
    have hh := (ray_odd_height P n).map f
    rw [map_add] at hh
    exact height_subtype.mp hh
  have hl (n : ℕ) {v : V} (hnz : x n v ≠ 0) : T.depth v = n :=
    even_support T P (hv n) hnz
  have hstart : x 0 r ≠ 0 := by
    have h0 : x 0 = Finsupp.single r 1 := congrArg Subtype.val hf
    rw [h0, Finsupp.single_eq_same]
    exact one_ne_zero
  let S (n : ℕ) := {v : V // x n v ≠ 0}
  have next (n : ℕ) (s : S n) : ∃ t : S (n+1), T.parent t.val = s.val := by
    have hd : T.depth s.val = n := hl n s.property
    have hskip : x (n+1) s.val = 0 := by
      by_contra hne
      have := hl (n+1) hne
      omega
    have hnz : (x n + x (n+1)) s.val ≠ 0 := by simp [hskip, s.property]
    obtain ⟨t, hch, ht⟩ := odd_child T P (he n) hd hnz
    have hd1 := T.depth_parent t hch.1
    rw [hch.2, hd] at hd1
    have hskip' : x n t = 0 := by
      by_contra hne
      have := hl n hne
      omega
    exact ⟨⟨t, by simpa [hskip'] using ht⟩, hch.2⟩
  let seq : (n : ℕ) → S n := Nat.rec ⟨r, hstart⟩ (fun n s => (next n s).choose)
  exact ⟨fun n => (seq n).val, rfl, fun n => hl n (seq n).property,
    fun n => (next n (seq n)).choose_spec⟩

/-- The exact marked criterion. The backward direction only assumes an
additive homomorphism, not an order condition or injectivity. -/
theorem markedHom_iff_pathFrom (r : V) :
    (∃ f : RayGroup P →+ treeGroup T P, f (rayRoot P) = vertexElt T P r) ↔ T.HasPathFrom r := by
  constructor
  · rintro ⟨f, hf⟩
    exact pathFrom_of_markedHom T P f hf
  · rintro ⟨b, hb, hd, hp⟩
    exact ⟨rayMap T P b hd hp, (rayMap_vertex T P b hd hp 0).trans (congrArg (vertexElt T P) hb)⟩

/-- When there is such a homomorphism there is an injective one.
This is an existence statement, not a claim that every marked hom is injective. -/
theorem markedInjection_iff_pathFrom (r : V) :
    (∃ f : RayGroup P →+ treeGroup T P, Function.Injective f ∧
      f (rayRoot P) = vertexElt T P r) ↔ T.HasPathFrom r := by
  constructor
  · rintro ⟨f, _, hf⟩
    exact pathFrom_of_markedHom T P f hf
  · rintro ⟨b, hb, hd, hp⟩
    exact ⟨rayMap T P b hd hp, rayMap_injective T P b hd hp,
      (rayMap_vertex T P b hd hp 0).trans (congrArg (vertexElt T P) hb)⟩

end

section Descending
variable (α : Type*) [Preorder α] (P : PrimeTags)

/-- The empty descending list. -/
def emptyNode : AFTreeSupport.Node α := ⟨[], by simp⟩

private def fromGrading : treeGroup (descendingGrading α) P →+
    AFTreeSupport.treeGroup (α := α) P.tag :=
  AddSubgroup.inclusion (le_of_eq (descending_group_eq α P))

private def toGrading : AFTreeSupport.treeGroup (α := α) P.tag →+
    treeGroup (descendingGrading α) P :=
  AddSubgroup.inclusion (le_of_eq (descending_group_eq α P).symm)

/-- The marked empty-list vector in the concrete descending-sequence group. -/
def descendingRoot : AFTreeSupport.treeGroup (α := α) P.tag :=
  fromGrading α P (vertexElt (descendingGrading α) P (emptyNode α))

@[simp] theorem descendingRoot_coe :
    (descendingRoot α P : AFTreeSupport.Coords α) = Finsupp.single (emptyNode α) 1 := rfl

private theorem descending_pathFrom_iff :
    (descendingGrading α).HasPathFrom (emptyNode α) ↔
      ¬ WellFounded ((· < ·) : α → α → Prop) := by
  rw [← descending_path_iff α]
  constructor
  · rintro ⟨b, _, hd, hp⟩
    exact ⟨b, hd, hp⟩
  · rintro ⟨b, hd, hp⟩
    refine ⟨b, Subtype.ext ?_, hd, hp⟩
    exact List.eq_nil_of_length_eq_zero (hd 0)

/-- A single, order-independent source and a distinguished target vector
characterize ill-foundedness of the strict order. -/
theorem markedRayHom_iff_not_wellFounded :
    (∃ f : RayGroup P →+ AFTreeSupport.treeGroup (α := α) P.tag,
      f (rayRoot P) = descendingRoot α P) ↔
      ¬ WellFounded ((· < ·) : α → α → Prop) := by
  rw [← descending_pathFrom_iff α, ← markedHom_iff_pathFrom _ P]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(toGrading α P).comp f, ?_⟩
    rw [AddMonoidHom.comp_apply, hf]
    rfl
  · rintro ⟨f, hf⟩
    refine ⟨(fromGrading α P).comp f, ?_⟩
    rw [AddMonoidHom.comp_apply, hf]
    rfl

theorem markedRayInjection_iff_not_wellFounded :
    (∃ f : RayGroup P →+ AFTreeSupport.treeGroup (α := α) P.tag, Function.Injective f ∧
      f (rayRoot P) = descendingRoot α P) ↔
      ¬ WellFounded ((· < ·) : α → α → Prop) := by
  constructor
  · rintro ⟨f, _, hf⟩
    exact (markedRayHom_iff_not_wellFounded α P).mp ⟨f, hf⟩
  · intro h
    obtain ⟨f, hi, hf⟩ := (markedInjection_iff_pathFrom (descendingGrading α) P _).mpr
      ((descending_pathFrom_iff α).mpr h)
    refine ⟨(fromGrading α P).comp f, (AddSubgroup.inclusion_injective (le_of_eq (descending_group_eq α P))).comp hi, ?_⟩
    rw [AddMonoidHom.comp_apply, hf]
    rfl

end Descending

end
end AFPrimeObstruction

#print axioms AFPrimeObstruction.rayMap_injective
#print axioms AFPrimeObstruction.rayMap_vertex
#print axioms AFPrimeObstruction.pathFrom_of_markedHom
#print axioms AFPrimeObstruction.markedHom_iff_pathFrom
#print axioms AFPrimeObstruction.markedInjection_iff_pathFrom
#print axioms AFPrimeObstruction.descendingRoot_coe
#print axioms AFPrimeObstruction.markedRayHom_iff_not_wellFounded
#print axioms AFPrimeObstruction.markedRayInjection_iff_not_wellFounded
