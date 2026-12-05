import MatrixPaddingBlockPermutation
import ProjectionPerturbation

/-! The common-size stable Murray–von Neumann setoid and its functorial
block sum. No Grothendieck group or ranked presentation is assumed. -/
namespace AFPrimeObstruction.StableMatrixProjections
open AFAlgebraicLimit.Amplification
open scoped CStarAlgebra
noncomputable section

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]

def MVN {A : Type*} [CStarAlgebra A] (p q : A) : Prop :=
  ∃ v : A, star v*v = p ∧ v*star v = q

theorem MVN.refl {p : A} (hp : IsStarProjection p) : MVN p p :=
  ⟨p, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

theorem MVN.symm {p q : A} (h : MVN p q) : MVN q p := by
  obtain ⟨v, hv₁, hv₂⟩ := h
  exact ⟨star v, by rwa [star_star], by rwa [star_star]⟩

private theorem left_support {v q : A} (hq : IsStarProjection q) (hv : v*star v = q) :
    q*v = v := by
  have hz : (1-q)*v = 0 := by
    apply mul_star_self_eq_zero.mp
    rw [star_mul, hq.one_sub.isSelfAdjoint.star_eq]
    calc
      ((1-q)*v)*(star v*(1-q)) = ((1-q)*(v*star v))*(1-q) := by noncomm_ring
      _ = 0 := by rw [hv, hq.one_sub_mul_self, zero_mul]
  rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hz

theorem MVN.trans {p q r : A} (h : MVN p q) (k : MVN q r) (hq : IsStarProjection q) :
    MVN p r := by
  obtain ⟨v, hv₁, hv₂⟩ := h
  obtain ⟨w, hw₁, hw₂⟩ := k
  have qv := left_support hq hv₂
  have qw := left_support hq (v := star w) (by rwa [star_star])
  refine ⟨w*v, ?_, ?_⟩
  · rw [star_mul]
    calc
      (star v*star w)*(w*v) = star v*(star w*w)*v := by noncomm_ring
      _ = p := by rw [hw₁, mul_assoc, qv, hv₁]
  · rw [star_mul]
    calc
      (w*v)*(star v*star w) = w*(v*star v)*star w := by noncomm_ring
      _ = r := by rw [hv₂, mul_assoc, qw, hw₂]

theorem MVN.of_conjugacy {p q u : A} (hp : IsStarProjection p)
    (hu : star u*u = 1) (h : u*p*star u = q) : MVN p q := by
  refine ⟨u*p, ?_, ?_⟩ <;> rw [star_mul, hp.isSelfAdjoint.star_eq]
  · calc
      (p*star u)*(u*p) = p*(star u*u)*p := by noncomm_ring
      _ = p := by rw [hu, mul_one, hp.isIdempotentElem.eq]
  · calc
      (u*p)*(p*star u) = u*(p*p)*star u := by noncomm_ring
      _ = q := by rwa [hp.isIdempotentElem.eq]

section OrderInstances
local instance ordA : PartialOrder A := CStarAlgebra.spectralOrder _
local instance orderedA : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
local instance ordB : PartialOrder B := CStarAlgebra.spectralOrder _
local instance orderedB : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _

theorem MVN.pad {m k : ℕ} (h : m ≤ k) {p q : FinMatrix A m} (e : MVN p q) :
    MVN (padTo h p) (padTo h q) := by
  obtain ⟨v, hv₁, hv₂⟩ := e
  exact ⟨padTo h v, by rw [← padTo_star, ← padTo_mul, hv₁],
    by rw [← padTo_star, ← padTo_mul, hv₂]⟩

theorem MVN.block {m n : ℕ} {p q : FinMatrix A m} {r s : FinMatrix A n}
    (e : MVN p q) (f : MVN r s) : MVN (blockAdd p r) (blockAdd q s) := by
  obtain ⟨v, hv₁, hv₂⟩ := e
  obtain ⟨w, hw₁, hw₂⟩ := f
  exact ⟨blockAdd v w, by rw [← blockAdd_star, ← blockAdd_mul, hv₁, hw₁],
    by rw [← blockAdd_star, ← blockAdd_mul, hv₂, hw₂]⟩

structure SizedProjection (A : Type) [CStarAlgebra A] where
  size : ℕ
  val : FinMatrix A size
  isProj : IsStarProjection val

variable (A) in
def SizedProjection.unit : SizedProjection A := ⟨1, 1, IsStarProjection.one _⟩

def SizedProjection.block (p q : SizedProjection A) : SizedProjection A :=
  ⟨p.size+q.size, blockAdd p.val q.val, projection_blockAdd p.isProj q.isProj⟩

def SizedProjection.rel (p q : SizedProjection A) : Prop :=
  ∃ (k : ℕ) (hp : p.size ≤ k) (hq : q.size ≤ k),
    MVN (padTo hp p.val) (padTo hq q.val)

theorem SizedProjection.rel_refl (p : SizedProjection A) : p.rel p :=
  ⟨p.size, le_rfl, le_rfl, MVN.refl (projection_padTo _ p.isProj)⟩

theorem SizedProjection.rel_symm {p q : SizedProjection A} (h : p.rel q) : q.rel p := by
  obtain ⟨k, hp, hq, hv⟩ := h
  exact ⟨k, hq, hp, hv.symm⟩

theorem SizedProjection.rel_trans {p q r : SizedProjection A} (h : p.rel q) (g : q.rel r) :
    p.rel r := by
  obtain ⟨k, hp, hq, hv⟩ := h
  obtain ⟨l, hq', hr, hw⟩ := g
  have he := hv.pad (le_max_left k l)
  have hf := hw.pad (le_max_right k l)
  rw [padTo_trans, padTo_trans] at he hf
  refine ⟨max k l, hp.trans (le_max_left _ _), hr.trans (le_max_right _ _), ?_⟩
  exact he.trans hf (projection_padTo _ q.isProj)

def SizedProjection.setoid : Setoid (SizedProjection A) where
  r := SizedProjection.rel
  iseqv := ⟨SizedProjection.rel_refl, SizedProjection.rel_symm, SizedProjection.rel_trans⟩

theorem SizedProjection.rel_block {p q r s : SizedProjection A} (h : p.rel q) (g : r.rel s) :
    (p.block r).rel (q.block s) := by
  obtain ⟨k, hp, hq, hv⟩ := h
  obtain ⟨l, hr, hs, hw⟩ := g
  obtain ⟨u, hu, _, hu'⟩ := padTo_blockAdd_unitary hp hr p.val r.val
  obtain ⟨v, hv', _, hv''⟩ := padTo_blockAdd_unitary hq hs q.val s.val
  have PX := projection_blockAdd (projection_padTo hp p.isProj) (projection_padTo hr r.isProj)
  have QY := projection_blockAdd (projection_padTo hq q.isProj) (projection_padTo hs s.isProj)
  have ep := MVN.of_conjugacy PX hu hu'
  have eq := MVN.of_conjugacy QY hv' hv''
  exact ⟨k+l, Nat.add_le_add hp hr, Nat.add_le_add hq hs, (ep.symm.trans (hv.block hw) PX).trans eq QY⟩

def SizedProjection.map (e : A ≃⋆ₐ[ℂ] B) (p : SizedProjection A) : SizedProjection B :=
  ⟨p.size, matrixIso (Fin p.size) e p.val, p.isProj.map (matrixIso (Fin p.size) e)⟩

def SizedProjection.iso (e : A ≃⋆ₐ[ℂ] B) : SizedProjection A ≃ SizedProjection B where
  toFun := SizedProjection.map e
  invFun := SizedProjection.map e.symm
  left_inv p := by
    cases p with
    | mk n p hp =>
      simp only [SizedProjection.map]
      congr 1
      ext i j
      exact e.symm_apply_apply (p i j)
  right_inv p := by
    cases p with
    | mk n p hp =>
      simp only [SizedProjection.map]
      congr 1
      ext i j
      exact e.apply_symm_apply (p i j)

theorem SizedProjection.iso_rel_iff (e : A ≃⋆ₐ[ℂ] B) (p q : SizedProjection A) :
    p.rel q ↔ ((SizedProjection.iso e) p).rel ((SizedProjection.iso e) q) := by
  constructor
  · rintro ⟨k, hp, hq, hv⟩
    exact ⟨k, hp, hq, (matrixIso_common_size_mvn_iff hp hq e p.val q.val).mpr hv⟩
  · rintro ⟨k, hp, hq, hv⟩
    exact ⟨k, hp, hq, (matrixIso_common_size_mvn_iff hp hq e p.val q.val).mp hv⟩

theorem SizedProjection.iso_block (e : A ≃⋆ₐ[ℂ] B) (p q : SizedProjection A) :
    (SizedProjection.iso e) (p.block q) = ((SizedProjection.iso e) p).block ((SizedProjection.iso e) q) := by
  cases p
  cases q
  simp only [SizedProjection.iso, Equiv.coe_fn_mk, SizedProjection.map, SizedProjection.block]
  congr 1
  exact matrixIso_blockAdd e _ _

theorem SizedProjection.iso_unit (e : A ≃⋆ₐ[ℂ] B) :
    (SizedProjection.iso e) (SizedProjection.unit A) = SizedProjection.unit B := by
  simp only [SizedProjection.iso, Equiv.coe_fn_mk, SizedProjection.map, SizedProjection.unit]
  congr 1
  exact map_one (matrixIso (Fin 1) e)

end OrderInstances
end
end AFPrimeObstruction.StableMatrixProjections

#print axioms AFPrimeObstruction.StableMatrixProjections.SizedProjection.setoid
#print axioms AFPrimeObstruction.StableMatrixProjections.SizedProjection.rel_block
#print axioms AFPrimeObstruction.StableMatrixProjections.SizedProjection.iso_rel_iff
