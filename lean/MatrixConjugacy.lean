import ConjugacyAssembly
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Star.StarProjection

/-!
# Finite-dimensional unitary uniqueness

Equal rank-one multiplicity matrices for two unital complex star homomorphisms
between finite products of full matrix algebras imply unitary conjugacy.
The anchor partial isometries are constructed by Hermitian diagonalization
and a permutation matching the nonzero entries of binary diagonals.
-/

open scoped BigOperators
open Matrix

namespace AFFiniteConjugacy

section ProjectionUnits
variable {I : Type*} [DecidableEq I]
variable {N : I → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]

theorem matrixUnit_diagonal_projection (k : I) (p : N k) :
    IsStarProjection (matrixUnit k p p) := by
  rw [isStarProjection_iff']
  constructor
  · simp [matrixUnit, ← Pi.single_mul]
  · simp [matrixUnit, Matrix.star_eq_conjTranspose]

end ProjectionUnits

section Projections
variable {L : Type*} [Fintype L] [DecidableEq L]
local notation "Mat" => Matrix L L ℂ

private theorem eigenvalue_zero_or_one (x : Mat) (h : x.IsHermitian) (idem : x * x = x) (i : L) :
    h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 := by
  let d := diagonal (RCLike.ofReal ∘ h.eigenvalues : L → ℂ)
  let F := Unitary.conjStarAlgAut ℂ Mat h.eigenvectorUnitary
  have hx : F d = x := h.spectral_theorem.symm
  have hd : d * d = d := F.injective (by
    calc
      F (d * d) = F d * F d := map_mul F d d
      _ = F d := by rw [hx, idem])
  have he := congrArg (fun M : Mat => M i i) hd
  have hr : ((h.eigenvalues i : ℝ) : ℂ) * ((h.eigenvalues i : ℝ) : ℂ) =
      ((h.eigenvalues i : ℝ) : ℂ) := by
    simpa [d, Matrix.diagonal_mul_diagonal, Function.comp_def] using he
  have hz : h.eigenvalues i * h.eigenvalues i = h.eigenvalues i := by exact_mod_cast hr
  have hz' : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by rw [mul_sub, mul_one, hz, sub_self]
  exact (mul_eq_zero.mp hz').imp id sub_eq_zero.mp

omit [DecidableEq L] in
/-- A permutation matching the locations of all nonzero entries, for two
zero-one coordinate functions with equally many ones. -/
private theorem binary_perm (f g : L → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hg : ∀ i, g i = 0 ∨ g i = 1)
    (n : Fintype.card {i // f i ≠ 0} = Fintype.card {i // g i ≠ 0}) :
    ∃ e : Equiv.Perm L, ∀ i, g (e i) = f i := by
  classical
  let p (i : L) := f i ≠ 0
  let q (i : L) := g i ≠ 0
  let e : {i // p i} ≃ {i // q i} := Fintype.equivOfCardEq n
  have hnc : Fintype.card {i // ¬ p i} = Fintype.card {i // ¬ q i} := by
    exact (Fintype.card_subtype_compl p).trans
      ((congrArg (Fintype.card L - ·) n).trans (Fintype.card_subtype_compl q).symm)
  let ec : {i // ¬ p i} ≃ {i // ¬ q i} := Fintype.equivOfCardEq hnc
  refine ⟨Equiv.subtypeCongr e ec, ?_⟩
  intro i
  by_cases hi : p i
  · have eh : Equiv.subtypeCongr e ec i = e ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hi]
    rw [eh, (hf i).resolve_left hi]
    exact (hg (e ⟨i, hi⟩)).resolve_left (e ⟨i, hi⟩).2
  · have eh : Equiv.subtypeCongr e ec i = ec ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hi]
    rw [eh, not_ne_iff.mp hi]
    exact not_ne_iff.mp (ec ⟨i, hi⟩).2

private def permMatrix (e : Equiv.Perm L) : Mat :=
  Matrix.of (fun i j => if e i = j then 1 else 0)

omit [Fintype L] in
private theorem star_perm_matrix (e : Equiv.Perm L) :
    star (permMatrix e) = permMatrix e.symm := by
  ext i j
  have he : e j = i ↔ e.symm i = j := by
    constructor
    · intro h
      exact (congrArg e.symm h).symm.trans (e.symm_apply_apply j)
    · intro h
      rw [← h, e.apply_symm_apply]
  simp [permMatrix, he, apply_ite]

private theorem permMatrix_mul (e : Equiv.Perm L) (x : Mat) (i j : L) :
    (permMatrix e * x) i j = x (e i) j := by
  simp [permMatrix, Matrix.mul_apply, ite_mul]

private theorem mul_star_permMatrix (e : Equiv.Perm L) (x : Mat) (i j : L) :
    (x * star (permMatrix e)) i j = x i (e j) := by
  simp [permMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, apply_ite, eq_comm]

/-- A simultaneous row-column permutation is implemented by an actual unitary
permutation matrix. -/
private theorem perm_conj_diagonal (e : Equiv.Perm L) (d : L → ℂ) :
    ∃ u : unitary Mat, Unitary.conjStarAlgAut ℂ Mat u (diagonal d) = diagonal (d ∘ e) := by
  let w := permMatrix e
  have hleft : star w * w = 1 := by
    change star (permMatrix e) * permMatrix e = 1
    rw [star_perm_matrix]
    ext i j
    rw [permMatrix_mul]
    simp [permMatrix, Matrix.one_apply]
  have hright : w * star w = 1 := by
    ext i j
    change (permMatrix e * star (permMatrix e)) i j = _
    rw [mul_star_permMatrix]
    simp [permMatrix, Matrix.one_apply, e.injective.eq_iff]
  refine ⟨⟨w, Unitary.mem_iff.mpr ⟨hleft, hright⟩⟩, ?_⟩
  simp only [Unitary.conjStarAlgAut_apply]
  change w * diagonal d * star w = _
  ext i j
  change (permMatrix e * diagonal d * star (permMatrix e)) i j = _
  rw [mul_star_permMatrix, permMatrix_mul]
  simp [Matrix.diagonal_apply, Function.comp_def, e.injective.eq_iff]

/-- Two complex matrix projections of equal rank are unitarily conjugate,
including rank zero or full rank. The proof uses Hermitian diagonalization and
a permutation matching the supports of the two zero-one diagonals. -/
theorem equal_rank_projection_conj {x y : Mat}
    (hx : IsStarProjection x) (hy : IsStarProjection y) (rank : x.rank = y.rank) :
    ∃ u : unitary Mat, (u : Mat) * x * star (u : Mat) = y := by
  classical
  have hxs : x.IsHermitian := hx.isSelfAdjoint.star_eq
  have hys : y.IsHermitian := hy.isSelfAdjoint.star_eq
  have hxe := eigenvalue_zero_or_one x hxs hx.isIdempotentElem.eq
  have hye := eigenvalue_zero_or_one y hys hy.isIdempotentElem.eq
  have card := hys.rank_eq_card_non_zero_eigs.symm.trans (rank.symm.trans hxs.rank_eq_card_non_zero_eigs)
  obtain ⟨e, he⟩ := binary_perm hys.eigenvalues hxs.eigenvalues hye hxe card
  let dx := diagonal (RCLike.ofReal ∘ hxs.eigenvalues : L → ℂ)
  let dy := diagonal (RCLike.ofReal ∘ hys.eigenvalues : L → ℂ)
  obtain ⟨w, hw⟩ := perm_conj_diagonal e (RCLike.ofReal ∘ hxs.eigenvalues)
  have hw' : Unitary.conjStarAlgAut ℂ Mat w dx = dy := by
    rw [show dx = diagonal (RCLike.ofReal ∘ hxs.eigenvalues) from rfl, hw]
    congr 1
    funext i
    exact congrArg RCLike.ofReal (he i)
  let u := hys.eigenvectorUnitary * w * star hxs.eigenvectorUnitary
  refine ⟨u, ?_⟩
  change Unitary.conjStarAlgAut ℂ Mat u x = y
  unfold u
  rw [Unitary.conjStarAlgAut_mul_apply, Unitary.conjStarAlgAut_mul_apply]
  rw [hxs.conjStarAlgAut_star_eigenvectorUnitary, show diagonal
    (RCLike.ofReal ∘ hxs.eigenvalues) = dx from rfl, hw']
  exact hys.spectral_theorem.symm

/-- Retain the part of the conjugating unitary supported on the source
projection. This provides all the anchor hypotheses for unitary assembly. -/
theorem equal_rank_projection_anchor {x y : Mat}
    (hx : IsStarProjection x) (hy : IsStarProjection y) (rank : x.rank = y.rank) :
    ∃ v : Mat, star v * v = x ∧ v * star v = y ∧ v * x = v ∧ y * v = v := by
  obtain ⟨u, hu⟩ := equal_rank_projection_conj hx hy rank
  refine ⟨(u : Mat) * x, ?_, ?_, ?_, ?_⟩
  · rw [star_mul, hx.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star (u : Mat)),
      Unitary.coe_star_mul_self, one_mul, hx.isIdempotentElem.eq]
  · rw [star_mul, hx.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (u : Mat),
      hx.isIdempotentElem.eq, hu]
  · rw [mul_assoc, hx.isIdempotentElem.eq]
  · rw [← hu, mul_assoc ((u : Mat) * x), ← mul_assoc (star (u : Mat)),
      Unitary.coe_star_mul_self, one_mul, mul_assoc, hx.isIdempotentElem.eq]

/-- For a complex matrix projection, the ordinary trace is its natural rank. -/
theorem trace_projection_eq_rank {x : Mat} (hx : IsStarProjection x) :
    x.trace = (x.rank : ℂ) := by
  classical
  have hs : x.IsHermitian := hx.isSelfAdjoint.star_eq
  rw [hs.trace_eq_sum_eigenvalues, hs.rank_eq_card_non_zero_eigs]
  calc
    _ = ∑ i, if hs.eigenvalues i ≠ 0 then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rcases eigenvalue_zero_or_one x hs hx.isIdempotentElem.eq i with hi | hi <;> simp [hi]
    _ = _ := by rw [Finset.sum_boole, Fintype.card_subtype]

end Projections

section MatrixRepresentations
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Finite-dimensional uniqueness into one full matrix algebra: equal
multiplicities on one rank-one projection per block imply unitary conjugacy
of arbitrary unital complex star homomorphisms. -/
theorem matrix_repr_conjugates_of_rank
    (φ ψ : Stage N →⋆ₐ[ℂ] Matrix L L ℂ) (p : ∀ k, N k)
    (same : ∀ k, (φ (matrixUnit k (p k) (p k))).rank = (ψ (matrixUnit k (p k) (p k))).rank) :
    ∃ u : unitary (Matrix L L ℂ), ∀ x, (u : Matrix L L ℂ) * φ x * star (u : Matrix L L ℂ) = ψ x := by
  have proj (k : I) : IsStarProjection (matrixUnit k (p k) (p k)) :=
    matrixUnit_diagonal_projection k (p k)
  have anchors (k : I) := equal_rank_projection_anchor ((proj k).map φ) ((proj k).map ψ) (same k)
  choose v hv using anchors
  exact star_hom_conjugates_of_anchors φ ψ p v
    (fun k => (hv k).1) (fun k => (hv k).2.1) (fun k => (hv k).2.2.1) (fun k => (hv k).2.2.2)

end MatrixRepresentations

section Products
variable {I J : Type*} [Fintype I] [DecidableEq I]
variable {N : I → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]
variable {T : J → Type*} [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]

/-- Finite-dimensional uniqueness into a product of matrix algebras.
Matching the unnormalized traces of the rank-one generators in each target
block is sufficient; it is equivalent to matching their multiplicities. -/
theorem product_repr_conjugates_of_trace
    (φ ψ : Stage N →⋆ₐ[ℂ] Stage T) (p : ∀ k, N k)
    (same : ∀ k j, (φ (matrixUnit k (p k) (p k)) j).trace =
      (ψ (matrixUnit k (p k) (p k)) j).trace) :
    ∃ u : unitary (Stage T), ∀ x, (u : Stage T) * φ x * star (u : Stage T) = ψ x := by
  let ev (j : J) : Stage T →⋆ₐ[ℂ] Matrix (T j) (T j) ℂ :=
    { Pi.evalAlgHom ℂ (fun j => Matrix (T j) (T j) ℂ) j with map_star' := fun _ => rfl }
  have hr (j : J) (k : I) :
      ((ev j).comp φ (matrixUnit k (p k) (p k))).rank =
        ((ev j).comp ψ (matrixUnit k (p k) (p k))).rank := by
    have proj : IsStarProjection (matrixUnit k (p k) (p k)) :=
      matrixUnit_diagonal_projection k (p k)
    have h := same k j
    change ((ev j).comp φ (matrixUnit k (p k) (p k))).trace =
      ((ev j).comp ψ (matrixUnit k (p k) (p k))).trace at h
    rw [trace_projection_eq_rank (proj.map ((ev j).comp φ)),
      trace_projection_eq_rank (proj.map ((ev j).comp ψ))] at h
    exact_mod_cast h
  have h (j : J) := matrix_repr_conjugates_of_rank ((ev j).comp φ) ((ev j).comp ψ) p (hr j)
  choose u hu using h
  let U : Stage T := fun j => u j
  have hU : U ∈ unitary (Stage T) := Unitary.mem_iff.2
    ⟨funext (fun j => Unitary.coe_star_mul_self (u j)),
     funext (fun j => Unitary.coe_mul_star_self (u j))⟩
  exact ⟨⟨U, hU⟩, fun x => funext (fun j => hu j x)⟩

end Products
end AFFiniteConjugacy

#print axioms AFFiniteConjugacy.equal_rank_projection_conj
#print axioms AFFiniteConjugacy.equal_rank_projection_anchor
#print axioms AFFiniteConjugacy.matrix_repr_conjugates_of_rank
#print axioms AFFiniteConjugacy.trace_projection_eq_rank
#print axioms AFFiniteConjugacy.product_repr_conjugates_of_trace
#print axioms AFFiniteConjugacy.matrixUnit_diagonal_projection
