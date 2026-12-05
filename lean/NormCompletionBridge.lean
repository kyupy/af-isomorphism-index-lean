import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Transport through norm completion

Dense isometric embeddings of the algebraic unions identify the norm
completions of isometrically star-isomorphic prealgebras. This module
assumes the dense embeddings and an isometric algebraic isomorphism;
it does not construct an AF presentation or an ambient AF algebra.
-/

namespace AFNormCompletion

section Extend
variable {X A B : Type*}
variable [UniformSpace X] [Semiring X] [Star X] [Algebra ℂ X]
variable [UniformSpace A] [Semiring A] [Star A] [Algebra ℂ A]
variable [IsTopologicalSemiring A] [ContinuousStar A]
variable [UniformSpace B] [Semiring B] [Star B] [Algebra ℂ B]
variable [IsTopologicalSemiring B] [ContinuousStar B] [CompleteSpace B] [T2Space B]

/-- The uniformly continuous extension of a star hom through a dense uniform
embedding is an actual star hom. Mathlib's dense ring-hom extension gives
addition and multiplication; density yields star preservation. -/
theorem extend_star_hom
    (i : X →⋆ₐ[ℂ] A) (f : X →⋆ₐ[ℂ] B)
    (hi : IsUniformInducing i) (hd : DenseRange i) (hf : UniformContinuous f) :
    ∃ F : A →⋆ₐ[ℂ] B, UniformContinuous F ∧ ∀ x, F (i x) = f x := by
  let F : A →+* B :=
    IsDenseInducing.extendRingHom (i := i.toAlgHom.toRingHom) (f := f.toAlgHom.toRingHom)
      hi hd hf
  have hFu : UniformContinuous F :=
    uniformContinuous_uniformly_extend hi hd hf
  have hFi (x : X) : F (i x) = f x := uniformly_extend_of_ind hi hd hf x
  have hFstar (a : A) : F (star a) = star (F a) := by
    apply congrFun (hd.equalizer (hFu.continuous.comp continuous_star)
      (continuous_star.comp hFu.continuous) ?_) a
    funext x
    change F (star (i x)) = star (F (i x))
    rw [← map_star, hFi, hFi, map_star]
  let F' : A →⋆ₐ[ℂ] B :=
    { F with
      commutes' := by
        intro c
        change F (algebraMap ℂ A c) = algebraMap ℂ B c
        simpa only [AlgHomClass.commutes] using hFi (algebraMap ℂ X c)
      map_star' := hFstar }
  exact ⟨F', hFu, hFi⟩

end Extend

section Equivalence
variable {X Y A B : Type*}
variable [PseudoMetricSpace X] [Semiring X] [Star X] [Algebra ℂ X]
variable [PseudoMetricSpace Y] [Semiring Y] [Star Y] [Algebra ℂ Y]
variable [MetricSpace A] [Semiring A] [Star A] [Algebra ℂ A]
variable [IsTopologicalSemiring A] [ContinuousStar A] [CompleteSpace A]
variable [MetricSpace B] [Semiring B] [Star B] [Algebra ℂ B]
variable [IsTopologicalSemiring B] [ContinuousStar B] [CompleteSpace B]

/-- Uniquely extend the algebraic isomorphism of two dense isometric subalgebras
to an isometric star-algebra equivalence of the complete ambient algebras.
The theorem accepts dense isometric star homs rather than demanding a
specific subtype representation of the algebraic unions. -/
theorem iso_of_dense_isometric_star_iso
    (i : X →⋆ₐ[ℂ] A) (j : Y →⋆ₐ[ℂ] B) (e : X ≃⋆ₐ[ℂ] Y)
    (hi : Isometry i) (hj : Isometry j) (he : Isometry e)
    (di : DenseRange i) (dj : DenseRange j) :
    ∃ E : A ≃⋆ₐ[ℂ] B, Isometry E ∧
      (∀ x, E (i x) = j (e x)) ∧
      (∀ y, E.symm (j y) = i (e.symm y)) := by
  have hei : Isometry e.symm := Isometry.of_dist_eq fun x y => by
    rw [← he.dist_eq, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨F, hF, hFi⟩ := extend_star_hom i (j.comp e.toStarAlgHom)
    hi.isUniformInducing di (hj.uniformContinuous.comp he.uniformContinuous)
  obtain ⟨G, hG, hGj⟩ := extend_star_hom j (i.comp e.symm.toStarAlgHom)
    hj.isUniformInducing dj (hi.uniformContinuous.comp hei.uniformContinuous)
  have GF : G.comp F = StarAlgHom.id ℂ A := by
    apply DFunLike.coe_injective
    apply di.equalizer (hG.continuous.comp hF.continuous) continuous_id
    funext x
    change G (F (i x)) = i x
    rw [hFi]
    change G (j (e x)) = i x
    rw [hGj]
    change i (e.symm (e x)) = i x
    rw [e.symm_apply_apply]
  have FG : F.comp G = StarAlgHom.id ℂ B := by
    apply DFunLike.coe_injective
    apply dj.equalizer (hF.continuous.comp hG.continuous) continuous_id
    funext y
    change F (G (j y)) = j y
    rw [hGj]
    change F (i (e.symm y)) = j y
    rw [hFi]
    change j (e (e.symm y)) = j y
    rw [e.apply_symm_apply]
  have Fi : Isometry F := Isometry.of_dist_eq (fun a b => by
    refine DenseRange.induction_on₂ di ?_ ?_ a b
    · exact isClosed_eq (continuous_dist.comp
          ((hF.continuous.comp continuous_fst).prodMk (hF.continuous.comp continuous_snd)))
        continuous_dist
    · intro x y
      rw [hFi, hFi]
      exact (hj.dist_eq _ _).trans ((he.dist_eq _ _).trans (hi.dist_eq _ _).symm))
  exact ⟨StarAlgEquiv.ofStarAlgHom F G GF FG, Fi, hFi, hGj⟩

/-- Continuous traces agreeing through the algebraic isomorphism agree through
the completed isomorphism. Only continuity of the two predicates is used. -/
theorem iso_of_dense_isometric_star_iso_preserves_trace
    (i : X →⋆ₐ[ℂ] A) (j : Y →⋆ₐ[ℂ] B) (e : X ≃⋆ₐ[ℂ] Y)
    (hi : Isometry i) (hj : Isometry j) (he : Isometry e)
    (di : DenseRange i) (dj : DenseRange j)
    (τA : A → ℂ) (τB : B → ℂ) (cA : Continuous τA) (cB : Continuous τB)
    (tr : ∀ x, τA (i x) = τB (j (e x))) :
    ∃ E : A ≃⋆ₐ[ℂ] B, Isometry E ∧ (∀ x, E (i x) = j (e x)) ∧
      (∀ a, τB (E a) = τA a) := by
  obtain ⟨E, hE, ei, _⟩ := iso_of_dense_isometric_star_iso i j e hi hj he di dj
  refine ⟨E, hE, ei, ?_⟩
  intro a
  apply congrFun (di.equalizer (cB.comp hE.continuous) cA ?_) a
  funext x
  change τB (E (i x)) = τA (i x)
  rw [ei, tr]

end Equivalence

end AFNormCompletion

#print axioms AFNormCompletion.extend_star_hom
#print axioms AFNormCompletion.iso_of_dense_isometric_star_iso
#print axioms AFNormCompletion.iso_of_dense_isometric_star_iso_preserves_trace
