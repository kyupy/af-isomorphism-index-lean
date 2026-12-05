import CoveredColimits
import NormCompletionBridge

/-!
# From a covered, isometric zigzag to complete ambient algebras

This is the end-to-end passage from **given exact** interleaving arrows on
finite stages to their algebraic unions and dense complete ambient algebras.
It does not find interleavings, prove Bratteli realization, or establish
that supplied stage data arise from AF K₀.
-/

universe u

namespace AFAlgebraicLimit

section Isometry
variable {S : ℕ → Type u}
variable [∀ n, Semiring (S n)] [∀ n, Star (S n)] [∀ n, Algebra ℂ (S n)]
variable [∀ n, PseudoMetricSpace (S n)]
variable {C : Type u} [Semiring C] [Star C] [Algebra ℂ C] [PseudoMetricSpace C]
variable {D : Type*} [PseudoMetricSpace D]
variable {step : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)}

/-- Isometry can be checked on a covering sequence of compatible legs.
To compare any two elements, place both in one stage. -/
theorem isometry_of_covered_stages
    (L : SeqColimit S step C) (cover : ∀ x : C, ∃ (n : ℕ) (a : S n), L.leg n a = x)
    (isoLeg : ∀ n, Isometry (L.leg n))
    (h : C → D) (hf : ∀ n, Isometry (h ∘ L.leg n)) :
    Isometry h := Isometry.of_dist_eq fun x y => by
  obtain ⟨n, a, b, rfl, rfl⟩ := SeqColimit.pair_covered step L.leg L.leg_step cover x y
  exact ((hf n).dist_eq a b).trans ((isoLeg n).dist_eq a b).symm

end Isometry

section Parity
variable {E O : ℕ → Type u}
variable [∀ n, Semiring (E n)] [∀ n, Star (E n)] [∀ n, Algebra ℂ (E n)]
variable [∀ n, Semiring (O n)] [∀ n, Star (O n)] [∀ n, Algebra ℂ (O n)]
variable [∀ n, MetricSpace (E n)] [∀ n, MetricSpace (O n)]
variable {Ce Co : Type u} [Semiring Ce] [Star Ce] [Algebra ℂ Ce] [MetricSpace Ce]
variable [Semiring Co] [Star Co] [Algebra ℂ Co] [MetricSpace Co]
variable {e : ∀ n, E n →⋆ₐ[ℂ] E (n + 1)} {o : ∀ n, O n →⋆ₐ[ℂ] O (n + 1)}
variable {A B : Type*}
variable [MetricSpace A] [Semiring A] [Star A] [Algebra ℂ A]
variable [IsTopologicalSemiring A] [ContinuousStar A] [CompleteSpace A]
variable [MetricSpace B] [Semiring B] [Star B] [Algebra ℂ B]
variable [IsTopologicalSemiring B] [ContinuousStar B] [CompleteSpace B]

/-- Exact interleavings of isometric stage embeddings produce an isometric
star-algebra isomorphism of complete ambient algebras, compatible with all
stage legs and the supplied continuous traces. Each parity union is specified
by compatible isometric legs with exact joint coverage; only the subsequent
isometric embeddings of these two unions into complete targets are dense. -/
theorem parity_isometric_completion_equiv
    (le : ∀ n, E n →⋆ₐ[ℂ] Ce) (lo : ∀ n, O n →⋆ₐ[ℂ] Co)
    (leNear : ∀ n, (le (n + 1)).comp (e n) = le n)
    (loNear : ∀ n, (lo (n + 1)).comp (o n) = lo n)
    (leIso : ∀ n, Isometry (le n)) (loIso : ∀ n, Isometry (lo n))
    (leCover : ∀ x : Ce, ∃ (n : ℕ) (a : E n), le n a = x)
    (loCover : ∀ x : Co, ∃ (n : ℕ) (a : O n), lo n a = x)
    (f : ∀ n, E n →⋆ₐ[ℂ] O n) (g : ∀ n, O n →⋆ₐ[ℂ] E (n + 1))
    (ef : ∀ n, (g n).comp (f n) = e n)
    (of : ∀ n, (f (n + 1)).comp (g n) = o n)
    (fIso : ∀ n, Isometry (f n))
    (i : Ce →⋆ₐ[ℂ] A) (j : Co →⋆ₐ[ℂ] B)
    (iIso : Isometry i) (jIso : Isometry j) (iDense : DenseRange i) (jDense : DenseRange j)
    (τA : A → ℂ) (τB : B → ℂ) (cA : Continuous τA) (cB : Continuous τB)
    (tr : ∀ n x, τA (i (le n x)) = τB (j (lo n (f n x)))) :
    ∃ H : A ≃⋆ₐ[ℂ] B, Isometry H ∧
      (∀ n a, H (i (le n a)) = j (lo n (f n a))) ∧
      (∀ a, τB (H a) = τA a) := by
  let Le := SeqColimit.ofCovered e le leNear (fun n => (leIso n).injective) leCover
  let Lo := SeqColimit.ofCovered o lo loNear (fun n => (loIso n).injective) loCover
  obtain ⟨h, hf, _⟩ := parity_colimits_equiv Le Lo f g ef of
  have stage (n : ℕ) (x : E n) : h (le n x) = lo n (f n x) := DFunLike.congr_fun (hf n) x
  have hIso : Isometry h := isometry_of_covered_stages Le leCover leIso h (fun n => by
    change Isometry (fun x => h (le n x))
    simpa only [stage, Function.comp_def] using (loIso n).comp (fIso n))
  have tr' (x : Ce) : τA (i x) = τB (j (h x)) := by
    obtain ⟨n, a, rfl⟩ := leCover x
    rw [stage, tr]
  obtain ⟨H, Hi, He, Ht⟩ := AFNormCompletion.iso_of_dense_isometric_star_iso_preserves_trace
    i j h iIso jIso hIso iDense jDense τA τB cA cB tr'
  refine ⟨H, Hi, ?_, Ht⟩
  intro n a
  rw [He, stage]

end Parity
end AFAlgebraicLimit

#print axioms AFAlgebraicLimit.isometry_of_covered_stages
#print axioms AFAlgebraicLimit.parity_isometric_completion_equiv
