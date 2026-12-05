import CoveredColimits
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Canonical norm on an algebraic union of C*-stages

Take the actual directed-system quotient by equality at a later stage.
Isometry of the maps makes the original stage norms compatible on this
quotient. This construction does not need an ambient normed algebra,
and does not assert that a given dimension group has such a sequence.
-/

universe u

namespace AFAlgebraicLimit

noncomputable section

variable {S : ℕ → Type u} [∀ n, CStarAlgebra (S n)]

/-- A coherent sequence of actual unital isometric star algebra maps.
Injections follow from the asserted isometries. -/
structure IsometricSequence (S : ℕ → Type u) [∀ n, CStarAlgebra (S n)] where
  map : ∀ {i j : ℕ}, i ≤ j → S i →⋆ₐ[ℂ] S j
  map_refl : ∀ {i} (x : S i), map (le_refl i) x = x
  map_trans : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) (x : S i),
    map g (map h x) = map (h.trans g) x
  isometric : ∀ {i j} (h : i ≤ j), Isometry (map h)

namespace IsometricSequence

variable (D : IsometricSequence S)

/-- The all-pairs transition function for the directed quotient. -/
abbrev arrows (i j : ℕ) (h : i ≤ j) := D.map h

instance : DirectedSystem S (fun {_ _} h => D.map h) where
  map_self := by intro i x; exact D.map_refl x
  map_map := by intro k j i h g x; exact D.map_trans h g x

/-- The canonical algebraic union: representatives are equal exactly
when their images agree in some common later stage. -/
def Union := DirectLimit S D.arrows

-- A type synonym keeps the composition of the quotient's topological
-- instances from shadowing the metric topology defined below.
instance : Ring D.Union := inferInstanceAs (Ring (DirectLimit S D.arrows))
instance : StarRing D.Union := inferInstanceAs (StarRing (DirectLimit S D.arrows))
instance : Algebra ℂ D.Union := inferInstanceAs (Algebra ℂ (DirectLimit S D.arrows))
instance : StarModule ℂ D.Union := inferInstanceAs (StarModule ℂ (DirectLimit S D.arrows))

/-- The canonical unital star-algebra map from stage `i`. -/
def leg (i : ℕ) : S i →⋆ₐ[ℂ] D.Union where
  __ := DirectLimit.Algebra.of (R := ℂ) S D.arrows i
  map_star' x := (DirectLimit.star_def i x).symm

@[simp] theorem leg_coherent {i j : ℕ} (h : i ≤ j) (x : S i) :
    D.leg j (D.map h x) = D.leg i x :=
  DirectLimit.mk_apply (f := D.arrows) i j x h

theorem leg_covered (x : D.Union) : ∃ i z, D.leg i z = x := by
  obtain ⟨i, z, rfl⟩ := DirectLimit.exists_eq_mk D.arrows x
  exact ⟨i, z, rfl⟩

theorem pair_covered (x y : D.Union) :
    ∃ i a b, D.leg i a = x ∧ D.leg i b = y := by
  obtain ⟨i, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ D.arrows x y
  exact ⟨i, a, b, rfl, rfl⟩

/-- The norm is evaluated on a representative, with the well-definedness
proof supplied by the isometric transitions. -/
def normValue : D.Union → ℝ :=
  DirectLimit.lift D.arrows (fun _ x => ‖x‖)
    (fun _ _ h x => ((D.isometric h).norm_map_of_map_zero (map_zero _) x).symm)

@[simp] theorem normValue_leg (i : ℕ) (x : S i) :
    D.normValue (D.leg i x) = ‖x‖ := rfl

instance : Norm D.Union := ⟨D.normValue⟩

/-- This is a norm, not just a seminorm on the quotient. Its triangle
inequality is checked on a common stage. -/
theorem normedSpaceCore : NormedSpace.Core ℂ D.Union where
  norm_nonneg x := by
    obtain ⟨i, a, rfl⟩ := D.leg_covered x
    change 0 ≤ D.normValue (D.leg i a)
    rw [D.normValue_leg]
    exact norm_nonneg _
  norm_smul c x := by
    obtain ⟨i, a, rfl⟩ := D.leg_covered x
    change D.normValue (c • D.leg i a) = ‖c‖ * D.normValue (D.leg i a)
    rw [← map_smul, D.normValue_leg, D.normValue_leg, norm_smul]
  norm_triangle x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := D.pair_covered x y
    change D.normValue (D.leg i a + D.leg i b) ≤
      D.normValue (D.leg i a) + D.normValue (D.leg i b)
    rw [← map_add, D.normValue_leg, D.normValue_leg, D.normValue_leg]
    exact norm_add_le _ _
  norm_eq_zero_iff x := by
    obtain ⟨i, a, rfl⟩ := D.leg_covered x
    change D.normValue (D.leg i a) = 0 ↔ D.leg i a = 0
    rw [D.normValue_leg, norm_eq_zero]
    constructor
    · rintro rfl
      exact map_zero _
    · rw [← map_zero (D.leg i)]
      intro h
      change (⟦⟨i, a⟩⟧ : D.Union) = ⟦⟨i, 0⟩⟧ at h
      exact DirectLimit.mk_injective D.arrows (fun _ _ h => (D.isometric h).injective) i h

/-- Equip the actual quotient with its induced metric and submultiplicative
norm. There is no pre-existing ambient normed algebra in this construction. -/
instance : NormedRing D.Union where
  toRing := inferInstanceAs (Ring (DirectLimit S D.arrows))
  toNorm := ⟨D.normValue⟩
  toMetricSpace := (NormedAddCommGroup.ofCore D.normedSpaceCore).toMetricSpace
  dist_eq _ _ := rfl
  norm_mul_le x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := D.pair_covered x y
    change D.normValue (D.leg i a * D.leg i b) ≤
      D.normValue (D.leg i a) * D.normValue (D.leg i b)
    rw [← map_mul, D.normValue_leg, D.normValue_leg, D.normValue_leg]
    exact norm_mul_le _ _

@[simp] theorem norm_leg (i : ℕ) (x : S i) : ‖D.leg i x‖ = ‖x‖ := rfl

instance : NormedAlgebra ℂ D.Union where
  toAlgebra := inferInstanceAs (Algebra ℂ (DirectLimit S D.arrows))
  norm_smul_le c x := by
    obtain ⟨i, a, rfl⟩ := D.leg_covered x
    rw [← map_smul, D.norm_leg, D.norm_leg]
    exact norm_smul_le _ _

instance : CStarRing D.Union where
  norm_mul_self_le x := by
    obtain ⟨i, a, rfl⟩ := D.leg_covered x
    rw [← map_star, ← map_mul, D.norm_leg, D.norm_leg]
    exact CStarRing.norm_mul_self_le a

/-- Every stage carries its original metric in the canonical union. -/
theorem leg_isometry (i : ℕ) : Isometry (D.leg i) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, D.norm_leg]

theorem leg_injective (i : ℕ) : Function.Injective (D.leg i) :=
  (D.leg_isometry i).injective

/-- The canonical normed union also satisfies the previously formalized
algebraic sequential colimit property, without assuming an ambient algebra. -/
def isAlgebraicColimit : SeqColimit S (fun n => D.map (Nat.le_succ n)) D.Union :=
  SeqColimit.ofCovered _ D.leg
    (fun n => StarAlgHom.ext (D.leg_coherent (Nat.le_succ n)))
    D.leg_injective D.leg_covered

/-- Exact C*-identity on the normed algebraic union. -/
theorem norm_star_mul_self_eq (x : D.Union) :
    ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  obtain ⟨i, a, rfl⟩ := D.leg_covered x
  rw [← map_star, ← map_mul, D.norm_leg, D.norm_leg]
  exact CStarRing.norm_star_mul_self

end IsometricSequence
end
end AFAlgebraicLimit

#print axioms AFAlgebraicLimit.IsometricSequence.normedSpaceCore
#print axioms AFAlgebraicLimit.IsometricSequence.leg_isometry
#print axioms AFAlgebraicLimit.IsometricSequence.isAlgebraicColimit
#print axioms AFAlgebraicLimit.IsometricSequence.norm_star_mul_self_eq
