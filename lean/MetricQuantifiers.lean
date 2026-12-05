import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Quantifier stability for normalized continuous semantics. -/

namespace AFContinuousGame

open Set

universe u v

/-- Normalized truth values, with the inherited real metric. -/
abbrev Truth := Set.Icc (0 : ℝ) 1

instance truthFact : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

private theorem truthBddBelow {X : Type u} (f : X → Truth) :
    BddBelow (Set.range (fun x => (f x : ℝ))) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact (f x).property.1⟩

private theorem truthBddAbove {X : Type u} (f : X → Truth) :
    BddAbove (Set.range (fun x => (f x : ℝ))) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact (f x).property.2⟩

/-- Infimum changes by at most a uniform pointwise bound. -/
theorem dist_iInf_le_of_pointwise {X : Type u} [Nonempty X] (f g : X → Truth)
    {ε : ℝ} (h : ∀ x, dist (f x) (g x) ≤ ε) :
    dist (⨅ x, f x) (⨅ x, g x) ≤ ε := by
  change |((⨅ x, f x) : Truth).val - ((⨅ x, g x) : Truth).val| ≤ ε
  rw [Set.Icc.coe_iInf zero_le_one, Set.Icc.coe_iInf zero_le_one, abs_le]
  have h₁ : (⨅ x, (f x : ℝ)) - ε ≤ ⨅ x, (g x : ℝ) := by
    apply le_ciInf
    intro x
    have hx := ciInf_le (truthBddBelow f) x
    have hk := (abs_le.mp (h x)).2
    linarith
  have h₂ : (⨅ x, (g x : ℝ)) - ε ≤ ⨅ x, (f x : ℝ) := by
    apply le_ciInf
    intro x
    have hx := ciInf_le (truthBddBelow g) x
    have hk := (abs_le.mp (h x)).1
    linarith
  constructor <;> linarith

/-- Supremum changes by at most a uniform pointwise bound. -/
theorem dist_iSup_le_of_pointwise {X : Type u} [Nonempty X] (f g : X → Truth)
    {ε : ℝ} (h : ∀ x, dist (f x) (g x) ≤ ε) :
    dist (⨆ x, f x) (⨆ x, g x) ≤ ε := by
  change |((⨆ x, f x) : Truth).val - ((⨆ x, g x) : Truth).val| ≤ ε
  rw [Set.Icc.coe_iSup zero_le_one, Set.Icc.coe_iSup zero_le_one, abs_le]
  have h₁ : (⨆ x, (f x : ℝ)) ≤ (⨆ x, (g x : ℝ)) + ε := by
    apply ciSup_le
    intro x
    have hx := le_ciSup (truthBddAbove g) x
    have hk := (abs_le.mp (h x)).2
    linarith
  have h₂ : (⨆ x, (g x : ℝ)) ≤ (⨆ x, (f x : ℝ)) + ε := by
    apply ciSup_le
    intro x
    have hx := le_ciSup (truthBddAbove f) x
    have hk := (abs_le.mp (h x)).1
    linarith
  constructor <;> linarith

private theorem inf_le_of_approximates {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    (f : X → Truth) (g : Y → Truth)
    (h : ∀ y ε, 0 < ε → ∃ x, dist (f x) (g y) < ε) :
    (⨅ x, f x) ≤ (⨅ y, g y) := by
  change ((⨅ x, f x) : Truth).val ≤ ((⨅ y, g y) : Truth).val
  rw [Set.Icc.coe_iInf zero_le_one, Set.Icc.coe_iInf zero_le_one]
  apply le_ciInf
  intro y
  by_contra! hy
  obtain ⟨x, hx⟩ := h y ((⨅ x, (f x : ℝ)) - (g y : ℝ)) (sub_pos.mpr hy)
  have hb := ciInf_le (truthBddBelow f) x
  have hc := (abs_lt.mp hx).2
  linarith

private theorem sup_le_of_approximates {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    (f : X → Truth) (g : Y → Truth)
    (h : ∀ x ε, 0 < ε → ∃ y, dist (f x) (g y) < ε) :
    (⨆ x, f x) ≤ (⨆ y, g y) := by
  change ((⨆ x, f x) : Truth).val ≤ ((⨆ y, g y) : Truth).val
  rw [Set.Icc.coe_iSup zero_le_one, Set.Icc.coe_iSup zero_le_one]
  apply ciSup_le
  intro x
  by_contra! hx
  obtain ⟨y, hy⟩ := h x ((f x : ℝ) - (⨆ y, (g y : ℝ))) (sub_pos.mpr hx)
  have hb := le_ciSup (truthBddAbove g) y
  have hc := (abs_lt.mp hy).2
  linarith

/-- Two ranges of values that mutually approximate each other have equal infima. -/
theorem iInf_eq_of_mutual_approx {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    (f : X → Truth) (g : Y → Truth)
    (hL : ∀ x ε, 0 < ε → ∃ y, dist (f x) (g y) < ε)
    (hR : ∀ y ε, 0 < ε → ∃ x, dist (f x) (g y) < ε) :
    (⨅ x, f x) = (⨅ y, g y) := by
  apply le_antisymm (inf_le_of_approximates _ _ hR)
  apply inf_le_of_approximates
  intro x ε hε
  obtain ⟨y, hy⟩ := hL x ε hε
  exact ⟨y, by simpa only [dist_comm] using hy⟩

/-- Two ranges of values that mutually approximate each other have equal suprema. -/
theorem iSup_eq_of_mutual_approx {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    (f : X → Truth) (g : Y → Truth)
    (hL : ∀ x ε, 0 < ε → ∃ y, dist (f x) (g y) < ε)
    (hR : ∀ y ε, 0 < ε → ∃ x, dist (f x) (g y) < ε) :
    (⨆ x, f x) = (⨆ y, g y) := by
  apply le_antisymm (sup_le_of_approximates _ _ hL)
  apply sup_le_of_approximates
  intro y ε hε
  obtain ⟨x, hx⟩ := hR y ε hε
  exact ⟨x, by simpa only [dist_comm] using hx⟩

end AFContinuousGame

#print axioms AFContinuousGame.dist_iInf_le_of_pointwise
#print axioms AFContinuousGame.dist_iSup_le_of_pointwise
#print axioms AFContinuousGame.iInf_eq_of_mutual_approx
#print axioms AFContinuousGame.iSup_eq_of_mutual_approx
