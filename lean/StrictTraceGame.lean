import GroupGame
import StrictTraceKernel

/-!
# Lift additive EF to the strict trace order

The rational trace coordinate is copied verbatim in each move. At the
terminal position, affine integer forms have identical trace and their
kernel coordinates vanish simultaneously. This verifies both equality
and every order test with the distinguished unit.
-/

namespace AFGroupGame

open AFPadding
open scoped BigOperators Ordinal

universe u

section TraceSide

variable {ι G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- Integer affine form with the distinguished unit as its constant. -/
def unitForm (g : ι → AFTraceKernel.Group G) (m : ℤ) (s : Finset ι) (c : ι → ℤ) :
    AFTraceKernel.Group G :=
  m • (AFTraceKernel.unit : AFTraceKernel.Group G) + ∑ i ∈ s, c i • g i

/-- Terminal matches preserve equality and positivity of all integer affine forms. -/
def ScaledMatch (g : ι → AFTraceKernel.Group G) (h : ι → AFTraceKernel.Group H) : Prop :=
  ∀ (m : ℤ) (s : Finset ι) (c : ι → ℤ),
    (unitForm g m s c = 0 ↔ unitForm h m s c = 0) ∧
      (AFTraceKernel.Pos (unitForm g m s c) ↔ AFTraceKernel.Pos (unitForm h m s c))

private theorem form_snd (g : ι → AFTraceKernel.Group G) (m : ℤ) (s : Finset ι) (c : ι → ℤ) :
    (unitForm g m s c).2 = ∑ i ∈ s, c i • (g i).2 := by
  change AddMonoidHom.snd AFTraceKernel.thirds G (unitForm g m s c) = _
  simp only [unitForm, map_add, map_sum, map_zsmul]
  change m • (0 : G) + (∑ i ∈ s, c i • (g i).2) = _
  simp

private theorem trace_form_eq {g : ι → AFTraceKernel.Group G} {h : ι → AFTraceKernel.Group H}
    (hcoord : ∀ i, (g i).1 = (h i).1) (m : ℤ) (s : Finset ι) (c : ι → ℤ) :
    AFTraceKernel.traceQ (unitForm g m s c) = AFTraceKernel.traceQ (unitForm h m s c) := by
  have ht (i : ι) : AFTraceKernel.traceQ (g i) = AFTraceKernel.traceQ (h i) :=
    congrArg (fun z : AFTraceKernel.thirds => (z : ℚ)) (hcoord i)
  simp only [unitForm, map_add, map_sum, map_zsmul, AFTraceKernel.traceQ_unit, ht]

private theorem trace_and_kernel_zero (v : AFTraceKernel.Group G) :
    v = 0 ↔ AFTraceKernel.traceQ v = 0 ∧ v.2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨map_zero _, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1) h2

/-- Copying the trace coordinate upgrades an additive atomic match to a scaled one. -/
theorem scaledMatch_of_groupMatch {g : ι → AFTraceKernel.Group G}
    {h : ι → AFTraceKernel.Group H}
    (hcoord : ∀ i, (g i).1 = (h i).1)
    (hat : GroupMatch (fun i => (g i).2) (fun i => (h i).2)) :
    ScaledMatch g h := by
  intro m s c
  have ht := trace_form_eq hcoord m s c
  have hz : unitForm g m s c = 0 ↔ unitForm h m s c = 0 := by
    rw [trace_and_kernel_zero, trace_and_kernel_zero, ht, form_snd, form_snd]
    exact and_congr_right fun _ => hat s c
  exact ⟨hz, (AFTraceKernel.cone _).trans ((or_congr hz (by rw [ht])).trans (AFTraceKernel.cone _).symm)⟩

/-- Winning continuation for the ordinal game with strict order and a named unit. -/
def DynamicScaledEF (γ : Ordinal.{u}) (ι : Type u)
    (g : ι → AFTraceKernel.Group G) (h : ι → AFTraceKernel.Group H) : Prop :=
  (γ = 0 → ScaledMatch g h) ∧ ∀ β < γ,
    (∀ x, ∃ y, DynamicScaledEF β (Option ι) (ExtendTuple g x) (ExtendTuple h y)) ∧
    (∀ y, ∃ x, DynamicScaledEF β (Option ι) (ExtendTuple g x) (ExtendTuple h y))
termination_by γ

private theorem snd_extend (g : ι → AFTraceKernel.Group G) (x : AFTraceKernel.Group G) :
    (fun i => (ExtendTuple g x i).2) = ExtendTuple (fun i => (g i).2) x.2 := by
  funext i
  cases i <;> rfl

/-- Copying the first coordinate throughout the game preserves the ordinal clock. -/
theorem dynamicScaled_of_dynamicGroup (γ : Ordinal.{u}) (ι : Type u)
    (g : ι → AFTraceKernel.Group G) (h : ι → AFTraceKernel.Group H)
    (hc : ∀ i, (g i).1 = (h i).1)
    (p : DynamicGroup γ ι (fun i => (g i).2) (fun i => (h i).2)) :
    DynamicScaledEF γ ι g h := by
  induction γ using WellFoundedLT.induction generalizing ι with
  | ind γ ih =>
    rw [DynamicGroup] at p
    rw [DynamicScaledEF]
    refine ⟨fun hz => scaledMatch_of_groupMatch hc (p.1 hz), fun β hb => ⟨?_, ?_⟩⟩
    · intro x
      obtain ⟨y₂, r⟩ := (p.2 β hb).1 x.2
      let y : AFTraceKernel.Group H := (x.1, y₂)
      refine ⟨y, ih β hb (Option ι) _ _ ?_ ?_⟩
      · intro i
        cases i with
        | none => rfl
        | some i => exact hc i
      · rw [snd_extend, snd_extend]
        exact r
    · intro y
      obtain ⟨x₂, r⟩ := (p.2 β hb).2 y.2
      let x : AFTraceKernel.Group G := (y.1, x₂)
      refine ⟨x, ih β hb (Option ι) _ _ ?_ ?_⟩
      · intro i
        cases i with
        | none => rfl
        | some i => exact hc i
      · rw [snd_extend, snd_extend]
        exact r

end TraceSide

/-- The exact finite-support tree groups, with the strict trace order and named unit. -/
theorem treeStrictTraceEF_transfer {A B : Type u} [LinearOrder A] [LinearOrder B]
    (p : ℕ → ℕ) (γ : Ordinal.{u})
    (ho : DynamicEF (ω * γ) PEmpty (PEmpty.elim : PEmpty → A) (PEmpty.elim : PEmpty → B)) :
    DynamicScaledEF γ PEmpty
      (PEmpty.elim : PEmpty → AFTraceKernel.Group (TreeG p A))
      (PEmpty.elim : PEmpty → AFTraceKernel.Group (TreeG p B)) := by
  apply dynamicScaled_of_dynamicGroup _ _ _ _ (fun i => i.elim)
  have hA : (fun i : PEmpty.{u + 1} => (PEmpty.elim i : AFTraceKernel.Group (TreeG p A)).2) =
      (PEmpty.elim : PEmpty → TreeG p A) := funext fun i => i.elim
  have hB : (fun i : PEmpty.{u + 1} => (PEmpty.elim i : AFTraceKernel.Group (TreeG p B)).2) =
      (PEmpty.elim : PEmpty → TreeG p B) := funext fun i => i.elim
  rw [hA, hB]
  exact treeGroupEF_transfer p γ ho

/-- Padding the order at ω·γ suffices for rank γ in the strict trace-ordered games. -/
theorem paddedTreeStrictTraceEF {I J : Type u} [LinearOrder I] [LinearOrder J]
    (p : ℕ → ℕ) (γ : Ordinal.{u}) (hi : HasLeastIndex I) (hj : HasLeastIndex J) :
    DynamicScaledEF γ PEmpty
      (PEmpty.elim : PEmpty → AFTraceKernel.Group (TreeG p (Blocks I (ω * γ))))
      (PEmpty.elim : PEmpty → AFTraceKernel.Group (TreeG p (Blocks J (ω * γ)))) :=
  treeStrictTraceEF_transfer p γ (blocks_dynamicEF hi hj)

end AFGroupGame

#print axioms AFGroupGame.scaledMatch_of_groupMatch
#print axioms AFGroupGame.treeStrictTraceEF_transfer
#print axioms AFGroupGame.paddedTreeStrictTraceEF
