import Mathlib.SetTheory.Ordinal.Principal

/-!
# Ordinal arithmetic for a padded back-and-forth move

The remainder determines the short left interval of a reply. The reply can be
placed either in the first or in the second smaller block, inside the same
large block. The remaining strict right tail has the original large order
type. These are ordinal calculations, not a formalization of the EF game.
-/

namespace AFPadding

open Ordinal
open scoped Ordinal

universe u

variable {β γ x r : Ordinal.{u}}

/-- Re-express a large block as a positive number of smaller blocks. -/
theorem reblock (h : β ≤ γ) :
    ω ^ γ = ω ^ β * ω ^ (γ - β) := by
  rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le h]

/-- Split any offset into smaller complete blocks and its final remainder. -/
theorem offset_split (β x : Ordinal.{u}) :
    ω ^ β * (x / ω ^ β) + x % ω ^ β = x ∧ x % ω ^ β < ω ^ β :=
  ⟨Ordinal.div_add_mod x _, Ordinal.mod_lt x (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)⟩

/-- The first smaller block gives the same short left interval. -/
theorem first_reply_lt (h : β < γ) (hr : r < ω ^ β) : r < ω ^ γ := by
  exact hr.trans ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h)

/-- The second smaller block still lies inside the original large block. -/
theorem second_reply_lt (h : β < γ) (hr : r < ω ^ β) : ω ^ β + r < ω ^ γ := by
  simpa only [mul_one] using
    Ordinal.opow_mul_add_lt_opow (v := (1 : Ordinal.{u})) Ordinal.one_lt_omega0 hr h

/-- The strict right tail of a nontrivial power of omega is the same power. -/
theorem strict_tail (hγ : γ ≠ 0) (hx : x < ω ^ γ) :
    ω ^ γ - (x + 1) = ω ^ γ := by
  have hlim := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hγ
  have hsucc : x + 1 < ω ^ γ := by
    have hone := hlim.succ_lt hx
    simpa only [Order.succ_eq_add_one] using hone
  have habsorb := Ordinal.add_omega0_opow hsucc
  exact Ordinal.sub_eq_of_add_eq habsorb

/-- The cut after either allowed reply stays in the original large block. -/
theorem reply_bounds (h : β < γ) (r : Ordinal.{u}) (hr : r < ω ^ β)
    (priorSmallBlock : Bool) :
    (if priorSmallBlock then ω ^ β + r else r) < ω ^ γ := by
  cases priorSmallBlock
  · exact first_reply_lt h hr
  · exact second_reply_lt h hr

/-- A bounded reply with either prescribed left shape has the full strict right tail. -/
theorem padded_reply (h : β < γ) (r : Ordinal.{u}) (hr : r < ω ^ β)
    (priorSmallBlock : Bool) :
    let y := if priorSmallBlock then ω ^ β + r else r
    y < ω ^ γ ∧ ω ^ γ - (y + 1) = ω ^ γ := by
  dsimp only
  have hy := reply_bounds h r hr priorSmallBlock
  exact ⟨hy, strict_tail (ne_of_gt ((show (0 : Ordinal.{u}) ≤ β from zero_le).trans_lt h)) hy⟩

/-- The right cut is an actual order isomorphism, not only an ordinal identity. -/
noncomputable def strictTailOrderIso (hγ : γ ≠ 0) (hx : x < ω ^ γ) :
    Set.Iio (ω ^ γ) ≃o Set.Ioo x (ω ^ γ) := by
  let a := x + 1
  have htail : ω ^ γ - a = ω ^ γ := strict_tail hγ hx
  have ha : x < a := by
    change x < x + 1
    rw [← Order.succ_eq_add_one]
    exact Order.lt_succ x
  let toTail (y : Set.Iio (ω ^ γ)) : Set.Ioo x (ω ^ γ) :=
    ⟨a + y.val, ha.trans_le le_self_add, Ordinal.lt_sub.1 (by rw [htail]; exact y.property)⟩
  have hstart (z : Set.Ioo x (ω ^ γ)) : a ≤ z.val :=
    Order.add_one_le_of_lt z.property.1
  let fromTail (z : Set.Ioo x (ω ^ γ)) : Set.Iio (ω ^ γ) :=
    ⟨z.val - a, by
      have hz : z.val - a < ω ^ γ - a := Ordinal.lt_sub.2 (by
        rw [Ordinal.add_sub_cancel_of_le (hstart z)]
        exact z.property.2)
      exact hz.trans_le htail.le⟩
  refine ⟨⟨toTail, fromTail, ?_, ?_⟩, ?_⟩
  · intro y
    apply Subtype.ext
    exact Ordinal.add_sub_cancel a y.val
  · intro z
    apply Subtype.ext
    exact Ordinal.add_sub_cancel_of_le (hstart z)
  · intro y z
    change (a + y.val ≤ a + z.val) ↔ y.val ≤ z.val
    exact add_le_add_iff_left a

/-- All finitely many submoves for rank β fit below the preceding rank α. -/
theorem batch_rank_lt (h : β < γ) (n : ℕ) : ω * β + (n : Ordinal.{u}) < ω * γ := by
  calc
    ω * β + (n : Ordinal.{u}) < ω * β + ω :=
      (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 n)
    _ = ω * Order.succ β := (Ordinal.mul_succ _ _).symm
    _ ≤ ω * γ :=
      (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone (Order.succ_le_of_lt h)

/-- Enumerating the finite offsets backwards strictly decreases the submove ranks. -/
theorem batch_rank_strictMono (β : Ordinal.{u}) :
    StrictMono (fun n : ℕ => ω * β + (n : Ordinal.{u})) := by
  intro m n h
  exact (add_lt_add_iff_left _).2 (by exact_mod_cast h)

end AFPadding

#print axioms AFPadding.reblock
#print axioms AFPadding.offset_split
#print axioms AFPadding.padded_reply
#print axioms AFPadding.strictTailOrderIso
#print axioms AFPadding.batch_rank_lt
#print axioms AFPadding.batch_rank_strictMono
