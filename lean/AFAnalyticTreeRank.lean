import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Data.List.Pairwise

/-! The pure rank inequality in lightface analytic boundedness: a map
preserving one-step descent from finite histories of a well-order
into a well-founded relation must land the root at rank at least that
well-order's type. In particular its target Kleene–Brouwer order is
a strict upper bound. No recursion-theoretic premise is formalized here. -/
namespace AFAnalyticTreeRank

open scoped Ordinal

universe u

/-- Store finite descending words backwards; the latest (smallest) entry
is at the head, so adding a new smaller entry is cons. -/
abbrev History (α : Type u) [LT α] := {s : List α // s.Pairwise (· < ·)}

def empty {α : Type u} [LT α] : History α := ⟨[], List.Pairwise.nil⟩

def singleton {α : Type u} [LT α] (a : α) : History α :=
  ⟨[a], List.pairwise_singleton _ _⟩

/-- In the forward-word view this is precisely immediate extension. -/
def Child {α : Type u} [LT α] (t s : History α) : Prop :=
  ∃ a, t.val = a :: s.val

private theorem prepend_pairwise {α : Type u} [Preorder α]
    {a b : α} {l : List α} (hab : a < b) (hl : (b :: l).Pairwise (· < ·)) :
    (a :: b :: l).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, hl⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hab
  · exact hab.trans ((List.pairwise_cons.mp hl).1 c hc)

section Bound

variable {α β : Type u} [LinearOrder α] [WellFoundedLT α]
variable {r : β → β → Prop} [WellFounded r]

/-- Every nonempty history already carries the ordinal rank of its last
entry in the original well-order. -/
theorem predecessor_type_le {f : History α → β}
    (step : ∀ ⦃t s⦄, Child t s → r (f t) (f s))
    (a : α) (l : List α) (hl : (a :: l).Pairwise (· < ·)) :
    Ordinal.typein ((· < ·) : α → α → Prop) a ≤ WellFounded.rank r (f ⟨a :: l, hl⟩) := by
  induction a using WellFounded.induction (r := ((· < ·) : α → α → Prop))
      wellFounded_lt generalizing l with
  | h a ih =>
    by_contra h
    let s : History α := ⟨a :: l, hl⟩
    let k := WellFounded.rank r (f s)
    have hlt : k < Ordinal.typein ((· < ·) : α → α → Prop) a := lt_of_not_ge h
    have htype : k < typeLT α :=
      hlt.trans (Ordinal.typein_lt_type ((· < ·) : α → α → Prop) a)
    obtain ⟨b,hb⟩ := Ordinal.typein_surj ((· < ·) : α → α → Prop) htype
    have hba : b < a := (Ordinal.typein_lt_typein (· < ·)).mp (hb.trans_lt hlt)
    let t : History α := ⟨b :: a :: l, prepend_pairwise hba hl⟩
    have hstep : r (f t) (f s) := step ⟨b,rfl⟩
    have hrec : k ≤ WellFounded.rank r (f t) := hb.ge.trans (ih b hba _ _)
    exact (hrec.trans_lt (WellFounded.rank_lt_of_rel hstep)).false

/-- A child-preserving tree map bounds the whole source well-order by its
target root rank. Injectivity of the tree map is not needed. -/
theorem typeLT_le_root_rank (f : History α → β)
    (step : ∀ ⦃t s⦄, Child t s → r (f t) (f s)) :
    typeLT α ≤ WellFounded.rank r (f empty) := by
  by_contra h
  let k := WellFounded.rank r (f empty)
  have hlt : k < typeLT α := lt_of_not_ge h
  obtain ⟨a,ha⟩ := Ordinal.typein_surj ((· < ·) : α → α → Prop) hlt
  have hle : k ≤ WellFounded.rank r (f (singleton a)) :=
    ha.ge.trans (predecessor_type_le step a [] _)
  have hs : r (f (singleton a)) (f empty) := step ⟨a,rfl⟩
  exact (hle.trans_lt (WellFounded.rank_lt_of_rel hs)).false

end Bound

/-- Apply the bound with the target's Kleene–Brouwer well-order (or any
other well-order strictly decreasing along child steps). Its order type
strictly exceeds the source order type, even when the source is empty. -/
theorem typeLT_lt_target_of_descent_map {α β : Type u}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    (f : History α → β) (step : ∀ ⦃t s⦄, Child t s → f t < f s) :
    typeLT α < typeLT β := by
  have hb := typeLT_le_root_rank (r := ((· < ·) : β → β → Prop)) f step
  rw [WellFounded.rank_eq_typein] at hb
  exact hb.trans_lt (Ordinal.typein_lt_type ((· < ·) : β → β → Prop) (f empty))

/-- Any relation-preserving map between well-founded relations is rank
nondecreasing. For a tree ordered by child steps, the identity map into
its KB order gives the second inequality in the classical proof. -/
theorem rank_le_of_simulation {α β : Type u} {r : α → α → Prop}
    {s : β → β → Prop} [hr : WellFounded r] [WellFounded s]
    (f : α → β) (step : ∀ ⦃a b⦄, r a b → s (f a) (f b)) (a : α) :
    WellFounded.rank r a ≤ WellFounded.rank s (f a) := by
  induction a using hr.induction with
  | h a ih =>
    rw [WellFounded.rank_eq r]
    refine Ordinal.iSup_le ?_
    intro b
    exact Order.succ_le_of_lt ((ih b.val b.property).trans_lt <|
      WellFounded.rank_lt_of_rel (step b.property))

section HistoryRank

variable {α : Type u} [LinearOrder α]

/-- The latest element of a nonempty history, with a fresh top for the root. -/
def headOrTop (s : History α) : WithTop α :=
  match s.val with
  | [] => ⊤
  | a :: _ => a

theorem headOrTop_lt {t s : History α} (h : Child t s) :
    headOrTop t < headOrTop s := by
  obtain ⟨a,ha⟩ := h
  rcases t with ⟨t,ht⟩
  rcases s with ⟨l,hl⟩
  change t = a :: l at ha
  subst t
  cases l with
  | nil => exact WithTop.coe_lt_top a
  | cons b l => exact WithTop.coe_lt_coe.2 ((List.pairwise_cons.mp ht).1 b (by simp))

variable [WellFoundedLT α]

/-- The tree of finite descending histories is well-founded under child
steps. The explicit well-order into which it maps only remembers the head. -/
theorem historyChild_wf : WellFounded (@Child α _) :=
  ((wellFounded_lt : WellFounded ((· < ·) : WithTop α → WithTop α → Prop)).onFun
    (f := headOrTop)).mono (fun _ _ h => headOrTop_lt h)

/-- Exact root-rank identity for the canonical descending-history tree. -/
theorem root_rank_eq_typeLT :
    letI := historyChild_wf (α := α)
    WellFounded.rank (@Child α _) empty = typeLT α := by
  let _ := historyChild_wf (α := α)
  apply le_antisymm
  · have h := rank_le_of_simulation (r := @Child α _)
      (s := ((· < ·) : WithTop α → WithTop α → Prop))
      headOrTop (fun {_ _} h => headOrTop_lt h) (empty (α := α))
    have hlt : WellFounded.rank ((· < ·) : WithTop α → WithTop α → Prop)
        (headOrTop (empty (α := α))) < Order.succ (typeLT α) := by
      rw [WellFounded.rank_eq_typein, Order.succ_eq_add_one, ← Ordinal.type_lt_withTop]
      exact Ordinal.typein_lt_type _ _
    exact Order.lt_succ_iff.mp (h.trans_lt hlt)
  · exact typeLT_le_root_rank (r := @Child α _) id (fun {_ _} h => h)

end HistoryRank

end AFAnalyticTreeRank

#print axioms AFAnalyticTreeRank.predecessor_type_le
#print axioms AFAnalyticTreeRank.typeLT_le_root_rank
#print axioms AFAnalyticTreeRank.typeLT_lt_target_of_descent_map
#print axioms AFAnalyticTreeRank.rank_le_of_simulation
#print axioms AFAnalyticTreeRank.root_rank_eq_typeLT
