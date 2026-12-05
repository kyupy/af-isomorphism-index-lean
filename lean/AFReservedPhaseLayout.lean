import AFReserveJumpHierarchy
import Mathlib.Computability.Partrec

/-!
Computable layouts for finitely many consecutive phases over each point of
a coded order. The base is separate; the terminal is a fresh top; infinitely
many numeric names remain reserved. This does not construct or recode tapes.
-/

namespace AFReservedPhaseLayout

open AFReserveJumpHierarchy

def tag (x : ℕ) : ℕ := (Nat.unpair x).1
def row (x : ℕ) : ℕ := (Nat.unpair x).2
def stage (j a : ℕ) : ℕ := Nat.pair j a

def base : ℕ := stage 0 0
def phase0 (a : ℕ) : ℕ := stage 1 a
def phase1 (a : ℕ) : ℕ := stage 2 a

theorem tag_stage (j a : ℕ) : tag (stage j a) = j := by
  simp [tag, stage, Nat.unpair_pair]

theorem row_stage (j a : ℕ) : row (stage j a) = a := by
  simp [row, stage, Nat.unpair_pair]

theorem tag_row_injective {x y : ℕ} (ht : tag x = tag y) (hr : row x = row y) : x = y := by
  have h := congrArg₂ Nat.pair ht hr
  simpa [tag, row] using h

theorem stage_primrec (j : ℕ) : Primrec (stage j) :=
  Primrec₂.natPair.comp (Primrec.const j) Primrec.id

theorem phase0_primrec : Primrec phase0 := stage_primrec 1
theorem phase1_primrec : Primrec phase1 := stage_primrec 2

/-- With m phases, tags 1 through m occur above the distinct base. -/
def phases (S : OrderCode) (m : ℕ) : OrderCode where
  accepts x :=
    cond (decide (tag x = 0)) (decide (row x = 0))
      (decide (tag x ≤ m) && S.accepts (row x))
  before x y :=
    cond (decide (tag x = 0)) (!(decide (tag y = 0)))
      (cond (decide (tag y = 0)) false
        (S.before (row x) (row y) ||
          (decide (row x = row y) && decide (tag x < tag y))))

theorem accepts_base (S : OrderCode) (m : ℕ) : (phases S m).accepts base = true := by
  simp [phases, base, tag_stage, row_stage]

theorem accepts_stage (S : OrderCode) (m : ℕ) {j a : ℕ} (hj : 0 < j) (hm : j ≤ m) :
    (phases S m).accepts (stage j a) = S.accepts a := by
  simp [phases, tag_stage, row_stage, Nat.ne_of_gt hj, hm]

private theorem source_accepted {S : OrderCode} {m x : ℕ}
    (hx : (phases S m).accepts x = true) (ht : tag x ≠ 0) : S.accepts (row x) = true := by
  exact (Bool.and_eq_true_iff.mp
    (show (decide (tag x ≤ m) && S.accepts (row x)) = true from by
      simpa [phases, ht] using hx)).2

private theorem eq_base {S : OrderCode} {m x : ℕ}
    (hx : (phases S m).accepts x = true) (ht : tag x = 0) : x = base := by
  have hrow : row x = 0 := by simpa [phases, ht] using hx
  apply tag_row_injective
  · simpa [base, tag_stage] using ht
  · simpa [base, row_stage] using hrow

theorem isLeast_base (S : OrderCode) (m : ℕ) : (phases S m).IsLeast base := by
  refine ⟨accepts_base S m, ?_⟩
  intro x hx hne
  have ht : tag x ≠ 0 := fun he => hne (eq_base hx he)
  exact ⟨accepts_base S m, hx, by simp [phases, base, tag_stage, ht]⟩

private def Lex {α β : Type} (r : α → α → Prop) (s : β → β → Prop)
    (a b : α × β) : Prop :=
  r a.1 b.1 ∨ (a.1 = b.1 ∧ s a.2 b.2)

private theorem lex_wf {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellFounded r) (hs : WellFounded s) : WellFounded (Lex r s) := by
  refine ⟨?_⟩
  rintro ⟨a,b⟩
  refine hr.induction (C := fun a => ∀ b, Acc (Lex r s) (a,b)) a ?_ b
  intro x ihx y
  refine hs.induction (C := fun y => Acc (Lex r s) (x,y)) y ?_
  intro z ihz
  apply Acc.intro
  rintro ⟨u,v⟩ h
  rcases h with h | ⟨h, h'⟩
  · exact ihx u h v
  · change u = x at h
    subst u
    exact ihz v h'

private theorem pulled_wf {α : Type} {r : α → α → Prop} {s : ℕ → ℕ → Prop}
    (h : WellFounded r) (f : ℕ → α) (hf : ∀ a b, s a b → r (f a) (f b)) :
    WellFounded s := by
  have aux : ∀ y : α, ∀ x : ℕ, f x = y → Acc s x := by
    intro t
    refine h.induction (C := fun y => ∀ x : ℕ, f x = y → Acc s x) t ?_
    intro y ih x he
    apply Acc.intro
    intro a ha
    exact ih (f a) (he ▸ hf a x ha) a rfl
  exact ⟨fun x => aux (f x) x rfl⟩

private theorem lex_irrefl {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (hr : ∀ a, ¬ r a a) (hs : ∀ b, ¬ s b b) (x : α × β) : ¬ Lex r s x x := by
  rintro (h | ⟨_,h⟩)
  · exact hr _ h
  · exact hs _ h

private theorem lex_trans {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (hr : ∀ {a b c}, r a b → r b c → r a c)
    (hs : ∀ {a b c}, s a b → s b c → s a c)
    {a b c : α × β} : Lex r s a b → Lex r s b c → Lex r s a c := by
  rintro (h | ⟨h,h'⟩) (j | ⟨j,j'⟩)
  · exact Or.inl (hr h j)
  · exact Or.inl (j ▸ h)
  · exact Or.inl (h.symm ▸ j)
  · exact Or.inr ⟨h.trans j, hs h' j'⟩

private def level (x : ℕ) : ℕ := if tag x = 0 then 0 else 1
private def key (x : ℕ) : ℕ × (ℕ × ℕ) := (level x,row x,tag x)
private def RelKey (S : OrderCode) :=
  Lex (fun a b : ℕ => a < b) (Lex S.Rel (fun a b : ℕ => a < b))

private theorem rel_iff_key {S : OrderCode} {m x y : ℕ} (hirr : ∀ a, ¬ S.Rel a a)
    (hx : (phases S m).accepts x = true) (hy : (phases S m).accepts y = true) :
    (phases S m).Rel x y ↔ RelKey S (key x) (key y) := by
  have he : (phases S m).Rel x y ↔ (phases S m).before x y = true := by
    simp [OrderCode.Rel, hx, hy]
  rw [he]
  by_cases hx0 : tag x = 0
  · by_cases hy0 : tag y = 0
    · have hrx : row x = 0 := by simpa [phases, hx0] using hx
      have hry : row y = 0 := by simpa [phases, hy0] using hy
      simp [phases, hx0, hy0, RelKey, key, level, Lex, hrx, hry, hirr]
    · simp [phases, hx0, hy0, RelKey, key, level, Lex]
  · by_cases hy0 : tag y = 0
    · simp [phases, hx0, hy0, RelKey, key, level, Lex]
    · have hxa := source_accepted hx hx0
      have hya := source_accepted hy hy0
      simp [OrderCode.Rel, phases, hx0, hy0, RelKey, key, level, Lex, hxa, hya]

theorem phase_wellFounded (S : OrderCode) (m : ℕ) (hS : WellFounded S.Rel) :
    WellFounded (phases S m).Rel := by
  have hw : WellFounded (RelKey S) := lex_wf Nat.lt_wfRel.wf (lex_wf hS Nat.lt_wfRel.wf)
  have hirr (a : ℕ) : ¬ S.Rel a a := by
    refine hS.induction (C := fun x => ¬ S.Rel x x) a ?_
    intro x ih hx
    exact ih x hx hx
  exact pulled_wf hw key (fun x y h => (rel_iff_key hirr h.1 h.2.1).mp h)

theorem phase_strictLinear (S : OrderCode) (m : ℕ) (hS : S.StrictLinear) :
    (phases S m).StrictLinear := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h
    have hk := (rel_iff_key hS.irrefl h.1 h.1).mp h
    exact lex_irrefl (fun _ => Nat.lt_irrefl _)
      (lex_irrefl hS.irrefl (fun _ => Nat.lt_irrefl _)) (key x) hk
  · intro x y z hxy hyz
    apply (rel_iff_key hS.irrefl hxy.1 hyz.2.1).mpr
    exact lex_trans (r := fun a b : ℕ => a < b) (s := Lex S.Rel (fun a b : ℕ => a < b))
      (fun h j => Nat.lt_trans h j)
      (fun h j => lex_trans (r := S.Rel) (s := fun a b : ℕ => a < b)
        (fun h' j' => hS.trans h' j') (fun h' j' => Nat.lt_trans h' j') h j)
      ((rel_iff_key hS.irrefl hxy.1 hxy.2.1).mp hxy) ((rel_iff_key hS.irrefl hyz.1 hyz.2.1).mp hyz)
  · intro x y hx hy hne
    rw [rel_iff_key hS.irrefl hx hy, rel_iff_key hS.irrefl hy hx]
    by_cases hx0 : tag x = 0
    · by_cases hy0 : tag y = 0
      · exact (hne ((eq_base hx hx0).trans (eq_base hy hy0).symm)).elim
      · exact Or.inl (Or.inl (by simp [key, level, hx0, hy0]))
    · by_cases hy0 : tag y = 0
      · exact Or.inr (Or.inl (by simp [key, level, hx0, hy0]))
      · have hk : (key x).1 = (key y).1 := by simp [key, level, hx0, hy0]
        by_cases hr : row x = row y
        · have ht : tag x ≠ tag y := fun h => hne (tag_row_injective h hr)
          rcases lt_or_gt_of_ne ht with h | h
          · exact Or.inl (Or.inr ⟨hk, Or.inr ⟨hr,h⟩⟩)
          · exact Or.inr (Or.inr ⟨hk.symm, Or.inr ⟨hr.symm,h⟩⟩)
        · obtain h | h := hS.total (source_accepted hx hx0) (source_accepted hy hy0) hr
          · exact Or.inl (Or.inr ⟨hk, Or.inl h⟩)
          · exact Or.inr (Or.inr ⟨hk.symm, Or.inl h⟩)

private theorem tag_primrec : Primrec tag := Primrec.fst.comp Primrec.unpair
private theorem row_primrec : Primrec row := Primrec.snd.comp Primrec.unpair

theorem accepts_computable (S : OrderCode) (m : ℕ) (hS : Computable S.accepts) :
    Computable (phases S m).accepts := by
  have htag := (Primrec.eq.comp tag_primrec (Primrec.const 0)).decide.to_comp
  have hrow := (Primrec.eq.comp row_primrec (Primrec.const 0)).decide.to_comp
  have hm := (Primrec.nat_le.comp tag_primrec (Primrec.const m)).decide.to_comp
  exact htag.cond hrow (Primrec.and.to_comp.comp hm (hS.comp row_primrec.to_comp))

theorem before_computable (S : OrderCode) (m : ℕ) (hS : Computable₂ S.before) :
    Computable₂ (phases S m).before := by
  have tx := tag_primrec.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have ty := tag_primrec.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have rx := row_primrec.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have ry := row_primrec.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hx := (Primrec.eq.comp tx (Primrec.const 0)).decide.to_comp
  have hy := (Primrec.eq.comp ty (Primrec.const 0)).decide.to_comp
  have hn := (Primrec.not.comp (Primrec.eq.comp ty (Primrec.const 0)).decide).to_comp
  have he := (Primrec.eq.comp rx ry).decide.to_comp
  have hl := (Primrec.nat_lt.comp tx ty).decide.to_comp
  have hs := hS.comp rx.to_comp ry.to_comp
  exact hx.cond hn (hy.cond (Computable.const false)
    (Primrec.or.to_comp.comp hs (Primrec.and.to_comp.comp he hl)))

def reservedName (m a : ℕ) : ℕ := stage (m+1) a

theorem reservedName_primrec (m : ℕ) : Primrec (reservedName m) := stage_primrec (m+1)

def reserve (S : OrderCode) (m : ℕ) : Reserve (phases S m) where
  label := reservedName m
  injective := fun a b h => by
    have h' := congrArg row h
    simpa [reservedName, row_stage] using h'
  fresh n := by simp [phases, reservedName, tag_stage]

def terminal (m : ℕ) : ℕ := reservedName m 0

def layout (S : OrderCode) (m : ℕ) : OrderCode := (phases S m).snoc (terminal m)

def remainingReserve (S : OrderCode) (m : ℕ) : Reserve (layout S m) :=
  (reserve S m).next

theorem remainingReserve_primrec (S : OrderCode) (m : ℕ) :
    Primrec (remainingReserve S m).label :=
  (reservedName_primrec m).comp Primrec.succ

theorem layout_isLeast (S : OrderCode) (m : ℕ) : (layout S m).IsLeast base :=
  (phases S m).snoc_isLeast ((reserve S m).fresh 0) (isLeast_base S m)

theorem layout_strictLinear (S : OrderCode) (m : ℕ) (h : S.StrictLinear) :
    (layout S m).StrictLinear :=
  (phases S m).snoc_strictLinear ((reserve S m).fresh 0) (phase_strictLinear S m h)

theorem layout_wellFounded (S : OrderCode) (m : ℕ) (h : WellFounded S.Rel) :
    WellFounded (layout S m).Rel :=
  (phases S m).snoc_wellFounded ((reserve S m).fresh 0) (phase_wellFounded S m h)

private theorem eqTest (a : ℕ) : Computable (fun x : ℕ => decide (x = a)) :=
  (Primrec.eq.comp Primrec.id (Primrec.const a)).decide.to_comp

theorem layout_accepts_computable (S : OrderCode) (m : ℕ) (hS : Computable S.accepts) :
    Computable (layout S m).accepts := by
  have h := (eqTest (terminal m)).cond (Computable.const true) (accepts_computable S m hS)
  apply h.of_eq
  intro x
  by_cases hx : x = terminal m <;> simp [layout, OrderCode.snoc, hx]

theorem layout_before_computable (S : OrderCode) (m : ℕ)
    (hA : Computable S.accepts) (hB : Computable₂ S.before) :
    Computable₂ (layout S m).before := by
  have hl := (eqTest (terminal m)).comp (Computable.fst (α := ℕ) (β := ℕ))
  have hr := (eqTest (terminal m)).comp (Computable.snd (α := ℕ) (β := ℕ))
  have hA' := (accepts_computable S m hA).comp (Computable.fst (α := ℕ) (β := ℕ))
  have h := hl.cond (Computable.const false) (hr.cond hA' (before_computable S m hB))
  apply h.of_eq
  intro p
  by_cases hp : p.1 = terminal m <;> by_cases hq : p.2 = terminal m <;>
    simp [layout, OrderCode.snoc, hp, hq]

theorem stage_ne_terminal {m j a : ℕ} (hj : j ≤ m) : stage j a ≠ terminal m := by
  intro h
  have he : j = m+1 := by simpa [terminal, reservedName, tag_stage] using congrArg tag h
  omega

theorem stage_ne_base {j a : ℕ} (hj : 0 < j) : stage j a ≠ base := by
  intro h
  have he : j = 0 := by simpa [base, tag_stage] using congrArg tag h
  omega

theorem layout_accepts_stage (S : OrderCode) {m j a : ℕ} (hj : 0 < j) (hm : j ≤ m) :
    (layout S m).accepts (stage j a) = S.accepts a := by
  simp [layout, OrderCode.snoc, stage_ne_terminal hm, accepts_stage S m hj hm]

theorem phase0_valid (S : OrderCode) {a : ℕ} (ha : S.accepts a = true) :
    (layout S 2).accepts (phase0 a) = true ∧ phase0 a ≠ base :=
  ⟨(layout_accepts_stage S (m := 2) (j := 1) (by decide) (by decide)).trans ha,
    stage_ne_base (by decide)⟩

theorem phase1_valid (S : OrderCode) {a : ℕ} (ha : S.accepts a = true) :
    (layout S 2).accepts (phase1 a) = true ∧ phase1 a ≠ base :=
  ⟨(layout_accepts_stage S (m := 2) (j := 2) (by decide) (by decide)).trans ha,
    stage_ne_base (by decide)⟩

theorem own_before (S : OrderCode) (a : ℕ) :
    (layout S 2).before (phase0 a) (phase1 a) = true := by
  simp [layout, OrderCode.snoc, phase0, phase1, phases, tag_stage, row_stage,
    stage_ne_terminal (by decide : 1 ≤ 2), stage_ne_terminal (by decide : 2 ≤ 2)]

theorem earlier_before (S : OrderCode) {a b : ℕ} (h : S.Rel a b) :
    (layout S 2).before (phase1 a) (phase0 b) = true := by
  simp [layout, OrderCode.snoc, phase0, phase1, phases, tag_stage, row_stage,
    stage_ne_terminal (by decide : 1 ≤ 2), stage_ne_terminal (by decide : 2 ≤ 2), h.2.2]

theorem terminal_valid (S : OrderCode) (m : ℕ) :
    (layout S m).accepts (terminal m) = true ∧ terminal m ≠ base := by
  exact ⟨by simp [layout, OrderCode.snoc], stage_ne_base (j := m+1) (a := 0) (Nat.succ_pos m)⟩

theorem phase1_before_terminal (S : OrderCode) {a : ℕ} (ha : S.accepts a = true) :
    (layout S 2).before (phase1 a) (terminal 2) = true := by
  simp [layout, OrderCode.snoc, phases, phase1, tag_stage, row_stage,
    stage_ne_terminal (by decide : 2 ≤ 2), ha]

/-- The tied bit coordinate is unchanged by address lifting. -/
def address (j q : ℕ) : ℕ := Nat.pair (stage j (Nat.unpair q).1) (Nat.unpair q).2

theorem address_primrec (j : ℕ) : Primrec (address j) :=
  Primrec₂.natPair.comp ((stage_primrec j).comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)

theorem address_pair (j a v : ℕ) : address j (Nat.pair a v) = Nat.pair (stage j a) v := by
  simp [address, Nat.unpair_pair]

end AFReservedPhaseLayout

#print axioms AFReservedPhaseLayout.layout_strictLinear
#print axioms AFReservedPhaseLayout.layout_wellFounded
#print axioms AFReservedPhaseLayout.layout_accepts_computable
#print axioms AFReservedPhaseLayout.layout_before_computable
#print axioms AFReservedPhaseLayout.own_before
#print axioms AFReservedPhaseLayout.earlier_before
#print axioms AFReservedPhaseLayout.phase1_before_terminal
