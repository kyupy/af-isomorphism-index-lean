import AFReservedHierarchyClosure
import AFDecisionTableAuth
import Mathlib.Order.WellFounded

/-!
# Countable named descriptions of the checked reserved-hierarchy class

An index contains three ordinary program indices, the pinned least row,
the selected row, and one relative program index. Countability does not
count or assume a coding of the hierarchy or of any total tape.
-/

namespace AFReservedHierarchyIndexed

open AFReserveJumpHierarchy AFReservedHierarchyClosure AFKBQueryComputability

structure Index where
  domain : Nat
  before : Nat
  reserve : Nat
  base : Nat
  selected : Nat
  reader : Nat

def pack (i : Index) : Nat :=
  Nat.pair i.domain (Nat.pair i.before (Nat.pair i.reserve
    (Nat.pair i.base (Nat.pair i.selected i.reader))))

def unpack (n : Nat) : Index :=
  let a := n.unpair
  let b := a.2.unpair
  let c := b.2.unpair
  let d := c.2.unpair
  let e := d.2.unpair
  ⟨a.1, b.1, c.1, d.1, e.1, e.2⟩

@[simp] theorem unpack_pack (i : Index) : unpack (pack i) = i := by
  cases i
  simp only [unpack, pack, Nat.unpair_pair]

def bit (b : Bool) : Nat := if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> simp [bit]

/-- An actual witness is pinned by natural indices for its ordinary and relative programs. -/
structure Pinned {f : Tape} (i : Index) (w : Witness f) : Prop where
  domain : ∀ n, bit (w.order.accepts n) ∈ AFDecisionTableAuth.semantics i.domain n
  before : ∀ a b, bit (w.order.before a b) ∈
    AFDecisionTableAuth.semantics i.before (Nat.pair a b)
  reserve : ∀ n, w.reserve.label n ∈ AFDecisionTableAuth.semantics i.reserve n
  base : w.base = i.base
  selected : w.selected = i.selected
  reader : ∀ n, f n ∈ AFRelativeJump.interpret (asOracle (w.rows w.selected)) (Nat.pair i.reader n)

private theorem ordinary_index (g : Nat → Nat) (hg : Computable g) :
    ∃ i, ∀ n, g n ∈ AFDecisionTableAuth.semantics i n := by
  have hNat : Nat.Partrec (fun n => Part.some (g n)) := Partrec.nat_iff.mp hg
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hNat
  refine ⟨Encodable.encode c, fun n => ?_⟩
  simp [AFDecisionTableAuth.semantics, AFDecisionTableAuth.decode, Denumerable.ofNat_encode, hc]

theorem witness_has_index {f : Tape} (w : Witness f) : ∃ i, Pinned i w := by
  have hBit : Computable bit := (Primrec.dom_bool bit).to_comp
  obtain ⟨d, hd⟩ := ordinary_index (fun n => bit (w.order.accepts n))
    (hBit.comp w.effective.accepts)
  obtain ⟨b, hb⟩ := ordinary_index
    (fun n => bit (w.order.before n.unpair.1 n.unpair.2))
    (hBit.comp (w.effective.before.comp Primrec.unpair.to_comp))
  obtain ⟨r, hr⟩ := ordinary_index w.reserve.label w.effectiveReserve
  have hRead : Nat.RecursiveIn {asOracle (w.rows w.selected)} (asOracle f) :=
    RecursiveIn.iff_nat.mp w.reads.recursiveIn
  obtain ⟨c, hc⟩ := (AFRelativeJump.exists_code (asOracle (w.rows w.selected)) (asOracle f)).1 hRead
  refine ⟨⟨d, b, r, w.base, w.selected, AFRelativeJump.index c⟩,
    ⟨hd, ?_, hr, rfl, rfl, ?_⟩⟩
  · intro x y
    simpa only [Nat.unpair_pair] using hb (Nat.pair x y)
  · intro n
    simp [AFRelativeJump.interpret_code, hc, asOracle]

private theorem order_ext (P Q : OrderCode)
    (hA : P.accepts = Q.accepts) (hB : P.before = Q.before) : P = Q := by
  cases P
  cases Q
  cases hA
  cases hB
  rfl

theorem pinned_order_eq {f g : Tape} {i : Index} {w : Witness f} {v : Witness g}
    (hw : Pinned i w) (hv : Pinned i v) : w.order = v.order := by
  apply order_ext
  · funext n
    exact bit_injective (Part.mem_unique (hw.domain n) (hv.domain n))
  · funext a b
    exact bit_injective (Part.mem_unique (hw.before a b) (hv.before a b))

/-- Both hierarchies have literally the same rows on accepted names, with
no claim that their unused padding rows agree. -/
theorem hierarchy_eq_on_domain (P : OrderCode) (J : Tape → Tape) (base : Nat)
    (hWF : WellFounded P.Rel) {H K : Rows}
    (hH : Hierarchy P J base H) (hK : Hierarchy P J base K) :
    ∀ a, P.accepts a = true → H a = K a := by
  intro a
  refine hWF.induction (C := fun a => P.accepts a = true → H a = K a) a ?_
  intro x ih hx
  by_cases hb : x = base
  · subst x
    exact hH.zero.trans hK.zero.symm
  · rw [hH.step x hx hb, hK.step x hx hb]
    apply congrArg J
    funext q
    unfold priorJoin
    by_cases hp : P.accepts q.unpair.1 = true ∧ P.before q.unpair.1 x = true
    · simp only [ite_eq_left hp]
      exact congrFun (ih q.unpair.1 ⟨hp.1, hx, hp.2⟩ hp.1) q.unpair.2
    · simp only [ite_eq_right hp]

theorem pinned_selected_eq {f g : Tape} {i : Index} {w : Witness f} {v : Witness g}
    (hw : Pinned i w) (hv : Pinned i v) : w.rows w.selected = v.rows v.selected := by
  have ho := pinned_order_eq hw hv
  have hb := hw.base.trans hv.base.symm
  have hs := hw.selected.trans hv.selected.symm
  have hV : Hierarchy w.order AFRelativeJump.jump w.base v.rows := by
    rw [ho, hb]
    exact v.hierarchy
  rw [← hs]
  exact hierarchy_eq_on_domain w.order AFRelativeJump.jump w.base
    w.wellFounded w.hierarchy hV w.selected w.selected_accepted

/-- Output uniqueness uses the very same interpreted relative program and row. -/
theorem pinned_unique {f g : Tape} {i : Index} {w : Witness f} {v : Witness g}
    (hw : Pinned i w) (hv : Pinned i v) : f = g := by
  have hr := pinned_selected_eq hw hv
  funext n
  have hm := hw.reader n
  rw [hr] at hm
  exact Part.mem_unique hm (hv.reader n)

def AtIndex (n : Nat) (f : Tape) : Prop := ∃ w : Witness f, Pinned (unpack n) w

theorem inClass_iff_exists_index (f : Tape) : InClass f ↔ ∃ n, AtIndex n f := by
  constructor
  · rintro ⟨w⟩
    obtain ⟨i, hi⟩ := witness_has_index w
    exact ⟨pack i, w, by simpa only [unpack_pack] using hi⟩
  · rintro ⟨_, w, _⟩
    exact ⟨w⟩

theorem index_unique : ∀ n f g, AtIndex n f → AtIndex n g → f = g := by
  rintro n f g ⟨w, hw⟩ ⟨v, hv⟩
  exact pinned_unique hw hv

/-- A primitive-recursive reindexing is a one-query oracle reduction. -/
theorem reindex_computable (z p : Tape) (hp : Primrec p) : ComputableIn {asOracle z} (z ∘ p) := by
  change RecursiveIn {asOracle z} (asOracle (z ∘ p))
  apply RecursiveIn.iff_nat.mpr
  have hz : Nat.RecursiveIn {asOracle z} (asOracle z) := .oracle _ (by simp)
  apply (hz.comp ((Primrec.nat_iff.mp hp).recursiveIn)).of_eq
  intro n
  change (Part.some (p n)).bind (asOracle z) = Part.some (z (p n))
  rw [Part.bind_some]

/-- Exact `AFAnalyticComplement.ReindexClosed` shape for the real class,
without importing that separate complement module. -/
theorem inClass_reindex : ∀ z p : Tape, Primrec p → InClass z → InClass (z ∘ p) := by
  rintro z p hp ⟨w⟩
  exact ⟨w.lower (reindex_computable z p hp)⟩

/-- In particular the track-zero projection used by the complement is closed. -/
theorem inClass_source (z : Tape) (hz : InClass z) :
    InClass (fun n => z (Nat.pair 0 n)) :=
  inClass_reindex z (Nat.pair 0) (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id) hz

/-- Canonical partial-program output, with zero only as padding for undefined inputs.
The total-output conditions below do not conflate this fallback with a certified zero. -/
noncomputable def output (program input : Nat) : Nat := by
  classical
  let x := AFDecisionTableAuth.semantics program input
  exact if h : x.Dom then x.get h else 0

theorem output_eq_of_mem {p n v : Nat} (h : v ∈ AFDecisionTableAuth.semantics p n) :
    output p n = v := by
  classical
  exact (dite_eq_left h.1).trans (Part.get_eq_of_mem h h.1)

private theorem output_mem {p n : Nat} (h : ∃ v, v ∈ AFDecisionTableAuth.semantics p n) :
    output p n ∈ AFDecisionTableAuth.semantics p n := by
  obtain ⟨v, hv⟩ := h
  rwa [output_eq_of_mem hv]

private theorem output_computable (p : Nat) (h : ∀ n, ∃ v, v ∈ AFDecisionTableAuth.semantics p n) :
    Computable (output p) :=
  (Nat.Partrec.Code.eval_part.comp (Computable.const (AFDecisionTableAuth.decode p))
    Computable.id).of_eq_tot (fun n => output_mem (h n))

noncomputable def orderOf (i : Index) : OrderCode where
  accepts n := output i.domain n == 1
  before a b := output i.before (Nat.pair a b) == 1

private theorem bit_decode (b : Bool) : (bit b == 1) = b := by
  cases b <;> rfl

private theorem bit_output {p n : Nat} {b : Bool}
    (h : bit b ∈ AFDecisionTableAuth.semantics p n) : (output p n == 1) = b := by
  rw [output_eq_of_mem h, bit_decode]

structure Good (i : Index) : Prop where
  domain_total : ∀ n, ∃ b : Bool, bit b ∈ AFDecisionTableAuth.semantics i.domain n
  before_total : ∀ a b, ∃ t : Bool, bit t ∈ AFDecisionTableAuth.semantics i.before (Nat.pair a b)
  reserve_total : ∀ n, ∃ v, v ∈ AFDecisionTableAuth.semantics i.reserve n
  reserve_injective : Function.Injective (output i.reserve)
  reserve_fresh : ∀ n, (orderOf i).accepts (output i.reserve n) = false
  linear : (orderOf i).StrictLinear
  least : (orderOf i).IsLeast i.base
  selected : (orderOf i).accepts i.selected = true

private theorem good_effectiveOrder {i : Index} (h : Good i) : EffectiveOrder (orderOf i) := by
  have hBit : Computable (fun n : Nat => n == 1) :=
    (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp
  have hd (n : Nat) : ∃ v, v ∈ AFDecisionTableAuth.semantics i.domain n := by
    obtain ⟨b, hb⟩ := h.domain_total n
    exact ⟨bit b, hb⟩
  have hb (n : Nat) : ∃ v, v ∈ AFDecisionTableAuth.semantics i.before n := by
    obtain ⟨b, hh⟩ := h.before_total n.unpair.1 n.unpair.2
    exact ⟨bit b, Nat.pair_unpair n ▸ hh⟩
  exact ⟨hBit.comp (output_computable i.domain hd), hBit.comp
    ((output_computable i.before hb).comp
      ((Primrec₂.natPair).comp Primrec.fst Primrec.snd).to_comp)⟩

private theorem orderOf_eq {f : Tape} {i : Index} {w : Witness f} (h : Pinned i w) :
    orderOf i = w.order := by
  apply order_ext
  · funext n
    exact bit_output (h.domain n)
  · funext a b
    exact bit_output (h.before a b)

private theorem good_of_pinned {f : Tape} {i : Index} {w : Witness f}
    (h : Pinned i w) : Good i := by
  have ho := orderOf_eq h
  have hr : output i.reserve = w.reserve.label :=
    funext fun n => output_eq_of_mem (h.reserve n)
  refine ⟨fun n => ⟨_, h.domain n⟩, fun a b => ⟨_, h.before a b⟩,
    fun n => ⟨_, h.reserve n⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]
    exact w.reserve.injective
  · rw [ho, hr]
    exact w.reserve.fresh
  · rw [ho]
    exact w.linear
  · rw [ho, ← h.base]
    exact w.hierarchy.least
  · rw [ho, ← h.selected]
    exact w.selected_accepted

/-- A true good order has a hierarchy by well-founded recursion. -/
private noncomputable def makeRows (P : OrderCode) (J : Tape → Tape) (base : Nat)
    (hw : WellFounded P.Rel) : Rows := by
  classical
  exact hw.fix (C := fun _ => Tape) fun a rec =>
    if a = base then fun _ => 0 else
      if P.accepts a = true then J
        (fun q => if h : P.Rel q.unpair.1 a then rec q.unpair.1 h q.unpair.2 else 0)
      else fun _ => 0

theorem makeRows_hierarchy (P : OrderCode) (J : Tape → Tape) (base : Nat)
    (hw : WellFounded P.Rel) (hb : P.IsLeast base) :
    Hierarchy P J base (makeRows P J base hw) := by
  classical
  refine ⟨hb, ?_, ?_⟩
  · unfold makeRows
    rw [WellFounded.fix_eq, ite_eq_left rfl]
  · intro a ha hne
    conv_lhs => rw [makeRows, WellFounded.fix_eq]
    rw [ite_eq_right hne, ite_eq_left ha]
    apply congrArg J
    funext q
    have hRel : P.Rel q.unpair.1 a ↔
        P.accepts q.unpair.1 = true ∧ P.before q.unpair.1 a = true := by
      simp [OrderCode.Rel, ha]
    by_cases h : P.Rel q.unpair.1 a
    · simp only [dite_eq_left h, priorJoin, ite_eq_left (hRel.mp h)]
      rfl
    · simp only [dite_eq_right h, priorJoin, ite_eq_right (mt hRel.mpr h)]

def Descends (i : Index) (d : Tape) : Prop :=
  ∀ n, (orderOf i).Rel (d n.succ) (d n)

theorem wellFounded_of_no_descending (i : Index) (h : ∀ d, ¬ Descends i d) :
    WellFounded (orderOf i).Rel :=
  wellFounded_iff_isEmpty_descending_chain.2 ⟨fun d => h d.val d.property⟩

theorem no_descending_of_wellFounded (i : Index) (h : WellFounded (orderOf i).Rel) :
    ∀ d, ¬ Descends i d := fun d hd =>
  (wellFounded_iff_isEmpty_descending_chain.1 h).false ⟨d, hd⟩

def rowsOf (H : Tape) : Rows := fun a n => H (Nat.pair a n)

def rowsTape (H : Rows) : Tape := fun n => H n.unpair.1 n.unpair.2

@[simp] theorem rowsOf_rowsTape (H : Rows) : rowsOf (rowsTape H) = H := by
  funext a q
  simp only [rowsOf, rowsTape, Nat.unpair_pair]

def ValidHierarchy (i : Index) (H : Tape) : Prop :=
  Hierarchy (orderOf i) AFRelativeJump.jump i.base (rowsOf H)

def Reads (i : Index) (H f : Tape) : Prop :=
  ∀ n, f n ∈ AFRelativeJump.interpret (asOracle (rowsOf H i.selected)) (Nat.pair i.reader n)

theorem good_hierarchy_exists (i : Index) (hg : Good i) (hd : ∀ d, ¬ Descends i d) :
    ∃ H, ValidHierarchy i H := by
  let hw := wellFounded_of_no_descending i hd
  refine ⟨rowsTape (makeRows (orderOf i) AFRelativeJump.jump i.base hw), ?_⟩
  simp only [ValidHierarchy, rowsOf_rowsTape]
  exact makeRows_hierarchy _ _ _ hw hg.least

theorem reads_unique (i : Index) (H f g : Tape) (hf : Reads i H f) (hg : Reads i H g) :
    f = g := funext fun n => Part.mem_unique (hf n) (hg n)

private theorem computableIn_of_reads (i : Index) (H f : Tape) (h : Reads i H f) :
    ComputableIn {asOracle (rowsOf H i.selected)} f := by
  cases hc : AFRelativeJump.decode i.reader with
  | none =>
    have hm := h 0
    simp [AFRelativeJump.interpret, Nat.unpair_pair, hc] at hm
  | some c =>
    have hm (n : Nat) : f n ∈ AFRelativeJump.eval (asOracle (rowsOf H i.selected)) c n := by
      simpa only [AFRelativeJump.interpret, Nat.unpair_pair, hc] using h n
    change RecursiveIn {asOracle (rowsOf H i.selected)} (asOracle f)
    apply RecursiveIn.iff_nat.mpr
    exact (AFRelativeJump.eval_recursive _ c).of_eq fun n => Part.eq_some_iff.2 (hm n)

/-- This is the concrete coanalytic shape: only the descending sequence and
the candidate hierarchy are universally quantified functions below one numeric index. -/
def ReserveAt (n : Nat) (f : Tape) : Prop :=
  let i := unpack n
  Good i ∧ (∀ d, ¬ Descends i d) ∧ ∀ H, ValidHierarchy i H → Reads i H f

set_option maxHeartbeats 800000 in
theorem reserveAt_iff_index (n : Nat) (f : Tape) : ReserveAt n f ↔ AtIndex n f := by
  let i := unpack n
  constructor
  · rintro ⟨hg, hd, hr⟩
    obtain ⟨H, hH⟩ := good_hierarchy_exists i hg hd
    let w : Witness f :=
      { order := orderOf i
        reserve := ⟨output i.reserve, hg.reserve_injective, hg.reserve_fresh⟩
        effective := good_effectiveOrder hg
        effectiveReserve := output_computable i.reserve hg.reserve_total
        linear := hg.linear
        wellFounded := wellFounded_of_no_descending i hd
        base := i.base
        rows := rowsOf H
        hierarchy := hH
        selected := i.selected
        selected_accepted := hg.selected
        reads := computableIn_of_reads i H f (hr H hH) }
    refine ⟨w, ?_⟩
    change Pinned i w
    constructor
    · intro a
      obtain ⟨b, hb⟩ := hg.domain_total a
      change bit (output i.domain a == 1) ∈ _
      rwa [bit_output hb]
    · intro a b
      obtain ⟨v, hv⟩ := hg.before_total a b
      change bit (output i.before (Nat.pair a b) == 1) ∈ _
      rwa [bit_output hv]
    · intro a
      change output i.reserve a ∈ _
      exact output_mem (hg.reserve_total a)
    · rfl
    · rfl
    · exact hr H hH
  · rintro ⟨w, hPin⟩
    have ho := orderOf_eq hPin
    have hm : WellFounded (orderOf i).Rel := ho.symm ▸ w.wellFounded
    refine ⟨good_of_pinned hPin, no_descending_of_wellFounded i hm, ?_⟩
    intro H hH
    have hW : Hierarchy (orderOf i) AFRelativeJump.jump i.base w.rows := by
      rw [ho, ← hPin.base]
      exact w.hierarchy
    have hSel : (orderOf i).accepts i.selected = true := (good_of_pinned hPin).selected
    have hr := hierarchy_eq_on_domain (orderOf i) AFRelativeJump.jump i.base hm hH hW i.selected hSel
    intro k
    change f k ∈ AFRelativeJump.interpret (asOracle (rowsOf H i.selected)) (Nat.pair i.reader k)
    rw [hr, ← hPin.selected]
    exact hPin.reader k

theorem inClass_iff_reserve (f : Tape) : InClass f ↔ ∃ n, ReserveAt n f :=
  (inClass_iff_exists_index f).trans (exists_congr fun n => (reserveAt_iff_index n f).symm)

end AFReservedHierarchyIndexed
