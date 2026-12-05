import AFReservedPhaseLayout
import AFReservedHierarchyIndexed

/-!
Issue a genuine indexed hierarchy for the concrete phase order.  This
uses the public well-founded hierarchy existence theorem; it neither
supplies nor assumes a phase's jump-program semantics.
-/

namespace AFReservedPhaseIssued

open AFReserveJumpHierarchy AFReservedHierarchyIndexed AFKBQueryComputability
open AFReservedHierarchyClosure
open AFReservedPhaseLayout

/-- The ordinary programs and fixed numeric names used by the issued
description agree with the checked phase code, including all reserve values. -/
structure Issued (S : OrderCode) (m : ℕ) (i : Index) : Prop where
  good : Good i
  order_eq : orderOf i = layout S m
  base_eq : i.base = base
  selected_eq : i.selected = terminal m
  reader_eq : i.reader = AFRelativeJump.index .oracle
  reserve_eq : output i.reserve = (remainingReserve S m).label
  wf : WellFounded (orderOf i).Rel

private theorem index_numeric {f : ℕ → ℕ} (h : Computable f) :
    ∃ i, ∀ n, f n ∈ AFDecisionTableAuth.semantics i n := by
  have hNat : Nat.Partrec (fun n => Part.some (f n)) := Partrec.nat_iff.mp h
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hNat
  refine ⟨Encodable.encode c, fun n => ?_⟩
  simp [AFDecisionTableAuth.semantics, AFDecisionTableAuth.decode, Denumerable.ofNat_encode, hc]

private theorem order_extensional (P Q : OrderCode)
    (ha : P.accepts = Q.accepts) (hb : P.before = Q.before) : P = Q := by
  cases P
  cases Q
  cases ha
  cases hb
  rfl

/-- Issue a natural index with actual total ordinary programs, without
choosing or encoding any hierarchy tape in that index. -/
theorem issued_exists (S : OrderCode) (m : ℕ) (hA : Computable S.accepts)
    (hB : Computable₂ S.before) (hL : S.StrictLinear) (hW : WellFounded S.Rel) :
    ∃ i, Issued S m i := by
  let P := layout S m
  let R := remainingReserve S m
  have hBit : Computable bit := (Primrec.dom_bool bit).to_comp
  obtain ⟨d, hd⟩ := index_numeric (hBit.comp (layout_accepts_computable S m hA))
  have hBefore : Computable (fun p : ℕ × ℕ => P.before p.1 p.2) :=
    layout_before_computable S m hA hB
  obtain ⟨b, hb⟩ := index_numeric (hBit.comp (hBefore.comp Primrec.unpair.to_comp))
  obtain ⟨r, hr⟩ := index_numeric (remainingReserve_primrec S m).to_comp
  let i : Index := ⟨d, b, r, base, terminal m, AFRelativeJump.index .oracle⟩
  have hbPair (a x : ℕ) : bit (P.before a x) ∈ AFDecisionTableAuth.semantics b (Nat.pair a x) := by
    simpa only [Nat.unpair_pair] using hb (Nat.pair a x)
  have hO : orderOf i = P := by
    apply order_extensional
    · funext n
      change (output d n == 1) = P.accepts n
      rw [output_eq_of_mem (hd n)]
      cases P.accepts n <;> rfl
    · funext a x
      change (output b (Nat.pair a x) == 1) = P.before a x
      rw [output_eq_of_mem (hbPair a x)]
      cases P.before a x <;> rfl
  have hR : output i.reserve = R.label :=
    funext fun n => output_eq_of_mem (hr n)
  have hG : Good i := by
    refine ⟨fun n => ⟨P.accepts n, hd n⟩, fun a x => ⟨P.before a x, hbPair a x⟩,
      fun n => ⟨R.label n, hr n⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hR]
      exact R.injective
    · rw [hO, hR]
      exact R.fresh
    · rw [hO]
      exact layout_strictLinear S m hL
    · rw [hO]
      exact layout_isLeast S m
    · rw [hO]
      exact (terminal_valid S m).1
  refine ⟨i, hG, hO, rfl, rfl, rfl, hR, ?_⟩
  rw [hO]
  exact layout_wellFounded S m hW

namespace Issued

variable {S : OrderCode} {m : ℕ} {i : Index}

/-- The ordinary reserve program emits exactly these unchanged literal tags. -/
theorem reserve_output (hi : Issued S m i) (n : ℕ) :
    output i.reserve n = stage (m+1) (n+1) := by
  rw [hi.reserve_eq]
  rfl

theorem has_hierarchy (hi : Issued S m i) : ∃ H, ValidHierarchy i H :=
  good_hierarchy_exists i hi.good (no_descending_of_wellFounded i hi.wf)

theorem on_layout (hi : Issued S m i) {H : Tape} (hH : ValidHierarchy i H) :
    Hierarchy (layout S m) AFRelativeJump.jump base (rowsOf H) := by
  simpa only [ValidHierarchy, hi.order_eq, hi.base_eq] using hH

theorem base_zero (hi : Issued S m i) {H : Tape} (hH : ValidHierarchy i H) :
    rowsOf H base = fun _ => 0 :=
  (hi.on_layout hH).zero

/-- The selected reader makes exactly the identity lookup in the terminal row. -/
theorem terminal_reads (hi : Issued S m i) (H : Tape) :
    Reads i H (rowsOf H (terminal m)) := by
  intro n
  rw [hi.selected_eq, hi.reader_eq, AFRelativeJump.interpret_code]
  exact Part.mem_some _

/-- The public indexed class contains the actual terminal tape, using the
very same code and not a new representative chosen by proof irrelevance. -/
theorem terminal_reserveAt (hi : Issued S m i) {H : Tape} (hH : ValidHierarchy i H) :
    ReserveAt (pack i) (rowsOf H (terminal m)) := by
  simp only [ReserveAt, unpack_pack]
  refine ⟨hi.good, no_descending_of_wellFounded i hi.wf, ?_⟩
  intro H' hH' n
  have he := hierarchy_eq_on_domain (orderOf i) AFRelativeJump.jump i.base hi.wf
    hH hH' i.selected hi.good.selected
  have he' : rowsOf H (terminal m) = rowsOf H' (terminal m) := by
    simpa only [hi.selected_eq] using he
  change rowsOf H (terminal m) n ∈ _
  rw [he']
  exact hi.terminal_reads H' n

theorem terminal_inClass (hi : Issued S m i) {H : Tape} (hH : ValidHierarchy i H) :
    InClass (rowsOf H (terminal m)) :=
  (inClass_iff_reserve _).mpr ⟨pack i, hi.terminal_reserveAt hH⟩

end Issued

theorem priorJoin_terminal (S : OrderCode) (m : ℕ) (H : Rows) :
    priorJoin (layout S m) H (terminal m) = allJoin (phases S m) H := by
  have he : setRow H (terminal m) (H (terminal m)) = H := by
    funext a
    by_cases h : a = terminal m
    · subst a
      simp [setRow]
    · simp [setRow, h]
  have h := priorJoin_snoc_top (phases S m) H (H (terminal m)) ((reserve S m).fresh 0)
  change priorJoin (layout S m) (setRow H (terminal m) (H (terminal m))) (terminal m) =
    allJoin (phases S m) H at h
  rwa [he] at h

/-- The terminal is literally the jump of the join of the preceding
base and phase rows, on the original numeric column addresses. -/
theorem terminal_is_jump {S : OrderCode} {m : ℕ} {i : Index} {H : Tape}
    (hi : Issued S m i) (hH : ValidHierarchy i H) :
    rowsOf H (terminal m) = AFRelativeJump.jump (allJoin (phases S m) (rowsOf H)) := by
  obtain ⟨hvalid, hne⟩ := terminal_valid S m
  rw [(hi.on_layout hH).step _ hvalid hne, priorJoin_terminal]

/-- End-to-end from a genuine computable source well-order to one issued
numeric index and a hierarchy whose actual terminal tape is indexed. -/
theorem issued_hierarchy_exists (S : OrderCode) (m : ℕ) (hA : Computable S.accepts)
    (hB : Computable₂ S.before) (hL : S.StrictLinear) (hW : WellFounded S.Rel) :
    ∃ i H, Issued S m i ∧ ValidHierarchy i H ∧ ReserveAt (pack i) (rowsOf H (terminal m)) := by
  obtain ⟨i, hi⟩ := issued_exists S m hA hB hL hW
  obtain ⟨H, hH⟩ := hi.has_hierarchy
  exact ⟨i, H, hi, hH, hi.terminal_reserveAt hH⟩

end AFReservedPhaseIssued

#print axioms AFReservedPhaseIssued.issued_exists
#print axioms AFReservedPhaseIssued.Issued.base_zero
#print axioms AFReservedPhaseIssued.Issued.terminal_reserveAt
#print axioms AFReservedPhaseIssued.terminal_is_jump
#print axioms AFReservedPhaseIssued.issued_hierarchy_exists
