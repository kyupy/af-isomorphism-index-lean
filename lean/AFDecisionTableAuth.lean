import AFAnalyticPrefix
import Mathlib.Computability.PartrecCode

/-!
# Authenticated recursive-order decision tables

Ordinary program indices use Mathlib's checked `Nat.Partrec.Code.evaln`.
The two table tracks are 0 and 1; their computation-budget witnesses are
tracks 4 and 5. Tracks 2 and 3 (rows/base) are preserved. A test reads just
the claimed output and budget and checks ordinary bounded execution.
-/

namespace AFDecisionTableAuth

open Nat.Partrec
abbrev Oracle := Nat → Nat

def decode (i : Nat) : Code := Denumerable.ofNat Code i

def run (i input fuel : Nat) : Option Nat := Code.evaln fuel (decode i) input

def semantics (i input : Nat) : Part Nat := Code.eval (decode i) input

abbrev Bit (v : Nat) : Prop := v = 0 ∨ v = 1

def outputOK (i input v fuel : Nat) : Bool :=
  decide (Bit v) && decide (run i input fuel = some v)

theorem outputOK_iff (i input v fuel : Nat) :
    outputOK i input v fuel = true ↔ Bit v ∧ run i input fuel = some v := by
  unfold outputOK
  rw [Bool.and_eq_true]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem bounded_iff_semantics (i input v : Nat) :
    (∃ fuel, run i input fuel = some v) ↔ v ∈ semantics i input := by
  exact (Code.evaln_complete (c := decode i) (n := input) (x := v)).symm

/-- The paired index contains independent domain and comparison program codes. -/
def program (e tag : Nat) : Nat := if tag = 0 then e.unpair.1 else e.unpair.2

def atTrack (z : Oracle) (tag input : Nat) : Nat := z (Nat.pair tag input)

/-- Totality supplies a certified Boolean output; equality is a separate condition. -/
structure Authenticated (e : Nat) (z : Oracle) : Prop where
  total : ∀ tag, Bit tag → ∀ input, ∃ v, Bit v ∧ v ∈ semantics (program e tag) input
  equal : ∀ tag, Bit tag → ∀ input v,
    v ∈ semantics (program e tag) input → atTrack z tag input = v

def HasCertificates (e : Nat) (z : Oracle) : Prop :=
  ∀ tag, Bit tag → ∀ input, ∃ fuel,
    outputOK (program e tag) input (atTrack z tag input) fuel = true

theorem certificates_iff_authenticated (e : Nat) (z : Oracle) :
    HasCertificates e z ↔ Authenticated e z := by
  constructor
  · intro h
    have hs (tag : Nat) (ht : Bit tag) (input : Nat) :
        Bit (atTrack z tag input) ∧
          atTrack z tag input ∈ semantics (program e tag) input := by
      obtain ⟨fuel, hf⟩ := h tag ht input
      obtain ⟨hBit, hOut⟩ := (outputOK_iff _ _ _ _).1 hf
      exact ⟨hBit, (bounded_iff_semantics _ _ _).1 ⟨fuel, hOut⟩⟩
    exact ⟨fun tag ht input => ⟨atTrack z tag input, hs tag ht input⟩,
      fun tag ht input _ hSem => Part.mem_unique (hs tag ht input).2 hSem⟩
  · intro h tag ht input
    obtain ⟨v, hv, hSem⟩ := h.total tag ht input
    obtain ⟨fuel, hf⟩ := (bounded_iff_semantics _ _ _).2 hSem
    refine ⟨fuel, (outputOK_iff _ _ _ _).2 ?_⟩
    simpa only [h.equal tag ht input v hSem] using And.intro hv hf

def domainOK (e input fuel : Nat) : Bool := outputOK (program e 0) input 1 fuel

def beforeOK (e x y fuel : Nat) : Bool := outputOK (program e 1) (Nat.pair x y) 1 fuel

theorem positive_iff_nonzero (e : Nat) (z : Oracle) (h : Authenticated e z)
    (tag : Nat) (hTag : Bit tag) (input : Nat) :
    (∃ fuel, outputOK (program e tag) input 1 fuel = true) ↔ atTrack z tag input ≠ 0 := by
  constructor
  · rintro ⟨fuel, hFuel⟩
    have hf := (outputOK_iff _ _ _ _).1 hFuel
    have hs := (bounded_iff_semantics _ _ _).1 ⟨fuel, hf.2⟩
    exact fun hz => Nat.one_ne_zero ((h.equal tag hTag input 1 hs).symm.trans hz)
  · intro hz
    obtain ⟨v, hv, hs⟩ := h.total tag hTag input
    have hEq := h.equal tag hTag input v hs
    have hv1 : v = 1 := hv.resolve_left (fun h0 => hz (hEq.trans h0))
    rw [hv1] at hs
    obtain ⟨k, hk⟩ := (bounded_iff_semantics _ _ _).2 hs
    exact ⟨k, (outputOK_iff _ _ _ _).2 ⟨Or.inr rfl, hk⟩⟩

/-- Exact adapter to the rank wrapper's existential positive domain test. -/
theorem domain_positive (e : Nat) (z : Oracle) (h : Authenticated e z) (input : Nat) :
    (∃ fuel, domainOK e input fuel = true) ↔ atTrack z 0 input ≠ 0 :=
  positive_iff_nonzero e z h 0 (Or.inl rfl) input

/-- Exact adapter to the rank wrapper's directed positive comparison test. -/
theorem before_positive (e : Nat) (z : Oracle) (h : Authenticated e z) (x y : Nat) :
    (∃ fuel, beforeOK e x y fuel = true) ↔ atTrack z 1 (Nat.pair x y) ≠ 0 :=
  positive_iff_nonzero e z h 1 (Or.inr rfl) (Nat.pair x y)

def queryTag (q : Nat) : Nat := if q.unpair.1 = 0 then 0 else 1

def address (q : Nat) : Nat := q.unpair.2

def valuePosition (q : Nat) : Nat := Nat.pair (queryTag q) (address q)

def fuelPosition (q : Nat) : Nat := Nat.pair (queryTag q + 4) (address q)

def check (e : Nat) (z : Oracle) (q : Nat) : Bool :=
  outputOK (program e (queryTag q)) (address q) (z (valuePosition q)) (z (fuelPosition q))

/-- At a finite prefix an unread table entry or witness cannot be rejected. -/
def readBoth (s : List Nat) (q : Nat) : Option (Nat × Nat) :=
  s[valuePosition q]?.bind fun v => s[fuelPosition q]?.map fun k => (v, k)

def reject (e : Nat) (_budget : Nat) (s : List Nat) (q : Nat) : Bool :=
  ((readBoth s q).map fun a => !outputOK (program e (queryTag q)) (address q) a.1 a.2).getD false

private theorem initial_lookup (z : Oracle) (k i : Nat) :
    (AFAnalyticPrefix.initial z k)[i]? = if i < k then some (z i) else none := by
  by_cases h : i < k
  · simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_range h,
      Option.map_some, ite_eq_left h]
  · have hl : (List.range k).length ≤ i := by
      simpa only [List.length_range] using Nat.le_of_not_gt h
    simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_eq_none_iff.mpr hl,
      Option.map_none, ite_eq_right h]

theorem reject_sound (e : Nat) (z : Oracle) (k q : Nat)
    (h : reject e k (AFAnalyticPrefix.initial z k) q = true) : check e z q = false := by
  unfold reject readBoth at h
  rw [initial_lookup z k (valuePosition q), initial_lookup z k (fuelPosition q)] at h
  by_cases hv : valuePosition q < k <;> by_cases hf : fuelPosition q < k <;>
    simp [hv, hf] at h
  exact h

theorem reject_detect (e : Nat) (z : Oracle) (q : Nat) (h : check e z q = false) :
    ∃ k, q < k ∧ reject e k (AFAnalyticPrefix.initial z k) q = true := by
  let k := max q.succ (max (valuePosition q).succ (fuelPosition q).succ)
  have hMore : max (valuePosition q).succ (fuelPosition q).succ ≤ k := Nat.le_max_right _ _
  have hv : valuePosition q < k := Nat.lt_of_succ_le ((Nat.le_max_left _ _).trans hMore)
  have hf : fuelPosition q < k := Nat.lt_of_succ_le ((Nat.le_max_right _ _).trans hMore)
  refine ⟨k, Nat.lt_of_succ_le (Nat.le_max_left _ _), ?_⟩
  unfold reject readBoth
  rw [initial_lookup z k (valuePosition q), initial_lookup z k (fuelPosition q)]
  simpa [hv, hf, check] using h

theorem branch_iff_checks (e : Nat) (z : Oracle) :
    AFAnalyticPrefix.Branch (reject e) z ↔ ∀ q, check e z q = true :=
  AFAnalyticPrefix.branch_iff_total (reject e) (check e) z
    (fun k q _ => reject_sound e z k q) (reject_detect e z)

private theorem queryTag_pair (tag input : Nat) (h : Bit tag) :
    queryTag (Nat.pair tag input) = tag := by
  rcases h with rfl | rfl <;> simp [queryTag, Nat.unpair_pair]

private theorem queryTag_bit (q : Nat) : Bit (queryTag q) := by
  by_cases h : q.unpair.1 = 0 <;> simp [queryTag, Bit, h]

private theorem check_pair (e : Nat) (z : Oracle) (tag input : Nat) (h : Bit tag) :
    check e z (Nat.pair tag input) =
      outputOK (program e tag) input (atTrack z tag input) (atTrack z (tag + 4) input) := by
  simp only [check, address, Nat.unpair_pair, valuePosition, fuelPosition, atTrack, queryTag_pair _ _ h]

theorem authenticated_of_branch (e : Nat) (z : Oracle)
    (h : AFAnalyticPrefix.Branch (reject e) z) : Authenticated e z := by
  apply (certificates_iff_authenticated e z).1
  intro tag ht input
  have hc := (branch_iff_checks e z).1 h (Nat.pair tag input)
  rw [check_pair e z tag input ht] at hc
  exact ⟨atTrack z (tag + 4) input, hc⟩

/-- Only auxiliary tracks 4 and 5 are overwritten by execution budgets. -/
def addFuel (z : Oracle) (k : Nat → Nat → Nat) : Oracle :=
  fun i => if i.unpair.1 = 4 then k 0 i.unpair.2 else
    if i.unpair.1 = 5 then k 1 i.unpair.2 else z i

private theorem addFuel_preserve (z : Oracle) (k : Nat → Nat → Nat) (tag input : Nat)
    (ht : tag < 4) : atTrack (addFuel z k) tag input = atTrack z tag input := by
  have h4 : tag ≠ 4 := Nat.ne_of_lt ht
  have h5 : tag ≠ 5 := Nat.ne_of_lt (Nat.lt_trans ht (by decide))
  simp [atTrack, addFuel, Nat.unpair_pair, h4, h5]

private theorem addFuel_value (z : Oracle) (k : Nat → Nat → Nat) (tag input : Nat)
    (ht : Bit tag) : atTrack (addFuel z k) (tag + 4) input = k tag input := by
  rcases ht with rfl | rfl <;> simp [atTrack, addFuel, Nat.unpair_pair]

private theorem bit_lt_four {n : Nat} (h : Bit n) : n < 4 :=
  h.elim (fun h0 => h0.symm ▸ (by decide : (0 : Nat) < 4))
    (fun h1 => h1.symm ▸ (by decide : (1 : Nat) < 4))

/-- A successful finite-prefix branch precisely supplies bounded output certificates
without changing the four tracks already used by the hierarchy. -/
theorem authenticated_iff_exists_branch (e : Nat) (z : Oracle) :
    Authenticated e z ↔
      ∃ w : Oracle, (∀ tag input, tag < 4 → atTrack w tag input = atTrack z tag input) ∧
        AFAnalyticPrefix.Branch (reject e) w := by
  classical
  constructor
  · intro h
    have hc := (certificates_iff_authenticated e z).2 h
    let fuel (tag input : Nat) : Nat := if ht : Bit tag then Classical.choose (hc tag ht input) else 0
    let w := addFuel z fuel
    refine ⟨w, addFuel_preserve z fuel, (branch_iff_checks e w).2 ?_⟩
    intro q
    let tag := queryTag q
    let input := address q
    have hTag : Bit tag := queryTag_bit q
    have hSmall : tag < 4 := bit_lt_four hTag
    change outputOK (program e tag) input (atTrack w tag input) (atTrack w (tag + 4) input) = true
    rw [addFuel_preserve z fuel tag input hSmall, addFuel_value z fuel tag input hTag]
    simpa only [fuel, dite_eq_left hTag] using Classical.choose_spec (hc tag hTag input)
  · rintro ⟨w, hw, hb⟩
    have h := authenticated_of_branch e w hb
    refine ⟨h.total, ?_⟩
    intro tag ht input v hv
    have hSmall : tag < 4 := bit_lt_four ht
    rw [← hw tag input hSmall]
    exact h.equal tag ht input v hv

private theorem run_prim :
    Primrec (fun x : Nat × Nat × Nat => run x.1 x.2.1 x.2.2) := by
  have hi : Primrec (fun x : Nat × Nat × Nat => decode x.1) :=
    (Primrec.ofNat Code).comp Primrec.fst
  have hn : Primrec (fun x : Nat × Nat × Nat => x.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun x : Nat × Nat × Nat => x.2.2) := Primrec.snd.comp Primrec.snd
  exact Code.primrec_evaln.comp ((hk.pair hi).pair hn)

private theorem outputOK_prim :
    Primrec (fun x : (Nat × Nat) × (Nat × Nat) => outputOK x.1.1 x.1.2 x.2.1 x.2.2) := by
  let Arg := (Nat × Nat) × (Nat × Nat)
  have hi : Primrec (fun x : Arg => x.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : Arg => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : Arg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun x : Arg => x.2.2) := Primrec.snd.comp Primrec.snd
  have hBit : Primrec (fun x : Arg => decide (Bit x.2.1)) :=
    ((Primrec.eq.comp hv (Primrec.const 0)).or (Primrec.eq.comp hv (Primrec.const 1))).decide
  have hRun := run_prim.comp (hi.pair (hn.pair hk))
  exact Primrec.and.comp hBit (Primrec.eq.comp hRun (Primrec.option_some.comp hv)).decide

private theorem program_prim : Primrec₂ program := by
  change Primrec (fun x : Nat × Nat => if x.2 = 0 then x.1.unpair.1 else x.1.unpair.2)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))

/-- Direct match for the rank wrapper's first primitive-recursive verifier slot. -/
theorem domainOK_prim :
    Primrec (fun x : Nat × Nat × Nat => domainOK x.1 x.2.1 x.2.2) := by
  have hp : Primrec (fun x : Nat × Nat × Nat => program x.1 0) :=
    program_prim.comp Primrec.fst (Primrec.const 0)
  exact outputOK_prim.comp ((hp.pair (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.const 1).pair (Primrec.snd.comp Primrec.snd)))

/-- Direct match for the rank wrapper's directed-comparison verifier slot. -/
theorem beforeOK_prim :
    Primrec (fun x : Nat × Nat × Nat × Nat => beforeOK x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hp : Primrec (fun x : Nat × Nat × Nat × Nat => program x.1 1) :=
    program_prim.comp Primrec.fst (Primrec.const 1)
  have hi : Primrec (fun x : Nat × Nat × Nat × Nat => Nat.pair x.2.1 x.2.2.1) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact outputOK_prim.comp ((hp.pair hi).pair
    ((Primrec.const 1).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private theorem queryTag_prim : Primrec queryTag :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
    (Primrec.const 0) (Primrec.const 1)

private theorem address_prim : Primrec address := Primrec.snd.comp Primrec.unpair

private theorem valuePosition_prim : Primrec valuePosition :=
  Primrec₂.natPair.comp queryTag_prim address_prim

private theorem fuelPosition_prim : Primrec fuelPosition :=
  Primrec₂.natPair.comp (Primrec.nat_add.comp queryTag_prim (Primrec.const 4)) address_prim

private theorem readBoth_prim : Primrec₂ readBoth := by
  change Primrec (fun x : List Nat × Nat =>
    x.1[valuePosition x.2]?.bind fun v => x.1[fuelPosition x.2]?.map fun k => (v, k))
  have hv : Primrec (fun x : List Nat × Nat => x.1[valuePosition x.2]?) :=
    Primrec.list_getElem?.comp Primrec.fst (valuePosition_prim.comp Primrec.snd)
  have hk : Primrec (fun x : List Nat × Nat => x.1[fuelPosition x.2]?) :=
    Primrec.list_getElem?.comp Primrec.fst (fuelPosition_prim.comp Primrec.snd)
  refine Primrec.option_bind hv ?_
  change Primrec (fun y : (List Nat × Nat) × Nat =>
    y.1.1[fuelPosition y.1.2]?.map fun k => (y.2, k))
  exact Primrec.option_map (hk.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

private theorem reject_prim : Primrec₂ (fun (eS : Nat × List Nat) q => reject eS.1 0 eS.2 q) := by
  change Primrec (fun x : (Nat × List Nat) × Nat => ((readBoth x.1.2 x.2).map fun a =>
    !outputOK (program x.1.1 (queryTag x.2)) (address x.2) a.1 a.2).getD false)
  have hr : Primrec (fun x : (Nat × List Nat) × Nat => readBoth x.1.2 x.2) :=
    readBoth_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine Primrec.option_getD.comp (Primrec.option_map hr ?_) (Primrec.const false)
  change Primrec (fun y : ((Nat × List Nat) × Nat) × (Nat × Nat) =>
    !outputOK (program y.1.1.1 (queryTag y.1.2)) (address y.1.2) y.2.1 y.2.2)
  have hq : Primrec (fun y : ((Nat × List Nat) × Nat) × (Nat × Nat) => y.1.2) :=
    Primrec.snd.comp Primrec.fst
  have he : Primrec (fun y : ((Nat × List Nat) × Nat) × (Nat × Nat) => y.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hp := program_prim.comp he (queryTag_prim.comp hq)
  exact Primrec.not.comp (outputOK_prim.comp ((hp.pair (address_prim.comp hq)).pair Primrec.snd))

private theorem accept_at_prim :
    Primrec₂ (fun (eS : Nat × List Nat) (k : Nat) => (List.range k).all
      fun q => !reject eS.1 k (eS.2.take k) q) := by
  change Primrec (fun x : (Nat × List Nat) × Nat => (List.range x.2).all
    fun q => !reject x.1.1 x.2 (x.1.2.take x.2) q)
  refine Primrec.list_all (Primrec.list_range.comp Primrec.snd) ?_
  change Primrec (fun y : ((Nat × List Nat) × Nat) × Nat =>
    !reject y.1.1.1 y.1.2 (y.1.1.2.take y.1.2) y.2)
  have he : Primrec (fun y : ((Nat × List Nat) × Nat) × Nat => y.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec (fun y : ((Nat × List Nat) × Nat) × Nat => y.1.1.2.take y.1.2) :=
    Primrec.list_take.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  exact Primrec.not.comp (reject_prim.comp (he.pair ht) Primrec.snd)

/-- Prefix membership is primitive recursive jointly in the code pair and the prefix. -/
theorem accept_prim : Primrec (fun eS : Nat × List Nat =>
    AFAnalyticPrefix.accept (reject eS.1) eS.2) := by
  exact Primrec.list_all
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))) accept_at_prim

theorem accept_computable (e : Nat) : Computable (AFAnalyticPrefix.accept (reject e)) :=
  (accept_prim.comp ((Primrec.const e).pair Primrec.id)).to_comp

end AFDecisionTableAuth
