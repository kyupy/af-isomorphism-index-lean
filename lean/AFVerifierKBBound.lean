import AFChurchKleene
import AFAnalyticDecisionTable
import Mathlib.Order.WellFoundedSet

/-! Obtain a computable natural-name presentation of the actual
Kleene–Brouwer order and apply the exact Church–Kleene supremum bound.
The lightface member predicate remains a separate prefix test. -/
namespace AFVerifierKBBound

open AFReserveJumpHierarchy
open scoped Ordinal

private abbrev CompareState := List ℕ × Option Bool

/-- Process one left digit, retaining the first decisive comparison. -/
private def compareStep (s : CompareState) (a : ℕ) : CompareState :=
  s.2.casesOn (motive := fun _ => CompareState)
    (s.1.casesOn (motive := fun _ => CompareState) ([], some true)
      (fun b bs => (bs, if a = b then none else some (decide (a < b)))))
    (fun _ => s)

private def fastBefore (a b : List ℕ) : Bool :=
  ((a.foldl compareStep (b, none)).2).getD false

private theorem fold_decided (xs ys : List ℕ) (d : Bool) :
    xs.foldl compareStep (ys, some d) = (ys, some d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem fastBefore_eq (a b : List ℕ) : fastBefore a b = AFKleeneBrouwer.before a b := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih =>
    cases b with
    | nil =>
      change (as.foldl compareStep ([], some true)).2.getD false = true
      rw [fold_decided]
      rfl
    | cons b bs =>
      by_cases h : a = b
      · subst b
        simpa [fastBefore,compareStep,AFKleeneBrouwer.before] using ih bs
      · change (as.foldl compareStep
          (bs, if a = b then none else some (decide (a < b)))).2.getD false =
            AFKleeneBrouwer.before (a::as) (b::bs)
        rw [ite_eq_right h, fold_decided]
        simp [AFKleeneBrouwer.before,h]

private theorem pr_step : Primrec₂ compareStep := by
  let Arg := CompareState × ℕ
  let Pair := ℕ × List ℕ
  have bs : Primrec (fun x : Arg × Pair => x.2.2) := Primrec.snd.comp Primrec.snd
  have a : Primrec (fun x : Arg × Pair => x.1.2) := Primrec.snd.comp Primrec.fst
  have b : Primrec (fun x : Arg × Pair => x.2.1) := Primrec.fst.comp Primrec.snd
  have out : Primrec (fun x : Arg × Pair =>
      if x.1.2 = x.2.1 then none else some (decide (x.1.2 < x.2.1))) :=
    Primrec.ite (Primrec.eq.comp a b) (Primrec.const none)
      (Primrec.option_some.comp (Primrec.nat_lt.comp a b).decide)
  have no : Primrec (fun x : Arg => x.1.1.casesOn (motive := fun _ => CompareState)
      ([],some true) fun b bs => (bs, if x.2 = b then none else some (decide (x.2 < b)))) :=
    Primrec.list_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const ([],some true))
      (bs.pair out).to₂
  exact Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) no
    (Primrec.fst.comp Primrec.fst).to₂

/-- The actual KB Boolean comparator is primitive recursive. -/
theorem primrec_KB_before : Primrec₂ AFKleeneBrouwer.before := by
  have checkedFold : Primrec (fun p : List ℕ × List ℕ => p.1.foldl compareStep (p.2,none)) :=
    Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const none))
      (pr_step.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have folded : Primrec₂ fastBefore :=
    (Primrec.option_getD.comp (Primrec.snd.comp checkedFold) (Primrec.const false)).to₂
  exact folded.of_eq fastBefore_eq

def decodeWord : ℕ → Option (List ℕ) := Encodable.decode₂ (List ℕ)

@[simp] theorem decode_encode (s : List ℕ) : decodeWord (Encodable.encode s) = some s :=
  Encodable.decode₂_encode s

theorem encode_of_decode {n : ℕ} {s : List ℕ} (h : decodeWord n = some s) :
    Encodable.encode s = n :=
  Encodable.decode₂_eq_some.mp h

/-- An actual accepted natural name must decode canonically to a node. -/
def code (U : AFKleeneBrouwer.Tree) : OrderCode where
  accepts n := (decodeWord n).casesOn (motive := fun _ => Bool) false U.accepts
  before a b := (decodeWord a).casesOn (motive := fun _ => Bool) false fun s =>
    (decodeWord b).casesOn (motive := fun _ => Bool) false fun t => AFKleeneBrouwer.before s t

theorem primrec_accepts {U : AFKleeneBrouwer.Tree} (h : Primrec U.accepts) :
    Primrec (code U).accepts :=
  Primrec.option_casesOn Primrec.decode₂ (Primrec.const false)
    (h.comp Primrec.snd).to₂

theorem computable_accepts {U : AFKleeneBrouwer.Tree} (h : Computable U.accepts) :
    Computable (code U).accepts := by
  have hd : Computable decodeWord := Primrec.decode₂.to_comp
  have hh : Computable₂ (fun (_ : ℕ) (s : List ℕ) => U.accepts s) :=
    (Computable.comp (f := U.accepts) (g := Prod.snd) h Computable.snd).to₂
  exact Computable.option_casesOn (σ := Bool) hd (Computable.const false) hh

theorem primrec_code_before (U : AFKleeneBrouwer.Tree) : Primrec₂ (code U).before := by
  let Arg := ℕ × ℕ
  have hd : Primrec decodeWord := Primrec.decode₂
  have fromLeft : Primrec₂ (fun (p : Arg) s =>
      (decodeWord p.2).casesOn (motive := fun _ => Bool) false (AFKleeneBrouwer.before s)) :=
    (Primrec.option_casesOn (hd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const false)
      (primrec_KB_before.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact (Primrec.option_casesOn (hd.comp Primrec.fst) (Primrec.const false) fromLeft).to₂

private theorem accepted_isSome {U : AFKleeneBrouwer.Tree} (a : AFChurchKleene.Point (code U)) :
    (decodeWord a.val).isSome := by
  cases h : decodeWord a.val with
  | none => exact False.elim (by simpa [code,h] using a.property)
  | some s => simp

private def pointWord {U : AFKleeneBrouwer.Tree} (a : AFChurchKleene.Point (code U)) : List ℕ :=
  (decodeWord a.val).get (accepted_isSome a)

private theorem pointWord_spec {U : AFKleeneBrouwer.Tree}
    (a : AFChurchKleene.Point (code U)) : decodeWord a.val = some (pointWord a) :=
  Option.eq_some_of_isSome (accepted_isSome a)

def toNode (U : AFKleeneBrouwer.Tree) (a : AFChurchKleene.Point (code U)) :
    AFKleeneBrouwer.Node U :=
  ⟨pointWord a, by simpa [code,pointWord_spec a] using a.property⟩

def ofNode (U : AFKleeneBrouwer.Tree) (s : AFKleeneBrouwer.Node U) :
    AFChurchKleene.Point (code U) :=
  ⟨Encodable.encode s.val, by simpa [code] using s.property⟩

def pointEquiv (U : AFKleeneBrouwer.Tree) :
    AFChurchKleene.Point (code U) ≃ AFKleeneBrouwer.Node U where
  toFun := toNode U
  invFun := ofNode U
  left_inv a := Subtype.ext (encode_of_decode (pointWord_spec a))
  right_inv s := by
    apply Subtype.ext
    change pointWord (ofNode U s) = s.val
    have h := pointWord_spec (ofNode U s)
    change decodeWord (Encodable.encode s.val) = some (pointWord (ofNode U s)) at h
    rw [decode_encode] at h
    exact (Option.some.inj h).symm

theorem pointLT_iff (U : AFKleeneBrouwer.Tree) (a b : AFChurchKleene.Point (code U)) :
    AFChurchKleene.PointLT (code U) a b ↔
      AFAnalyticBoundTree.KBRel U (toNode U a) (toNode U b) := by
  change (code U).accepts a.val = true ∧ (code U).accepts b.val = true ∧
    (code U).before a.val b.val = true ↔ AFKleeneBrouwer.Lt (pointWord a) (pointWord b)
  have hcmp : (code U).before a.val b.val = AFKleeneBrouwer.before (pointWord a) (pointWord b) := by
    simp [code, pointWord_spec a, pointWord_spec b]
  rw [hcmp]
  exact ⟨fun h => (AFKleeneBrouwer.before_iff _ _).mp h.2.2,
    fun h => ⟨a.property,b.property,(AFKleeneBrouwer.before_iff _ _).mpr h⟩⟩

/-- Relation transport uses actual accepted names and the actual KB order. -/
def nodeRelIso (U : AFKleeneBrouwer.Tree) :
    AFChurchKleene.PointLT (code U) ≃r AFAnalyticBoundTree.KBRel U :=
  ⟨pointEquiv U, fun {a b} => (pointLT_iff U a b).symm⟩

theorem code_strictLinear (U : AFKleeneBrouwer.Tree) : (code U).StrictLinear where
  irrefl a haa := AFKleeneBrouwer.lt_irrefl _ ((pointLT_iff U ⟨a,haa.1⟩ ⟨a,haa.1⟩).mp haa)
  trans {a b c} hab hbc :=
    (pointLT_iff U ⟨a,hab.1⟩ ⟨c,hbc.2.1⟩).mpr (AFKleeneBrouwer.lt_trans
      ((pointLT_iff U ⟨a,hab.1⟩ ⟨b,hab.2.1⟩).mp hab)
      ((pointLT_iff U ⟨b,hab.2.1⟩ ⟨c,hbc.2.1⟩).mp hbc))
  total {a b} ha hb hne := by
    rcases AFKleeneBrouwer.lt_trichotomy (toNode U ⟨a,ha⟩).val (toNode U ⟨b,hb⟩).val
      with h | h | h
    · exact Or.inl ((pointLT_iff U ⟨a,ha⟩ ⟨b,hb⟩).mpr h)
    · exact (hne (congrArg Subtype.val ((pointEquiv U).injective (Subtype.ext h)))).elim
    · exact Or.inr ((pointLT_iff U ⟨b,hb⟩ ⟨a,ha⟩).mpr h)

theorem code_wf (U : AFKleeneBrouwer.Tree) (hn : ¬ AFKleeneBrouwer.HasBranch U) :
    WellFounded (code U).Rel := by
  let D : Set ℕ := {a | (code U).accepts a = true}
  let raw : ℕ → ℕ → Prop := fun a b => (code U).before a b = true
  have ht : WellFounded (AFAnalyticBoundTree.KBRel U) :=
    (AFKleeneBrouwer.wellFounded_iff_no_branch U).mpr hn
  have hD : D.WellFoundedOn raw :=
    (ht.onFun (f := toNode U)).mono fun a b h =>
      (pointLT_iff U a b).mp ⟨a.property,b.property,h⟩
  exact (Set.wellFoundedOn_iff.mp hD).mono fun _ _ h => ⟨h.2.2,h.1,h.2.1⟩

def computablePresentation (U : AFKleeneBrouwer.Tree) (hc : Computable U.accepts)
    (hn : ¬ AFKleeneBrouwer.HasBranch U) : AFChurchKleene.ComputableWellOrder :=
  ⟨code U, computable_accepts hc, (primrec_code_before U).to_comp, code_strictLinear U, code_wf U hn⟩

/-- Now the bound is on the actual KB relation of any given recursive
pathless tree, so no abstract effective KB presentation is left to supply. -/
theorem kbType_lt_omegaCK (U : AFKleeneBrouwer.Tree) (hc : Computable U.accepts)
    (hn : ¬ AFKleeneBrouwer.HasBranch U) :
    letI := AFAnalyticBoundTree.kb_wellOrder hn
    Ordinal.type (AFAnalyticBoundTree.KBRel U) < AFChurchKleene.omegaCK := by
  let _ := AFAnalyticBoundTree.kb_wellOrder hn
  exact AFChurchKleene.type_lt_omegaCK_of_presentation (computablePresentation U hc hn)
    (nodeRelIso U).symm

/-- The actual synchronized verifier's KB type gives a single ordinal
below CK that strictly bounds every witnessed member order. -/
theorem common_bound (C : AFAnalyticBoundTree.Checks)
    (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true)
    (correct : ∀ e w, AFAnalyticBoundTree.Witness C e w →
      WellFounded (AFAnalyticBoundTree.DescLT C e))
    (hc : AFAnalyticBoundTree.ComputableChecks C) :
    ∃ β : Ordinal.{0}, β < AFChurchKleene.omegaCK ∧
      ∀ (e : ℕ) [LinearOrder (AFAnalyticBoundTree.Point C e)]
        [WellFoundedLT (AFAnalyticBoundTree.Point C e)],
        (∀ a b : AFAnalyticBoundTree.Point C e, a < b → AFAnalyticBoundTree.DescLT C e a b) →
          ∀ w, AFAnalyticBoundTree.Witness C e w → typeLT (AFAnalyticBoundTree.Point C e) < β := by
  let U := AFAnalyticBoundTree.tree C hw
  have hNo : ¬ AFKleeneBrouwer.HasBranch U := AFAnalyticBoundTree.no_branch C hw correct
  let _ := AFAnalyticBoundTree.kb_wellOrder hNo
  refine ⟨Ordinal.type (AFAnalyticBoundTree.KBRel U),
    kbType_lt_omegaCK U (AFAnalyticBoundTree.computable_accepts hc) hNo, ?_⟩
  intro e _ _ hcert w hW
  exact AFAnalyticBoundTree.typeLT_lt_KB_type C hw correct e hcert w hW

section Tables

open AFAnalyticDecisionTable

/-- The ordinal in the authenticated-table statement is computed from
the actual table comparator, with its strict-order and well-founded laws. -/
theorem tableIsWellOrder (z : AFDecisionTableAuth.Oracle)
    (hLin : IsStrictTotalOrder (TablePoint z) (TableBefore z))
    (hWF : WellFounded (TableBefore z)) : IsWellOrder (TablePoint z) (TableBefore z) :=
  { toTrichotomous := hLin.toTrichotomous, wf := hWF }

/-- End-to-end conditional lightface bound. The extra predicate is still
a supplied prefix-closed computable witness test; only its authenticated
members must be well-orders. No other computable order presentation is
an assumption. -/
theorem authenticated_table_common_bound (extra : ExtraPrefix)
    (hpre : PrefixClosed extra) (heff : Computable₂ extra) (hinv : CoreInvariant extra)
    (hTable : ∀ e z, AFDecisionTableAuth.Authenticated e z → ExtraBranch extra e z →
      WellFounded (TableBefore z)) :
    ∃ β : Ordinal.{0}, β < AFChurchKleene.omegaCK ∧
      ∀ e z (auth : AFDecisionTableAuth.Authenticated e z) (hExtra : ExtraBranch extra e z)
        (hLin : IsStrictTotalOrder (TablePoint z) (TableBefore z)),
        letI := tableIsWellOrder z hLin (hTable e z auth hExtra)
        Ordinal.type (TableBefore z) < β := by
  obtain ⟨β, hβ, hbound⟩ := common_bound (checks extra) (witnessTest_prefixClosed hpre)
    (member_wf hTable) (computable_checks heff)
  refine ⟨β,hβ,?_⟩
  intro e z auth hExtra hLin
  let _ := tableIsWellOrder z hLin (hTable e z auth hExtra)
  obtain ⟨w,hW⟩ := (exists_witness_iff hinv e).mpr ⟨z,auth,hExtra⟩
  let E := AFAnalyticDecisionTable.pointEquiv extra e z auth
  let _ : IsStrictTotalOrder (TablePoint z) (TableBefore z) := hLin
  let _ : DecidableRel (TableBefore z) := fun a b =>
    inferInstanceAs (Decidable (AFDecisionTableAuth.atTrack z 1 (Nat.pair a.val b.val) ≠ 0))
  let _ : LinearOrder (TablePoint z) := linearOrderOfSTO (TableBefore z)
  let _ : LinearOrder (AFAnalyticBoundTree.Point (checks extra) e) := LinearOrder.lift' E E.injective
  let _ : WellFoundedLT (AFAnalyticBoundTree.Point (checks extra) e) :=
    (hTable e z auth hExtra).onFun (f := E)
  have hcert (a b : AFAnalyticBoundTree.Point (checks extra) e) (h : a < b) :
      AFAnalyticBoundTree.DescLT (checks extra) e a b :=
    (before_iff extra e z auth a b).mpr h
  let r : AFAnalyticBoundTree.Point (checks extra) e → AFAnalyticBoundTree.Point (checks extra) e → Prop :=
    (· < ·)
  have hIso : r ≃r TableBefore z := ⟨E,fun {_ _} => Iff.rfl⟩
  have hType : typeLT (AFAnalyticBoundTree.Point (checks extra) e) = Ordinal.type (TableBefore z) :=
    hIso.ordinalType_congr
  rw [← hType]
  exact hbound e hcert w hW

end Tables

end AFVerifierKBBound

#print axioms AFVerifierKBBound.primrec_KB_before
#print axioms AFVerifierKBBound.primrec_code_before
#print axioms AFVerifierKBBound.nodeRelIso
#print axioms AFVerifierKBBound.kbType_lt_omegaCK
#print axioms AFVerifierKBBound.common_bound
#print axioms AFVerifierKBBound.authenticated_table_common_bound
