import AFDecisionTableAuth
import AFAnalyticBoundTree

/-! Exact bounded ordinary decision-table adapter for the synchronized
analytic bounding tree. The analytic membership component is an explicit
extra prefix verifier; no universal total run or ordinal embedding is
implemented here. -/
namespace AFAnalyticDecisionTable

open AFDecisionTableAuth

abbrev ExtraPrefix := ℕ → List ℕ → Bool

/-- `extra` is the supplied lightface witness-prefix component. Its branch
must use the same full tape as decision-table authentication. -/
def witnessTest (extra : ExtraPrefix) (e : ℕ) (s : List ℕ) : Bool :=
  AFAnalyticPrefix.accept (reject e) s && extra e s

def checks (extra : ExtraPrefix) : AFAnalyticBoundTree.Checks :=
  ⟨witnessTest extra, domainOK, beforeOK⟩

def PrefixClosed (extra : ExtraPrefix) : Prop :=
  ∀ e s t, extra e (s ++ t) = true → extra e s = true

def ExtraBranch (extra : ExtraPrefix) (e : ℕ) (z : Oracle) : Prop :=
  ∀ n, extra e (AFAnalyticPrefix.initial z n) = true

/-- The precise compatibility needed when tracks 4 and 5 are filled with
authenticating fuels. These four tracks are the unmodified core. -/
def SameCore (u v : Oracle) : Prop :=
  ∀ tag input, tag < 4 → atTrack u tag input = atTrack v tag input

def CoreInvariant (extra : ExtraPrefix) : Prop :=
  ∀ e u v, SameCore u v → (ExtraBranch extra e u ↔ ExtraBranch extra e v)

theorem witnessTest_prefixClosed {extra : ExtraPrefix} (hpre : PrefixClosed extra) :
    PrefixClosed (witnessTest extra) := by
  intro e s t h
  obtain ⟨ha,he⟩ := (Bool.and_eq_true _ _).mp h
  have ha' := AFAnalyticPrefix.accept_take (reject e) ha s.length
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at ha'
  exact (Bool.and_eq_true _ _).mpr ⟨ha', hpre e s t he⟩

theorem primrec_checks {extra : ExtraPrefix} (hp : Primrec₂ extra) :
    AFAnalyticBoundTree.PRChecks (checks extra) :=
  ⟨Primrec.and.comp accept_prim hp, domainOK_prim, beforeOK_prim⟩

theorem computable_checks {extra : ExtraPrefix} (hc : Computable₂ extra) :
    AFAnalyticBoundTree.ComputableChecks (checks extra) := by
  refine ⟨?_, domainOK_prim.to_comp, beforeOK_prim.to_comp⟩
  have hAnd : Computable₂ (· && ·) := Primrec₂.to_comp Primrec.and
  exact hAnd.comp accept_prim.to_comp hc

theorem primrec_accepts {extra : ExtraPrefix} (hp : Primrec₂ extra) :
    Primrec (AFAnalyticBoundTree.accepts (checks extra)) :=
  AFAnalyticBoundTree.primrec_accepts (primrec_checks hp)

theorem computable_accepts {extra : ExtraPrefix} (hc : Computable₂ extra) :
    Computable (AFAnalyticBoundTree.accepts (checks extra)) :=
  AFAnalyticBoundTree.computable_accepts (computable_checks hc)

/-- There is no separate witness stream used for the authentication:
one branch meets both the ordinary bounded test and the extra analytic test. -/
theorem witness_iff (extra : ExtraPrefix) (e : ℕ) (z : Oracle) :
    AFAnalyticBoundTree.Witness (checks extra) e z ↔
      AFAnalyticPrefix.Branch (reject e) z ∧ ExtraBranch extra e z := by
  constructor
  · intro h
    exact ⟨fun n => ((Bool.and_eq_true _ _).mp (h n)).1,
      fun n => ((Bool.and_eq_true _ _).mp (h n)).2⟩
  · rintro ⟨ha,he⟩ n
    exact (Bool.and_eq_true _ _).mpr ⟨ha n, he n⟩

theorem authentic_of_witness {extra : ExtraPrefix} {e : ℕ} {z : Oracle}
    (h : AFAnalyticBoundTree.Witness (checks extra) e z) : Authenticated e z :=
  authenticated_of_branch e z ((witness_iff extra e z).mp h).1

/-- To add ordinary execution fuel to an already authentic extra witness,
invariance of its branch semantics on the four preserved tracks suffices.
Prefix-test answers on individual short prefixes need not be invariant. -/
theorem exists_witness_iff {extra : ExtraPrefix} (hinv : CoreInvariant extra) (e : ℕ) :
    (∃ w, AFAnalyticBoundTree.Witness (checks extra) e w) ↔
      ∃ z, Authenticated e z ∧ ExtraBranch extra e z := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, authentic_of_witness hw, ((witness_iff extra e w).mp hw).2⟩
  · rintro ⟨z, hz, he⟩
    obtain ⟨w, hcore, hw⟩ := (authenticated_iff_exists_branch e z).mp hz
    exact ⟨w, (witness_iff extra e w).mpr ⟨hw, (hinv e w z hcore).mpr he⟩⟩

/-- Comparison uses the directed ordinary code on `Nat.pair a b`.
Only authenticated nonzero ones count as positives. -/
def TablePoint (z : Oracle) := {a : ℕ // atTrack z 0 a ≠ 0}

def TableBefore (z : Oracle) (a b : TablePoint z) : Prop :=
  atTrack z 1 (Nat.pair a.val b.val) ≠ 0

theorem domain_iff (extra : ExtraPrefix) (e : ℕ) (z : Oracle) (h : Authenticated e z) (a : ℕ) :
    (∃ fuel, (checks extra).domain e a fuel = true) ↔ atTrack z 0 a ≠ 0 :=
  domain_positive e z h a

def pointEquiv (extra : ExtraPrefix) (e : ℕ) (z : Oracle) (h : Authenticated e z) :
    AFAnalyticBoundTree.Point (checks extra) e ≃ TablePoint z where
  toFun a := ⟨a.val, (domain_iff extra e z h a.val).mp a.property⟩
  invFun a := ⟨a.val, (domain_iff extra e z h a.val).mpr a.property⟩
  left_inv := by rintro ⟨_,_⟩; rfl
  right_inv := by rintro ⟨_,_⟩; rfl

theorem before_iff (extra : ExtraPrefix) (e : ℕ) (z : Oracle) (h : Authenticated e z)
    (a b : AFAnalyticBoundTree.Point (checks extra) e) :
    AFAnalyticBoundTree.DescLT (checks extra) e a b ↔
      TableBefore z (pointEquiv extra e z h a) (pointEquiv extra e z h b) :=
  before_positive e z h a.val b.val

def orderRelIso (extra : ExtraPrefix) (e : ℕ) (z : Oracle) (h : Authenticated e z) :
    AFAnalyticBoundTree.DescLT (checks extra) e ≃r TableBefore z where
  toEquiv := pointEquiv extra e z h
  map_rel_iff' := fun {a b} => (before_iff extra e z h a b).symm

theorem wellFounded_iff (extra : ExtraPrefix) (e : ℕ) (z : Oracle) (h : Authenticated e z) :
    WellFounded (AFAnalyticBoundTree.DescLT (checks extra) e) ↔
      WellFounded (TableBefore z) := by
  constructor
  · intro hWF
    exact (hWF.onFun (f := (pointEquiv extra e z h).symm)).mono (fun a b hab =>
      (before_iff extra e z h _ _).mpr
        (by simpa only [Equiv.apply_symm_apply] using hab))
  · intro hWF
    exact (hWF.onFun (f := pointEquiv extra e z h)).mono
      (fun a b hab => (before_iff extra e z h a b).mp hab)

/-- This is the exact hypothesis consumed by the existing rank and
pathlessness wrapper. Only witnessed authentic tables must be well-founded. -/
theorem member_wf {extra : ExtraPrefix}
    (hTable : ∀ e z, Authenticated e z → ExtraBranch extra e z → WellFounded (TableBefore z))
    (e : ℕ) (z : Oracle) (h : AFAnalyticBoundTree.Witness (checks extra) e z) :
    WellFounded (AFAnalyticBoundTree.DescLT (checks extra) e) :=
  (wellFounded_iff extra e z (authentic_of_witness h)).mpr <|
    hTable e z (authentic_of_witness h) ((witness_iff extra e z).mp h).2

theorem no_branch_of_table_wf {extra : ExtraPrefix} (hpre : PrefixClosed extra)
    (hTable : ∀ e z, Authenticated e z → ExtraBranch extra e z → WellFounded (TableBefore z)) :
    ¬ AFKleeneBrouwer.HasBranch (AFAnalyticBoundTree.tree (checks extra)
      (witnessTest_prefixClosed hpre)) :=
  AFAnalyticBoundTree.no_branch (checks extra) (witnessTest_prefixClosed hpre) (member_wf hTable)

end AFAnalyticDecisionTable

#print axioms AFAnalyticDecisionTable.primrec_accepts
#print axioms AFAnalyticDecisionTable.computable_accepts
#print axioms AFAnalyticDecisionTable.exists_witness_iff
#print axioms AFAnalyticDecisionTable.orderRelIso
#print axioms AFAnalyticDecisionTable.wellFounded_iff
#print axioms AFAnalyticDecisionTable.no_branch_of_table_wf
