import AFAnalyticTreeRank
import KleeneBrouwer
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Range
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-! A single decidable tree combines a natural order-code index, a witness
stream for membership, and a descending-name stream. Two finite fuels in
each digit certify its domain membership and comparison with the preceding
name. Partial interpreters are never executed without their supplied bound. -/
namespace AFAnalyticBoundTree

open scoped Ordinal

structure Checks where
  witness : ℕ → List ℕ → Bool
  domain : ℕ → ℕ → ℕ → Bool
  before : ℕ → ℕ → ℕ → ℕ → Bool

/-- Accepted names, with no inherited numerical order on the name type. -/
structure Point (C : Checks) (e : ℕ) where
  val : ℕ
  property : ∃ fuel, C.domain e val fuel = true

def DescLT (C : Checks) (e : ℕ) (a b : Point C e) : Prop :=
  ∃ fuel, C.before e a.val b.val fuel = true

def pack (w name df ef : ℕ) : ℕ := Nat.pair w (Nat.pair name (Nat.pair df ef))
def wit (k : ℕ) := (Nat.unpair k).1
def name (k : ℕ) := (Nat.unpair (Nat.unpair k).2).1
def domainFuel (k : ℕ) := (Nat.unpair (Nat.unpair (Nat.unpair k).2).2).1
def edgeFuel (k : ℕ) := (Nat.unpair (Nat.unpair (Nat.unpair k).2).2).2

@[simp] theorem wit_pack (w a d f : ℕ) : wit (pack w a d f) = w := by
  simp [wit, pack]
@[simp] theorem name_pack (w a d f : ℕ) : name (pack w a d f) = a := by
  simp [name, pack]
@[simp] theorem domainFuel_pack (w a d f : ℕ) : domainFuel (pack w a d f) = d := by
  simp [domainFuel, pack]
@[simp] theorem edgeFuel_pack (w a d f : ℕ) : edgeFuel (pack w a d f) = f := by
  simp [edgeFuel, pack]

/-- Remember the most recent name and whether all previous tests passed. -/
abbrev State := Option ℕ × Bool

def localCheck (C : Checks) (e : ℕ) (previous : Option ℕ) (k : ℕ) : Bool :=
  C.domain e (name k) (domainFuel k) &&
    (previous.casesOn (motive := fun _ => Bool) true
      fun p => C.before e (name k) p (edgeFuel k))

def step (C : Checks) (e : ℕ) (state : State) (k : ℕ) : State :=
  (some (name k), state.2 && localCheck C e state.1 k)

def scan (C : Checks) (e : ℕ) (xs : List ℕ) : State :=
  xs.foldl (step C e) (none, true)

def accepts (C : Checks) : List ℕ → Bool
  | [] => true
  | e :: xs => C.witness e (xs.map wit) && (scan C e xs).2

@[simp] theorem scan_append_singleton (C : Checks) (e : ℕ) (xs : List ℕ) (k : ℕ) :
    scan C e (xs ++ [k]) = step C e (scan C e xs) k := by
  simp [scan, List.foldl_append]

private theorem scan_failure (C : Checks) (e : ℕ) (s : State) (xs : List ℕ) (h : s.2 = false) :
    (xs.foldl (step C e) s).2 = false := by
  induction xs generalizing s with
  | nil => exact h
  | cons k xs ih =>
    exact ih _ (by simp [step, h])

private theorem scan_prefix_of_true (C : Checks) (e : ℕ) (xs ys : List ℕ)
    (h : (scan C e (xs ++ ys)).2 = true) : (scan C e xs).2 = true := by
  cases hxs : (scan C e xs).2
  · change ((xs ++ ys).foldl (step C e) (none, true)).2 = true at h
    rw [List.foldl_append] at h
    exact Bool.noConfusion ((scan_failure C e (scan C e xs) ys hxs).symm.trans h)
  · rfl

theorem accepts_prefixClosed (C : Checks)
    (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true) :
    ∀ s t, accepts C (s ++ t) = true → accepts C s = true := by
  rintro (_ | ⟨e, xs⟩) ys h
  · rfl
  change (C.witness e ((xs ++ ys).map wit) && (scan C e (xs ++ ys)).2) = true at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h₁,h₂⟩
  rw [List.map_append] at h₁
  exact (Bool.and_eq_true _ _).mpr ⟨hw e _ _ h₁, scan_prefix_of_true C e xs ys h₂⟩

def tree (C : Checks)
    (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true) :
    AFKleeneBrouwer.Tree := ⟨accepts C, accepts_prefixClosed C hw⟩

def Witness (C : Checks) (e : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ n, C.witness e (AFKleeneBrouwer.wordPrefix w n) = true

private theorem prefix_cons (f : ℕ → ℕ) (n : ℕ) :
    AFKleeneBrouwer.wordPrefix f (n+1) =
      f 0 :: AFKleeneBrouwer.wordPrefix (fun i => f (i+1)) n := by
  simp [AFKleeneBrouwer.wordPrefix, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Nat.succ_eq_add_one]

private theorem prefix_map (f g : ℕ → ℕ) (n : ℕ) :
    (AFKleeneBrouwer.wordPrefix f n).map g =
      AFKleeneBrouwer.wordPrefix (fun i => g (f i)) n := by
  simp [AFKleeneBrouwer.wordPrefix, List.map_map, Function.comp_def]

/-- An infinite branch determines an index, a valid witness for that index,
and an actual infinite descent in that same index's certified order. -/
theorem branch_data (C : Checks)
    (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true)
    (h : AFKleeneBrouwer.HasBranch (tree C hw)) :
    ∃ e w, Witness C e w ∧ ∃ g : ℕ → Point C e, ∀ n, DescLT C e (g (n+1)) (g n) := by
  obtain ⟨f,hf⟩ := h
  let e := f 0
  let v := fun n => f (n+1)
  have ha (n : ℕ) : accepts C (e :: AFKleeneBrouwer.wordPrefix v n) = true := by
    rw [← prefix_cons f n]
    exact hf (n+1)
  have hscan (n : ℕ) : (scan C e (AFKleeneBrouwer.wordPrefix v n)).2 = true :=
    ((Bool.and_eq_true _ _).mp (ha n)).2
  have hlocal (n : ℕ) : localCheck C e (scan C e (AFKleeneBrouwer.wordPrefix v n)).1 (v n) = true := by
    have hh := hscan (n+1)
    rw [AFKleeneBrouwer.prefix_succ, scan_append_singleton] at hh
    exact ((Bool.and_eq_true _ _).mp hh).2
  have hdom (n : ℕ) : C.domain e (name (v n)) (domainFuel (v n)) = true :=
    ((Bool.and_eq_true _ _).mp (hlocal n)).1
  let g : ℕ → Point C e := fun n => ⟨name (v n), ⟨domainFuel (v n), hdom n⟩⟩
  refine ⟨e, (fun n => wit (v n)), ?_, g, ?_⟩
  · intro n
    rw [← prefix_map v wit]
    exact ((Bool.and_eq_true _ _).mp (ha n)).1
  · intro n
    have hh := hlocal (n+1)
    rw [AFKleeneBrouwer.prefix_succ, scan_append_singleton] at hh
    exact ⟨edgeFuel (v (n+1)), ((Bool.and_eq_true _ _).mp hh).2⟩

theorem no_branch (C : Checks)
    (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true)
    (correct : ∀ e w, Witness C e w → WellFounded (DescLT C e)) :
    ¬ AFKleeneBrouwer.HasBranch (tree C hw) := by
  intro h
  obtain ⟨e,w,hwit,g,hg⟩ := branch_data C hw h
  have hacc (a : Point C e) (ha : Acc (DescLT C e) a) :
      ∀ n, g n = a → False := by
    induction ha with
    | intro a _ ih =>
      intro n hn
      exact ih (g (n+1)) (hn ▸ hg n) (n+1) rfl
  exact hacc _ ((correct e w hwit).apply (g 0)) 0 rfl

section Slice

variable (C : Checks) (e : ℕ) [LT (Point C e)]
variable (certifies : ∀ a b : Point C e, a < b → DescLT C e a b)
variable (w : ℕ → ℕ)

/-- Choose a bounded positive certificate for each term and edge. This is
proof-side witness selection; it is not part of the executable checker. -/
noncomputable def sliceDigit (a : Point C e) (l : List (Point C e))
    (h : (a::l).Pairwise (· < ·)) : ℕ :=
  pack (w l.length) a.val (Nat.find a.property)
    (match l with
     | [] => 0
     | b :: _ => Nat.find (certifies a b ((List.pairwise_cons.mp h).1 b (by simp))))

/-- Encode the histories in the forward (extension-at-right) convention. -/
noncomputable def encodeHistory : (l : List (Point C e)) → l.Pairwise (· < ·) → List ℕ
  | [], _ => []
  | a :: l, h =>
    encodeHistory l (List.pairwise_cons.mp h).2 ++ [sliceDigit C e certifies w a l h]

private theorem encodeHistory_witness (l : List (Point C e)) (hl : l.Pairwise (· < ·)) :
    (encodeHistory C e certifies w l hl).map wit =
      AFKleeneBrouwer.wordPrefix w l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [encodeHistory, List.map_append, ih, List.length_cons, AFKleeneBrouwer.prefix_succ]
    simp [sliceDigit]

private theorem encodeHistory_prev (a : Point C e) (l : List (Point C e))
    (hl : (a::l).Pairwise (· < ·)) :
    (scan C e (encodeHistory C e certifies w (a::l) hl)).1 = some a.val := by
  rw [encodeHistory, scan_append_singleton]
  simp [step, sliceDigit]

private theorem encodeHistory_ok (l : List (Point C e)) (hl : l.Pairwise (· < ·)) :
    (scan C e (encodeHistory C e certifies w l hl)).2 = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [encodeHistory, scan_append_singleton]
    have hr := ih (List.pairwise_cons.mp hl).2
    cases l with
    | nil =>
      simpa [step, localCheck, sliceDigit, encodeHistory, scan] using Nat.find_spec a.property
    | cons b l =>
      rw [step, hr, encodeHistory_prev]
      simp [localCheck, sliceDigit]
      exact ⟨Nat.find_spec a.property, Nat.find_spec (certifies a b
        ((List.pairwise_cons.mp hl).1 b (by simp)))⟩

variable (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true)

/-- Actual accepted node at any source history, including the empty history. -/
noncomputable def slice (hwit : Witness C e w) (l : AFAnalyticTreeRank.History (Point C e)) :
    AFKleeneBrouwer.Node (tree C hw) :=
  ⟨e :: encodeHistory C e certifies w l.val l.property, by
    change (C.witness e ((encodeHistory C e certifies w l.val l.property).map wit) &&
      (scan C e (encodeHistory C e certifies w l.val l.property)).2) = true
    rw [encodeHistory_witness, hwit, encodeHistory_ok]
    rfl⟩

@[simp] theorem slice_empty (hwit : Witness C e w) :
    (slice C e certifies w hw hwit AFAnalyticTreeRank.empty).val = [e] := rfl

/-- Source children map to immediate children of the actual coded tree. -/
theorem slice_child (hwit : Witness C e w)
    {t s : AFAnalyticTreeRank.History (Point C e)}
    (h : AFAnalyticTreeRank.Child t s) :
    ∃ k, (slice C e certifies w hw hwit t).val =
      (slice C e certifies w hw hwit s).val ++ [k] := by
  obtain ⟨a, ha⟩ := h
  rcases t with ⟨t, ht⟩
  rcases s with ⟨s, hs⟩
  change t = a :: s at ha
  subst t
  exact ⟨sliceDigit C e certifies w a s ht, rfl⟩

end Slice

/-- One-digit extension relation on actual accepted nodes. -/
def NodeChild {U : AFKleeneBrouwer.Tree} (a b : AFKleeneBrouwer.Node U) : Prop :=
  ∃ k, a.val = b.val ++ [k]

theorem nodeChild_wf {U : AFKleeneBrouwer.Tree} (hp : ¬ AFKleeneBrouwer.HasBranch U) :
    WellFounded (@NodeChild U) :=
  ((AFKleeneBrouwer.wellFounded_iff_no_branch U).mpr hp).mono (by
    rintro a b ⟨k,hk⟩
    rw [hk]
    exact AFKleeneBrouwer.lt_append_singleton b.val k)

/-- If all witnessed member codes are well-orders, the actual accepted
tree root has rank strictly greater than every witnessed member order. -/
theorem typeLT_lt_root_rank (C : Checks)
    (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true)
    (correct : ∀ e w, Witness C e w → WellFounded (DescLT C e))
    (e : ℕ) [LinearOrder (Point C e)] [WellFoundedLT (Point C e)]
    (certifies : ∀ a b : Point C e, a < b → DescLT C e a b)
    (w : ℕ → ℕ) (hwit : Witness C e w) :
    letI := nodeChild_wf (no_branch C hw correct)
    typeLT (Point C e) <
      WellFounded.rank (@NodeChild (tree C hw)) ⟨[], rfl⟩ := by
  let _ := nodeChild_wf (no_branch C hw correct)
  let f := slice C e certifies w hw hwit
  have h := AFAnalyticTreeRank.typeLT_le_root_rank (r := @NodeChild (tree C hw)) f
    (fun {t s} h => show @NodeChild (tree C hw) (f t) (f s) from
      slice_child C e certifies w hw hwit h)
  have hs : @NodeChild (tree C hw) (f AFAnalyticTreeRank.empty) ⟨[], rfl⟩ := ⟨e, rfl⟩
  exact h.trans_lt (WellFounded.rank_lt_of_rel hs)

/-- This is the actual KB comparison on accepted nodes, rather than the
ambient numerical order on their codes. -/
def KBRel (U : AFKleeneBrouwer.Tree) (a b : AFKleeneBrouwer.Node U) : Prop :=
  AFKleeneBrouwer.Lt a.val b.val

theorem kb_wellOrder {U : AFKleeneBrouwer.Tree}
    (hn : ¬ AFKleeneBrouwer.HasBranch U) : IsWellOrder (AFKleeneBrouwer.Node U) (KBRel U) where
  wf := (AFKleeneBrouwer.wellFounded_iff_no_branch U).mpr hn
  trichotomous a b hab hba := by
    rcases AFKleeneBrouwer.lt_trichotomy a.val b.val with h | h | h
    · exact (hab h).elim
    · exact Subtype.ext h
    · exact (hba h).elim

/-- The strict common bound can be taken to be the ordinal type of the
actual pathless verifier's KB order. -/
theorem typeLT_lt_KB_type (C : Checks)
    (hw : ∀ e s t, C.witness e (s ++ t) = true → C.witness e s = true)
    (correct : ∀ e w, Witness C e w → WellFounded (DescLT C e))
    (e : ℕ) [LinearOrder (Point C e)] [WellFoundedLT (Point C e)]
    (certifies : ∀ a b : Point C e, a < b → DescLT C e a b)
    (w : ℕ → ℕ) (hwit : Witness C e w) :
    letI := kb_wellOrder (no_branch C hw correct)
    typeLT (Point C e) < Ordinal.type (KBRel (tree C hw)) := by
  let U := tree C hw
  let root : AFKleeneBrouwer.Node U := ⟨[],rfl⟩
  let _ := kb_wellOrder (no_branch C hw correct)
  let _ := nodeChild_wf (no_branch C hw correct)
  have hsim := AFAnalyticTreeRank.rank_le_of_simulation
    (r := @NodeChild U) (s := KBRel U) id (fun {a b} h => by
      obtain ⟨k,hk⟩ := h
      change AFKleeneBrouwer.Lt a.val b.val
      rw [hk]
      exact AFKleeneBrouwer.lt_append_singleton b.val k) root
  rw [WellFounded.rank_eq_typein (KBRel U)] at hsim
  exact (typeLT_lt_root_rank C hw correct e certifies w hwit).trans
    (hsim.trans_lt (Ordinal.typein_lt_type (KBRel U) root))

/-! Arithmetic complexity is a separate uniform condition on the three
input predicates. The order and witness-slice proofs do not strengthen it. -/

structure PRChecks (C : Checks) : Prop where
  witness : Primrec₂ C.witness
  domain : Primrec (fun p : ℕ × ℕ × ℕ => C.domain p.1 p.2.1 p.2.2)
  before : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => C.before p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem primrec_pack : Primrec (fun p : ℕ × ℕ × ℕ × ℕ =>
    pack p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec₂.natPair.comp Primrec.fst (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
    (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

theorem primrec_wit : Primrec wit := Primrec.fst.comp Primrec.unpair
private theorem pr_tail : Primrec (fun k => (Nat.unpair k).2) := Primrec.snd.comp Primrec.unpair
theorem primrec_name : Primrec name := primrec_wit.comp pr_tail
theorem primrec_domainFuel : Primrec domainFuel := primrec_wit.comp (pr_tail.comp pr_tail)
theorem primrec_edgeFuel : Primrec edgeFuel := pr_tail.comp (pr_tail.comp pr_tail)

abbrev StepArg := ℕ × State × ℕ
abbrev ScanArg := ℕ × List ℕ

private theorem pr_step {C : Checks} (h : PRChecks C) :
    Primrec (fun p : StepArg => step C p.1 p.2.1 p.2.2) := by
  have digit : Primrec (fun p : StepArg => p.2.2) := Primrec.snd.comp Primrec.snd
  have x := primrec_name.comp digit
  have d := primrec_domainFuel.comp digit
  have f := primrec_edgeFuel.comp digit
  have prev : Primrec (fun p : StepArg => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have ok : Primrec (fun p : StepArg => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have dom : Primrec (fun p : StepArg => C.domain p.1 (name p.2.2) (domainFuel p.2.2)) :=
    h.domain.comp (Primrec.fst.pair (x.pair d))
  have edge : Primrec₂ (fun (p : StepArg) old => C.before p.1 (name p.2.2) old (edgeFuel p.2.2)) :=
    (h.before.comp ((Primrec.fst.comp Primrec.fst).pair
      ((x.comp Primrec.fst).pair (Primrec.snd.pair (f.comp Primrec.fst))))).to₂
  exact (Primrec.option_some.comp x).pair
    (Primrec.and.comp ok (Primrec.and.comp dom
      (Primrec.option_casesOn prev (Primrec.const true) edge)))

private theorem pr_scan {C : Checks} (h : PRChecks C) :
    Primrec (fun p : ScanArg => scan C p.1 p.2) :=
  Primrec.list_foldl Primrec.snd (Primrec.const ((none, true) : State))
    ((pr_step h).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂

private theorem pr_map_wit : Primrec (fun p : ScanArg => p.2.map wit) :=
  Primrec.list_map Primrec.snd (primrec_wit.comp Primrec.snd).to₂

/-- The actual recursive checker is primitive recursive whenever all three
parameter checkers are uniformly primitive recursive. -/
theorem primrec_accepts {C : Checks} (h : PRChecks C) : Primrec (accepts C) := by
  have tail : Primrec (fun p : ScanArg => C.witness p.1 (p.2.map wit) && (scan C p.1 p.2).2) :=
    Primrec.and.comp (h.witness.comp Primrec.fst pr_map_wit) (Primrec.snd.comp (pr_scan h))
  exact (Primrec.list_casesOn Primrec.id (Primrec.const true)
    (tail.comp Primrec.snd).to₂).of_eq (fun l => by cases l <;> rfl)

structure ComputableChecks (C : Checks) : Prop where
  witness : Computable₂ C.witness
  domain : Computable (fun p : ℕ × ℕ × ℕ => C.domain p.1 p.2.1 p.2.2)
  before : Computable (fun p : ℕ × ℕ × ℕ × ℕ => C.before p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem PRChecks.toComputable {C : Checks} (h : PRChecks C) : ComputableChecks C :=
  ⟨h.witness.to_comp, h.domain.to_comp, h.before.to_comp⟩

private theorem c_step {C : Checks} (h : ComputableChecks C) :
    Computable (fun p : StepArg => step C p.1 p.2.1 p.2.2) := by
  have digit : Computable (fun p : StepArg => p.2.2) := Computable.snd.comp Computable.snd
  have x : Computable (fun p : StepArg => name p.2.2) := primrec_name.to_comp.comp digit
  have d : Computable (fun p : StepArg => domainFuel p.2.2) := primrec_domainFuel.to_comp.comp digit
  have f : Computable (fun p : StepArg => edgeFuel p.2.2) := primrec_edgeFuel.to_comp.comp digit
  have prev : Computable (fun p : StepArg => p.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have ok : Computable (fun p : StepArg => p.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have domArg : Computable (fun p : StepArg => (p.1, name p.2.2, domainFuel p.2.2)) :=
    Computable.pair Computable.fst (Computable.pair x d)
  have dom : Computable (fun p : StepArg => C.domain p.1 (name p.2.2) (domainFuel p.2.2)) :=
    (Computable.comp
      (f := fun p : ℕ × ℕ × ℕ => C.domain p.1 p.2.1 p.2.2)
      (g := fun p : StepArg => (p.1, name p.2.2, domainFuel p.2.2))
      h.domain domArg).of_eq (fun _ => rfl)
  have edgeArg : Computable (fun p : StepArg × ℕ =>
      (p.1.1, name p.1.2.2, p.2, edgeFuel p.1.2.2)) :=
    Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (x.comp Computable.fst) (Computable.pair Computable.snd (f.comp Computable.fst)))
  have edge : Computable₂ (fun (p : StepArg) old =>
      C.before p.1 (name p.2.2) old (edgeFuel p.2.2)) :=
    (Computable.comp
      (f := fun p : ℕ × ℕ × ℕ × ℕ => C.before p.1 p.2.1 p.2.2.1 p.2.2.2)
      (g := fun p : StepArg × ℕ => (p.1.1, name p.1.2.2, p.2, edgeFuel p.1.2.2))
      h.before edgeArg).to₂
  have branch : Computable (fun p : StepArg =>
      p.2.1.1.casesOn (motive := fun _ => Bool) true fun old => C.before p.1 (name p.2.2) old (edgeFuel p.2.2)) :=
    Computable.option_casesOn (σ := Bool) prev (Computable.const true) edge
  have andC : Computable₂ (· && ·) := Primrec₂.to_comp Primrec.and
  have closed : Computable (fun p : StepArg => localCheck C p.1 p.2.1.1 p.2.2) :=
    andC.comp dom branch
  have newName : Computable (fun p : StepArg => some (name p.2.2)) :=
    (Primrec.option_some.comp (primrec_name.comp (Primrec.snd.comp Primrec.snd))).to_comp
  exact newName.pair (andC.comp ok closed)

private theorem scan_take (C : Checks) (e : ℕ) (xs : List ℕ) (n : ℕ)
    (h : n ≤ xs.length) :
    (Nat.rec (motive := fun _ => State) (none, true)
        (fun i s => step C e s (xs[i]?.getD 0)) n) = scan C e (xs.take n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : n < xs.length := h
    change step C e
      (Nat.rec (motive := fun _ => State) (none, true)
        (fun i s => step C e s (xs[i]?.getD 0)) n) (xs[n]?.getD 0) =
        scan C e (xs.take (n+1))
    have htake := List.take_concat_get (l := xs) hi
    rw [List.concat_eq_append] at htake
    rw [ih hi.le, List.getElem?_eq_getElem hi, ← htake, scan_append_singleton]
    rfl

private theorem c_scan {C : Checks} (h : ComputableChecks C) :
    Computable (fun p : ScanArg => scan C p.1 p.2) := by
  let R := ScanArg × ℕ × State
  have elem : Computable (fun p : R => p.1.2[p.2.1]?.getD 0) :=
    Computable.option_getD
      (Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)) (Computable.const 0)
  have s : Computable₂ (fun (p : ScanArg) (q : ℕ × State) =>
      step C p.1 q.2 (p.2[q.1]?.getD 0)) :=
    ((c_step h).comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.snd).pair elem))).to₂
  refine (Computable.nat_rec (Computable.list_length.comp Computable.snd)
    (Computable.const ((none, true) : State)) s).of_eq ?_
  intro p
  simpa only [List.take_length] using scan_take C p.1 p.2 p.2.length le_rfl

/-- The same verifier preserves uniform computability even if the input
checkers are not supplied with primitive-recursive descriptions. -/
theorem computable_accepts {C : Checks} (h : ComputableChecks C) : Computable (accepts C) := by
  have tail : Computable (fun p : ScanArg => C.witness p.1 (p.2.map wit) && (scan C p.1 p.2).2) :=
    Primrec.and.to_comp.comp (h.witness.comp Computable.fst pr_map_wit.to_comp)
      (Computable.snd.comp (c_scan h))
  have run : Computable₂ (fun (xs : List ℕ) e => C.witness e (xs.tail.map wit) &&
      (scan C e xs.tail).2) :=
    (tail.comp (Computable.snd.pair (Primrec.list_tail.to_comp.comp Computable.fst))).to₂
  exact (Computable.option_casesOn Primrec.list_head?.to_comp (Computable.const true)
    run).of_eq (fun xs => by cases xs <;> rfl)

-- The finite checker uses fuel at the point of each obligation, not an
-- external interpreter. In particular the first packet's edge is ignored.
private def testChecks : Checks :=
  ⟨fun _ ws => ws.all (· == 7), fun e a d => d == e+a,
    fun _ a b d => decide (a<b) && (d == a+b)⟩
#guard accepts testChecks []
#guard accepts testChecks [4, pack 7 5 9 0, pack 7 3 7 8]
#guard !(accepts testChecks [4, pack 7 5 8 0])
#guard !(accepts testChecks [4, pack 7 5 9 0, pack 7 3 7 9])
#guard !(accepts testChecks [4, pack 7 5 9 0, pack 7 6 10 11])
#guard !(accepts testChecks [4, pack 6 5 9 0])

end AFAnalyticBoundTree

#print axioms AFAnalyticBoundTree.accepts_prefixClosed
#print axioms AFAnalyticBoundTree.branch_data
#print axioms AFAnalyticBoundTree.no_branch
#print axioms AFAnalyticBoundTree.slice_child
#print axioms AFAnalyticBoundTree.typeLT_lt_root_rank
#print axioms AFAnalyticBoundTree.typeLT_lt_KB_type
#print axioms AFAnalyticBoundTree.primrec_accepts
#print axioms AFAnalyticBoundTree.computable_accepts
