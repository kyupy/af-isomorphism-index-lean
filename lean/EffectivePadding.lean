import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.List.Lex
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Hom.Lex

/-!
# Effective ordinal codes for the AF padding

An exponent is a lexicographically ordered triple of naturals. A term consists of an
exponent and a natural number storing the positive coefficient minus one. A code is a
list of terms whose exponents decrease strictly. The data and comparison are effective;
ordinal evaluation is only used to certify their mathematical meaning.
-/

namespace AFEffectivePadding

open Ordinal
open scoped Ordinal

abbrev Exp := ℕ ×ₗ (ℕ ×ₗ ℕ)
abbrev Term := Exp ×ₗ ℕ
abbrev Raw := List Term

def exponent (a b c : ℕ) : Exp := toLex (a, toLex (b,c))
def term (a b c k : ℕ) : Term := toLex (exponent a b c, k)

def Valid (l : Raw) : Prop := l.Pairwise (fun x y ↦ (ofLex y).1 < (ofLex x).1)
instance (l : Raw) : Decidable (Valid l) := inferInstanceAs (Decidable (l.Pairwise _))
abbrev Code := {l : Raw // Valid l}

/-- Domain test and comparison, on data alone and without ordinal arithmetic. -/
def accept (l : Raw) : Bool := decide (Valid l)
def smaller (x y : Raw) : Bool := decide (x < y)

theorem accept_iff (l : Raw) : accept l = true ↔ Valid l := by simp [accept]
theorem smaller_iff (x y : Raw) : smaller x y = true ↔ x < y := by simp [smaller]

/-- This derives the order type rather than identifying a triple with an ordinal by fiat. -/
theorem exp_orderType : typeLT Exp = (ω : Ordinal.{0}) ^ (3 : ℕ) := by
  simp only [Exp, type_lt_prod_lex, type_nat_lt]
  rw [pow_succ, pow_succ, pow_one]

noncomputable def rank (x : Exp) : Ordinal.{0} := typein (α := Exp) LT.lt x

theorem rank_lt_iff {x y : Exp} : rank x < rank y ↔ x < y := typein_lt_typein (α := Exp) LT.lt
theorem rank_bound (x : Exp) : rank x < (ω : Ordinal.{0}) ^ (3 : ℕ) :=
  (typein_lt_type (α := Exp) LT.lt x).trans_eq exp_orderType

abbrev cap : Ordinal.{0} := (ω : Ordinal.{0}) ^ (3 : ℕ)
noncomputable abbrev W : Ordinal.{0} := (ω : Ordinal.{0}) ^ cap

noncomputable def eval : Raw → Ordinal.{0}
  | [] => 0
  | a :: l => ω ^ rank (ofLex a).1 * (((ofLex a).2 + 1 : ℕ) : Ordinal) + eval l

private def Below (b : Ordinal.{0}) (l : Raw) : Prop :=
  ∀ t ∈ l, rank (ofLex t).1 < b

private theorem eval_lt {l : Raw} (hv : Valid l) {b : Ordinal.{0}} (hb : Below b l) :
    eval l < ω ^ b := by
  induction l generalizing b with
  | nil => exact opow_pos _ omega0_pos
  | cons a l ih =>
    have ha := List.pairwise_cons.mp hv
    exact opow_mul_add_lt_opow (natCast_lt_omega0 _)
      (ih ha.2 (fun t ht ↦ rank_lt_iff.mpr (ha.1 t ht)))
      (hb a List.mem_cons_self)

theorem eval_bound (l : Code) : eval l.val < W :=
  eval_lt l.property (fun t _ ↦ rank_bound (ofLex t).1)

private theorem leading_le (a : Term) (l : Raw) : ω ^ rank (ofLex a).1 ≤ eval (a :: l) := by
  apply le_trans ?_ (le_self_add : _ ≤ _ + eval l)
  have h : (1 : Ordinal.{0}) ≤ (((ofLex a).2 + 1 : ℕ) : Ordinal) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  simpa only [mul_one] using (mul_le_mul_right h (ω ^ rank (ofLex a).1))

private theorem strict_on_valid {l m : Raw} (hl : Valid l) (hm : Valid m) (h : l < m) :
    eval l < eval m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (lt_irrefl _ h).elim
    | cons a m => exact (opow_pos _ omega0_pos).trans_le (leading_le a m)
  | cons a l ih =>
    cases m with
    | nil => exact nomatch h
    | cons b m =>
      have ha := List.pairwise_cons.mp hl
      have hb := List.pairwise_cons.mp hm
      rcases List.cons_lt_cons_iff.mp h with hhead | ⟨hab, htail⟩
      · rcases (Prod.Lex.lt_iff.mp hhead) with hexp | ⟨he, hc⟩
        · exact (opow_mul_add_lt_opow (natCast_lt_omega0 _)
            (eval_lt ha.2 (fun t ht ↦ rank_lt_iff.mpr (ha.1 t ht)))
            (rank_lt_iff.mpr hexp)).trans_le (leading_le b m)
        · have hcoef : ((((ofLex a).2+1 : ℕ) : Ordinal.{0})) <
              ((((ofLex b).2+1 : ℕ) : Ordinal.{0})) := by exact_mod_cast Nat.succ_lt_succ hc
          have hh := opow_mul_add_lt_opow_mul
            (eval_lt ha.2 (fun t ht ↦ rank_lt_iff.mpr (ha.1 t ht))) hcoef
          rw [he] at hh
          simpa only [eval, he] using hh.trans_le (le_self_add (b := eval m))
      · subst b
        exact add_lt_add_right (ih ha.2 hb.2 htail) _

theorem eval_strictMono : StrictMono (fun x : Code ↦ eval x.val) :=
  fun x y h ↦ strict_on_valid x.property y.property h

theorem smaller_correct (x y : Code) :
    smaller x.val y.val = true ↔ eval x.val < eval y.val :=
  (smaller_iff _ _).trans (eval_strictMono.lt_iff_lt).symm


/-- Every ordinal below the cap has a canonical finite name. Recursion splits off
the positive leading coefficient and calls the induction hypothesis on the remainder. -/
private theorem represent (o : Ordinal.{0}) : ∀ b ≤ cap, o < ω ^ b →
    ∃ l : Raw, Valid l ∧ Below b l ∧ eval l = o := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro b hb ho
    by_cases hz : o = 0
    · subst o
      refine ⟨[], List.Pairwise.nil, ?_, rfl⟩
      intro t ht
      simp at ht
    let e := log ω o
    have he : e < b := (lt_opow_iff_log_lt one_lt_omega0 hz).1 ho
    have hex : e < typeLT Exp := (he.trans_le hb).trans_eq exp_orderType.symm
    obtain ⟨x, hx⟩ := typein_surj (α := Exp) LT.lt hex
    change rank x = e at hx
    let p : Ordinal.{0} := ω ^ e
    obtain ⟨n, hn⟩ := lt_omega0.mp (div_opow_log_lt o one_lt_omega0)
    change o / p = (n : Ordinal) at hn
    cases n with
    | zero =>
      have hp := div_opow_log_pos ω hz
      change 0 < o / p at hp
      simp [hn] at hp
    | succ k =>
      obtain ⟨l, hl, hbl, heval⟩ := ih (o % p) (mod_opow_log_lt_self ω hz)
        e (he.le.trans hb) (Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero))
      let t : Term := toLex (x,k)
      refine ⟨t :: l, List.pairwise_cons.mpr ⟨?_, hl⟩, ?_, ?_⟩
      · intro z hzmem
        exact rank_lt_iff.mp ((hbl z hzmem).trans_eq hx.symm)
      · intro z hzmem
        rcases List.mem_cons.mp hzmem with rfl | hmem
        · exact hx.trans_lt he
        · exact (hbl z hmem).trans he
      · change ω ^ rank x * ((k + 1 : ℕ) : Ordinal) + eval l = o
        rw [hx, heval, ← hn]
        exact Ordinal.div_add_mod _ _

noncomputable def denote (l : Code) : Set.Iio W := ⟨eval l.val, eval_bound l⟩

theorem denote_surjective : Function.Surjective denote := by
  intro o
  obtain ⟨l, hl, _, h⟩ := represent o.val cap le_rfl o.property
  exact ⟨⟨l, hl⟩, Subtype.ext h⟩

/-- The valid finite codes, ordered by the executable lexicographic comparator,
are order-isomorphic to exactly the ordinals less than ω^(ω³). -/
noncomputable def codeOrderIso : Code ≃o Set.Iio W :=
  StrictMono.orderIsoOfSurjective denote (fun _ _ h ↦ eval_strictMono h) denote_surjective

instance : WellFoundedLT Code :=
  codeOrderIso.toRelIsoLT.toRelEmbedding.wellFounded wellFounded_lt

theorem code_orderType : typeLT Code = W :=
  (codeOrderIso.trans Ordinal.ToType.mk).ordinalType_congr.trans (type_toType W)


/-- Supply arithmetic encoders for the lexicographic type synonym. -/
instance instLexEncodable (α : Type*) [Encodable α] : Encodable (Lex α) :=
  Encodable.ofEquiv α ofLex

/-- With a computably presented input, these functions are ordinary Lean programs
on naturals. Failed decodes (including malformed normal forms) are rejected. -/
def natDomain (α : Type*) [Encodable α] (n : ℕ) : Bool :=
  (Encodable.decode₂ α n).isSome

def natSmaller (α : Type*) [Encodable α] [LT α] [DecidableLT α] (n m : ℕ) : Bool :=
  match Encodable.decode₂ α n, Encodable.decode₂ α m with
  | some x, some y => decide (x < y)
  | _, _ => false

theorem natDomain_correct (α : Type*) [Encodable α] (n : ℕ) :
    natDomain α n = true ↔ n ∈ Set.range (Encodable.encode : α → ℕ) := by
  simp [natDomain, Option.isSome_iff_ne_none, Encodable.decode₂_ne_none_iff]

theorem natSmaller_correct {α : Type*} [Encodable α] [LT α] [DecidableLT α] (x y : α) :
    natSmaller α (Encodable.encode x) (Encodable.encode y) = true ↔ x < y := by
  simp [natSmaller, Encodable.decode₂_encode]

/-- Effective representation of W·(1+L). The sum tags the extra least block.
The first coordinate of the product picks the block; the second picks the point. -/
abbrev Padded (L : Type) := (Unit ⊕ₗ L) ×ₗ Code

def padPoint {L : Type} (x : L) : Padded L :=
  toLex (toLex (Sum.inr x), ⟨[], List.Pairwise.nil⟩)

theorem padPoint_strictMono {L : Type} [LinearOrder L] :
    StrictMono (@padPoint L) := by
  intro x y h
  apply Prod.Lex.lt_iff.mpr
  exact .inl (Sum.Lex.inr h)

theorem padded_wf_iff (L : Type) [LinearOrder L] :
    WellFoundedLT (Padded L) ↔ WellFoundedLT L := by
  constructor
  · intro h
    exact padPoint_strictMono.wellFoundedLT
  · intro h
    infer_instance

theorem padded_orderType (L : Type) [LinearOrder L] [WellFoundedLT L] :
    typeLT (Padded L) = W * (1 + typeLT L) := by
  simp only [Padded, type_lt_prod_lex, code_orderType, type_lt_sum_lex,
    type_eq_one_of_unique (fun a b : Unit ↦ a < b)]

/-- Padding preserves isomorphisms. No well-order assumption on the input. -/
def paddedCongr {L K : Type} [LinearOrder L] [LinearOrder K] (f : L ≃o K) :
    Padded L ≃o Padded K :=
  Prod.Lex.prodLexCongr (OrderIso.sumLexCongr (OrderIso.refl _) f) (OrderIso.refl _)

/-- The padded domain and the padded strict order are decided uniformly. -/
def paddedNatDomain (L : Type) [Encodable L] : ℕ → Bool := natDomain (Padded L)
def paddedNatSmaller (L : Type) [Encodable L] [LinearOrder L] : ℕ → ℕ → Bool :=
  natSmaller (Padded L)

theorem paddedNatDomain_correct (L : Type) [Encodable L] (n : ℕ) :
    paddedNatDomain L n = true ↔ n ∈ Set.range (Encodable.encode : Padded L → ℕ) :=
  natDomain_correct _ _

theorem paddedNatSmaller_correct {L : Type} [Encodable L] [LinearOrder L] (x y : Padded L) :
    paddedNatSmaller L (Encodable.encode x) (Encodable.encode y) = true ↔ x < y :=
  natSmaller_correct x y

-- These execute the actual comparators at compile time. Coefficient fields start at zero.
#guard accept [term 1 0 0 0, term 0 99 0 4]
#guard !(accept [term 0 0 1 0, term 0 0 1 3])
#guard smaller [term 0 0 2 0] [term 0 0 2 0, term 0 0 0 0]
#guard smaller [term 0 0 2 0, term 0 0 1 9] [term 0 0 2 1]
#guard smaller [term 0 1 99 2] [term 1 0 0 0]
#guard paddedNatDomain ℕ (Encodable.encode (padPoint 1))
#guard paddedNatSmaller ℕ (Encodable.encode (padPoint 1)) (Encodable.encode (padPoint 2))
#guard !(paddedNatSmaller ℕ (Encodable.encode (padPoint 2)) (Encodable.encode (padPoint 2)))

#print axioms smaller_correct
#print axioms codeOrderIso
#print axioms code_orderType
#print axioms padded_wf_iff
#print axioms padded_orderType
#print axioms paddedCongr
#print axioms paddedNatDomain_correct
#print axioms paddedNatSmaller_correct

end AFEffectivePadding
