import RecoveredUniformFamily
import AFSyntheticKBOrder
import AFOmegaSum

/-! Executable input bridge for the recovered AF family. The synchronized
Kleene–Brouwer order and its coded ω-sum are actual AF order programs.
This file verifies order transport and the well-foundedness half of the
input contract; it does not prove the positive Harrison isomorphism. -/
namespace AFRecoveredOmegaKB

open AFRecoveredUniformFamily

/-- The strict relation underlying the recovered linear-order instance. -/
def RawBefore (P : OrderProgram) (a b : Point P) : Prop :=
  P.before a.index b.index = true

/-- Identify actual recovered points with the accepted subtypes of the raw
omega code, preserving natural names in both directions. -/
def acceptedEquiv (P : OrderProgram) : Point P ≃ AFOmegaSum.Point P.accepts where
  toFun x := ⟨x.index, x.valid⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv := by rintro ⟨_, _⟩; rfl
  right_inv := by rintro ⟨_, _⟩; rfl

theorem correct_of_raw (P : OrderProgram)
    (h : AFOmegaSum.Correct P.accepts P.before) : Correct P where
  irrefl a := h.irrefl (acceptedEquiv P a)
  trans a b c := h.trans (acceptedEquiv P a) (acceptedEquiv P b) (acceptedEquiv P c)
  trichotomous a b := by
    rcases h.trichotomous (acceptedEquiv P a) (acceptedEquiv P b) with hab | heq | hba
    · exact Or.inl hab
    · exact Or.inr (Or.inl ((acceptedEquiv P).injective heq))
    · exact Or.inr (Or.inr hba)

theorem raw_of_correct (P : OrderProgram) (h : Correct P) :
    AFOmegaSum.Correct P.accepts P.before where
  irrefl a := h.irrefl ((acceptedEquiv P).symm a)
  trans a b c := h.trans ((acceptedEquiv P).symm a) ((acceptedEquiv P).symm b)
    ((acceptedEquiv P).symm c)
  trichotomous a b := by
    rcases h.trichotomous ((acceptedEquiv P).symm a) ((acceptedEquiv P).symm b)
      with hab | heq | hba
    · exact Or.inl hab
    · exact Or.inr (Or.inl ((acceptedEquiv P).symm.injective heq))
    · exact Or.inr (Or.inr hba)

theorem wellFounded_raw_iff (P : OrderProgram) :
    WellFounded (RawBefore P) ↔ WellFounded (@AFOmegaSum.Before P.before P.accepts) :=
  ⟨fun h => h.onFun (f := (acceptedEquiv P).symm),
    fun h => h.onFun (f := acceptedEquiv P)⟩

/-- Build the ω-sum while remaining in the exact recovered OrderProgram
interface. Its two computational fields are the verified pairing code. -/
def omegaProgram (P : OrderProgram) : OrderProgram where
  accepts := AFOmegaSum.acceptsOmega P.accepts
  before := AFOmegaSum.beforeOmega P.before

theorem omega_correct (P : OrderProgram) (h : Correct P) : Correct (omegaProgram P) :=
  correct_of_raw _ (AFOmegaSum.correctOmega (raw_of_correct P h))

theorem omega_wf_iff (P : OrderProgram) :
    WellFounded (RawBefore (omegaProgram P)) ↔ WellFounded (RawBefore P) :=
  (wellFounded_raw_iff _).trans <|
    (AFOmegaSum.wellFounded_iff P.accepts P.before).trans (wellFounded_raw_iff P).symm

/-- Lexicographic decoding in the actual recovered accepted-point types. -/
def omegaEquiv (P : OrderProgram) : Point (omegaProgram P) ≃ ℕ × Point P :=
  (acceptedEquiv (omegaProgram P)).trans <|
    (AFOmegaSum.equiv P.accepts).trans <|
      Equiv.prodCongr (Equiv.refl ℕ) (acceptedEquiv P).symm

/-- This order isomorphism uses the existing recovered linear-order
instances, not alternative orders on the point records. -/
def omegaAcceptedOrderIso (P : OrderProgram)
    [Fact (Correct P)] [Fact (Correct (omegaProgram P))] :
    Point (omegaProgram P) ≃o (ℕ ×ₗ Point P) :=
  OrderIso.ofRelIsoLT
    { toEquiv := (omegaEquiv P).trans toLex
      map_rel_iff' := by
        intro a b
        change toLex (omegaEquiv P a) < toLex (omegaEquiv P b) ↔ RawBefore (omegaProgram P) a b
        rw [Prod.Lex.toLex_lt_toLex]
        have h := AFOmegaSum.beforeOmega_iff P.accepts P.before
          (acceptedEquiv (omegaProgram P) a) (acceptedEquiv (omegaProgram P) b)
        rw [Prod.lex_def] at h
        exact h.symm }

variable (T K : AFKleeneBrouwer.Tree)

/-- The synthetic synchronized KB comparator without any change to its
names, wrapped as the exact AF input program. -/
def baseProgram : OrderProgram :=
  ⟨(AFSyntheticKBOrder.program T K).accepts, (AFSyntheticKBOrder.program T K).before⟩

theorem base_correct : Correct (baseProgram T K) :=
  correct_of_raw _ {
    irrefl := (AFSyntheticKBOrder.program_correct T K).irrefl
    trans := (AFSyntheticKBOrder.program_correct T K).trans
    trichotomous := (AFSyntheticKBOrder.program_correct T K).trichotomous }

/-- The recovered base order is precisely the KB order of the synchronized
tree, including its canonical node decoding. -/
def baseNodeRelIso :
    RawBefore (baseProgram T K) ≃r
      (fun a b : AFKleeneBrouwer.Node (AFSyntheticKBOrder.syntheticTree T K) =>
        AFKleeneBrouwer.Lt a.val b.val) :=
  { toEquiv := (acceptedEquiv (baseProgram T K)).trans (AFSyntheticKBOrder.nodeEquiv _)
    map_rel_iff' := by
      intro a b
      exact (AFSyntheticKBOrder.before_iff (AFSyntheticKBOrder.syntheticTree T K)
        (acceptedEquiv (baseProgram T K) a) (acceptedEquiv (baseProgram T K) b)).symm }

theorem base_wf_exact (hK : AFKleeneBrouwer.HasBranch K) :
    WellFounded (RawBefore (baseProgram T K)) ↔ ¬ AFKleeneBrouwer.HasBranch T :=
  (wellFounded_raw_iff _).trans (AFSyntheticKBOrder.wf_exact T K hK)

/-- Production of the actual AF input uses the natural-number ω-sum. -/
def program : OrderProgram := omegaProgram (baseProgram T K)

theorem program_correct : Correct (program T K) :=
  omega_correct _ (base_correct T K)

/-- Specialize the accepted-order transport to the exact program below. -/
def programOrderIso :
    letI : Fact (Correct (baseProgram T K)) := ⟨base_correct T K⟩
    letI : Fact (Correct (program T K)) := ⟨program_correct T K⟩
    Point (program T K) ≃o (ℕ ×ₗ Point (baseProgram T K)) := by
  letI : Fact (Correct (baseProgram T K)) := ⟨base_correct T K⟩
  letI : Fact (Correct (omegaProgram (baseProgram T K))) := ⟨program_correct T K⟩
  exact omegaAcceptedOrderIso (baseProgram T K)

theorem wf_exact (hK : AFKleeneBrouwer.HasBranch K) :
    WellFounded (RawBefore (program T K)) ↔ ¬ AFKleeneBrouwer.HasBranch T :=
  (omega_wf_iff _).trans (base_wf_exact T K hK)

/-- Uniform recovered AF family; the reference still needs to be supplied
with the separate positive-input isomorphism part of the source contract. -/
def family (K : AFKleeneBrouwer.Tree) (trees : ℕ → AFKleeneBrouwer.Tree) :
    AFRecoveredUniformFamily.Family where
  program i := program (trees i) K
  correct i := program_correct (trees i) K

/-- Well-foundedness contract stated directly on the recovered AF Input
type, using the recovered order instance on that family's actual points. -/
theorem family_wf_exact (K : AFKleeneBrouwer.Tree) (trees : ℕ → AFKleeneBrouwer.Tree)
    (hK : AFKleeneBrouwer.HasBranch K) (i : ℕ) :
    WellFounded ((· < ·) : Input (family K trees) i → Input (family K trees) i → Prop) ↔
      ¬ AFKleeneBrouwer.HasBranch (trees i) :=
  wf_exact (trees i) K hK

end AFRecoveredOmegaKB

#print axioms AFRecoveredOmegaKB.omegaAcceptedOrderIso
#print axioms AFRecoveredOmegaKB.baseNodeRelIso
#print axioms AFRecoveredOmegaKB.programOrderIso
#print axioms AFRecoveredOmegaKB.program_correct
#print axioms AFRecoveredOmegaKB.family_wf_exact
