import KleeneBrouwer
import AFSynchronizedTrees
import Mathlib.Logic.Equiv.List

/-! Conditional model-independent tree-to-order program. The fixed side
tree must have a branch; no hypothesis deciding which inputs have branches
is used by the program. -/
namespace AFSyntheticKBOrder

open AFKleeneBrouwer

/-- Exactly the two raw fields consumed by the AF input interface. This
module has no dependency on an AF completion. -/
structure Program where
  accepts : ℕ → Bool
  before : ℕ → ℕ → Bool

abbrev Point (P : Program) := {n : ℕ // P.accepts n = true}

def Before (P : Program) (a b : Point P) : Prop := P.before a.val b.val = true

structure Correct (P : Program) : Prop where
  irrefl : ∀ a : Point P, ¬ Before P a a
  trans : ∀ a b c : Point P, Before P a b → Before P b c → Before P a c
  trichotomous : ∀ a b : Point P, Before P a b ∨ a = b ∨ Before P b a

/-- Canonical decoding is important: accepting arbitrary alternate names
could otherwise violate trichotomy on natural names. -/
def decodeWord : ℕ → Option (List ℕ) := Encodable.decode₂ (List ℕ)

@[simp] theorem decodeWord_encode (s : List ℕ) :
    decodeWord (Encodable.encode s) = some s :=
  Encodable.decode₂_encode s

theorem encode_of_decodeWord {n : ℕ} {s : List ℕ}
    (h : decodeWord n = some s) : Encodable.encode s = n :=
  Encodable.decode₂_eq_some.mp h

def codeTree (T : Tree) : Program where
  accepts n :=
    match decodeWord n with
    | none => false
    | some s => T.accepts s
  before a b :=
    match decodeWord a, decodeWord b with
    | some s, some t => AFKleeneBrouwer.before s t
    | _, _ => false

private theorem isSome_of_point (T : Tree) (x : Point (codeTree T)) :
    (decodeWord x.val).isSome := by
  cases h : decodeWord x.val with
  | none => exact False.elim (by simpa [codeTree,h] using x.property)
  | some s => simp

private def pointWord (T : Tree) (x : Point (codeTree T)) : List ℕ :=
  (decodeWord x.val).get (isSome_of_point T x)

private theorem pointWord_spec (T : Tree) (x : Point (codeTree T)) :
    decodeWord x.val = some (pointWord T x) :=
  Option.eq_some_of_isSome (isSome_of_point T x)

/-- The natural program's names decode to the actual nodes of the tree. -/
def toNode (T : Tree) (x : Point (codeTree T)) : Node T :=
  ⟨pointWord T x, by simpa [codeTree, pointWord_spec T x] using x.property⟩

def ofNode (T : Tree) (x : Node T) : Point (codeTree T) :=
  ⟨Encodable.encode x.val,by simpa [codeTree] using x.property⟩

@[simp] theorem of_to (T : Tree) (x : Point (codeTree T)) :
    ofNode T (toNode T x) = x := by
  apply Subtype.ext
  exact encode_of_decodeWord (pointWord_spec T x)

@[simp] theorem to_of (T : Tree) (x : Node T) :
    toNode T (ofNode T x) = x := by
  apply Subtype.ext
  change pointWord T (ofNode T x) = x.val
  have h := pointWord_spec T (ofNode T x)
  change decodeWord (Encodable.encode x.val) = some (pointWord T (ofNode T x)) at h
  rw [decodeWord_encode] at h
  exact (Option.some.inj h).symm

def nodeEquiv (T : Tree) : Point (codeTree T) ≃ Node T where
  toFun := toNode T
  invFun := ofNode T
  left_inv := of_to T
  right_inv := to_of T

theorem before_iff (T : Tree) (x y : Point (codeTree T)) :
    Before (codeTree T) x y ↔ Lt (toNode T x).val (toNode T y).val := by
  change (codeTree T).before x.val y.val = true ↔ Lt (pointWord T x) (pointWord T y)
  simpa only [codeTree, pointWord_spec T x, pointWord_spec T y] using
    AFKleeneBrouwer.before_iff (pointWord T x) (pointWord T y)

theorem codeTree_correct (T : Tree) : Correct (codeTree T) where
  irrefl x h := lt_irrefl _ ((before_iff T x x).mp h)
  trans x y z hxy hyz := (before_iff T x z).mpr
    (lt_trans ((before_iff T x y).mp hxy) ((before_iff T y z).mp hyz))
  trichotomous x y := by
    rcases lt_trichotomy (toNode T x).val (toNode T y).val with h | h | h
    · exact Or.inl ((before_iff T x y).mpr h)
    · exact Or.inr (Or.inl ((nodeEquiv T).injective (Subtype.ext h)))
    · exact Or.inr (Or.inr ((before_iff T y x).mpr h))

theorem codeTree_wf_iff (T : Tree) :
    WellFounded (Before (codeTree T)) ↔
      WellFounded (fun (x y : Node T) => Lt x.val y.val) := by
  constructor
  · intro h
    exact (h.onFun (f := ofNode T)).mono (by
      intro a b hab
      change Before (codeTree T) (ofNode T a) (ofNode T b)
      apply (before_iff T _ _).mpr
      simpa only [to_of] using hab)
  · intro h
    exact (h.onFun (f := toNode T)).mono (by
      intro a b hab
      exact (before_iff T _ _).mp hab)

/-- Synchronized membership is computed before the executable ordering. -/
def syntheticTree (T K : Tree) : Tree where
  accepts := AFSynchronizedTrees.sync T.accepts K.accepts
  prefix_closed := AFSynchronizedTrees.sync_prefixClosed T.prefix_closed K.prefix_closed

theorem synthetic_hasBranch_iff (T K : Tree) :
    HasBranch (syntheticTree T K) ↔ HasBranch T ∧ HasBranch K :=
  AFSynchronizedTrees.sync_hasBranch_iff T.accepts K.accepts

def program (T K : Tree) : Program := codeTree (syntheticTree T K)

theorem program_correct (T K : Tree) : Correct (program T K) :=
  codeTree_correct (syntheticTree T K)

/-- Both directions of the exact well-foundedness contract, conditional
only on the fixed side tree having an infinite branch. -/
theorem wf_exact (T K : Tree) (hK : HasBranch K) :
    WellFounded (Before (program T K)) ↔ ¬ HasBranch T := by
  change WellFounded (Before (codeTree (syntheticTree T K))) ↔ ¬ HasBranch T
  rw [codeTree_wf_iff,wellFounded_iff_no_branch,synthetic_hasBranch_iff]
  simp [hK]

def family (K : Tree) (trees : ℕ → Tree) (i : ℕ) : Program :=
  program (trees i) K

theorem family_wf_exact (K : Tree) (trees : ℕ → Tree) (hK : HasBranch K) (i : ℕ) :
    WellFounded (Before (family K trees i)) ↔ ¬ HasBranch (trees i) :=
  wf_exact (trees i) K hK

private def full : Tree := ⟨fun _ => true,fun _ _ _ => rfl⟩
private def rootOnly : Tree :=
  ⟨List.isEmpty,by intro s t h; cases s <;> simp_all⟩

#guard (program full full).accepts (Encodable.encode [0,1])
#guard (program full full).before (Encodable.encode [0,1]) (Encodable.encode [0])
#guard !(program full full).before (Encodable.encode [0]) (Encodable.encode [0,1])
#guard !(program rootOnly full).accepts (Encodable.encode [0])

end AFSyntheticKBOrder

#print axioms AFSyntheticKBOrder.codeTree_correct
#print axioms AFSyntheticKBOrder.codeTree_wf_iff
#print axioms AFSyntheticKBOrder.wf_exact
#print axioms AFSyntheticKBOrder.family_wf_exact
