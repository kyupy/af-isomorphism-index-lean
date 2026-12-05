import Mathlib.Data.Nat.Pairing

/-! A synchronous product of decidable trees on natural numbers.
Pairing is applied at each depth, with no interleaving or search. -/
namespace AFSynchronizedTrees

abbrev TreeCode := List ℕ → Bool

/-- The prefix-closure interface used by the Kleene–Brouwer layer. -/
def PrefixClosed (T : TreeCode) : Prop :=
  ∀ s t, T (s ++ t) = true → T s = true

/-- The exact branch predicate of the recovered AF fixed-target theorem. -/
def HasBranch (T : TreeCode) : Prop :=
  ∃ f : ℕ → ℕ, ∀ n, T ((List.range n).map f) = true

def leftCode (s : List ℕ) : List ℕ :=
  s.map fun i => (Nat.unpair i).1

def rightCode (s : List ℕ) : List ℕ :=
  s.map fun i => (Nat.unpair i).2

/-- Decide simultaneous membership at the same length in both trees. -/
def sync (T S : TreeCode) : TreeCode :=
  fun s => T (leftCode s) && S (rightCode s)

theorem sync_prefixClosed {T S : TreeCode} (hT : PrefixClosed T) (hS : PrefixClosed S) :
    PrefixClosed (sync T S) := by
  intro u v huv
  have h : T (leftCode u ++ leftCode v) = true ∧
      S (rightCode u ++ rightCode v) = true := by
    simpa [sync, leftCode, rightCode, List.map_append] using huv
  simpa [sync] using
    (show T (leftCode u) = true ∧ S (rightCode u) = true from
      ⟨hT _ _ h.1, hS _ _ h.2⟩)

/-- Branches project coordinatewise, and pairing two branches gives a branch. -/
theorem sync_hasBranch_iff (T S : TreeCode) :
    HasBranch (sync T S) ↔ HasBranch T ∧ HasBranch S := by
  constructor
  · rintro ⟨f, hf⟩
    have h (n : ℕ) :
        T ((List.range n).map fun i => (Nat.unpair (f i)).1) = true ∧
        S ((List.range n).map fun i => (Nat.unpair (f i)).2) = true := by
      simpa [sync, leftCode, rightCode, List.map_map, Function.comp_def] using hf n
    exact ⟨⟨fun i => (Nat.unpair (f i)).1, fun n => (h n).1⟩,
      ⟨fun i => (Nat.unpair (f i)).2, fun n => (h n).2⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨fun i => Nat.pair (f i) (g i), ?_⟩
    intro n
    simpa [sync, leftCode, rightCode, List.map_map, Function.comp_def, Nat.unpair_pair]
      using (show T ((List.range n).map f) = true ∧ S ((List.range n).map g) = true
        from ⟨hf n, hg n⟩)

/-- Reserve index zero for an explicit reference; original inputs shift by one. -/
def withReference {α : Type*} (R : α) (T : ℕ → α) : ℕ → α
  | 0 => R
  | n+1 => T n

@[simp] theorem withReference_zero {α : Type*} (R : α) (T : ℕ → α) :
    withReference R T 0 = R := rfl

@[simp] theorem withReference_succ {α : Type*} (R : α) (T : ℕ → α) (n : ℕ) :
    withReference R T (n+1) = T n := rfl

/-- The full tree is a decidable reference with an explicit branch. -/
theorem full_hasBranch : HasBranch (fun _ => true) :=
  ⟨fun _ => 0, fun _ => rfl⟩

end AFSynchronizedTrees

#print axioms AFSynchronizedTrees.sync_prefixClosed
#print axioms AFSynchronizedTrees.sync_hasBranch_iff
#print axioms AFSynchronizedTrees.withReference_succ
#print axioms AFSynchronizedTrees.full_hasBranch
