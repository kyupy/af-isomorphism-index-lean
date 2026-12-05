import DoubleSquare

/-!
# Persisting exactifications along a zigzag

Choose an inner conjugation witnessing each original two-edge composite's
agreement with its prescribed skip arrow. A recursive transport-and-cancel
rule then corrects all edges at once. Every finite composite of skips agrees
with the corresponding longer composite of corrected edges.
-/

namespace AFFiniteConjugacy.Exactification
namespace Zigzag

section Abstract
variable (X : ℕ → Type*) [∀ n, Ring (X n)] [∀ n, StarRing (X n)] [∀ n, Algebra ℂ (X n)]

/-- The endpoint obtained by taking `r` two-stage steps starting at `n`. -/
def advance (n : ℕ) : ℕ → ℕ
  | 0 => n
  | r + 1 => advance n r + 2

/-- Compose `r` ordered pairs of one-stage arrows. -/
def viaEdges (f : ∀ n, X n →⋆ₐ[ℂ] X (n + 1)) (n : ℕ) :
    (r : ℕ) → X n →⋆ₐ[ℂ] X (advance n r)
  | 0 => StarAlgHom.id ℂ (X n)
  | r + 1 => (f (advance n r + 1)).comp ((f (advance n r)).comp (viaEdges f n r))

/-- Compose `r` prescribed two-stage arrows. -/
def viaSkips (s : ∀ n, X n →⋆ₐ[ℂ] X (n + 2)) (n : ℕ) :
    (r : ℕ) → X n →⋆ₐ[ℂ] X (advance n r)
  | 0 => StarAlgHom.id ℂ (X n)
  | r + 1 => (s (advance n r)).comp (viaSkips s n r)

/-- Pairwise coherence propagates to all finite same-parity paths. -/
theorem all_pair_paths (f : ∀ n, X n →⋆ₐ[ℂ] X (n + 1))
    (s : ∀ n, X n →⋆ₐ[ℂ] X (n + 2)) (hs : ∀ n, (f (n + 1)).comp (f n) = s n)
    (n r : ℕ) :
    viaEdges X f n r = viaSkips X s n r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (f (advance n r + 1)).comp ((f (advance n r)).comp (viaEdges X f n r)) =
      (s (advance n r)).comp (viaSkips X s n r)
    rw [← StarAlgHom.comp_assoc, hs, ih]

/-- The propagated correcting unitary for each one-stage edge. No subsequent
trace test is used to define it: only the unitary for the original pair and
the preceding correction enter the update. -/
def correctedUnits (g : ∀ n, X n →⋆ₐ[ℂ] X (n + 1))
    (v : ∀ n, unitary (X (n + 2))) : ∀ n, unitary (X (n + 1))
  | 0 => 1
  | n + 1 => v n * imageUnitary (g (n + 1)) (star (correctedUnits g v n))

/-- The update is an invariant for the whole sequence. Even though the
original pairwise witnesses are independent, every corrected adjacent pair
implements its own prescribed skip arrow. -/
theorem correctedUnits_local
    (g : ∀ n, X n →⋆ₐ[ℂ] X (n + 1)) (s : ∀ n, X n →⋆ₐ[ℂ] X (n + 2))
    (v : ∀ n, unitary (X (n + 2)))
    (orig : ∀ n, (postConj (v n) (g (n + 1))).comp (g n) = s n) (n : ℕ) :
    (postConj (correctedUnits X g v (n + 1)) (g (n + 1))).comp
      (postConj (correctedUnits X g v n) (g n)) = s n := by
  apply StarAlgHom.ext
  intro x
  change Unitary.conjStarAlgAut ℂ (X (n + 2))
    (v n * imageUnitary (g (n + 1)) (star (correctedUnits X g v n)))
    (g (n + 1) (Unitary.conjStarAlgAut ℂ (X (n + 1)) (correctedUnits X g v n) (g n x))) =
      s n x
  rw [Unitary.conjStarAlgAut_mul_apply, map_conj_apply, ← Unitary.conjStarAlgAut_symm,
    StarAlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (orig n) x

end Abstract

section FiniteMatrix
variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
variable (N : ∀ n, I n → Type*) [∀ n i, Fintype (N n i)] [∀ n i, DecidableEq (N n i)]
local notation "F" => (fun n => Stage (N n))

/-- From block traces for the original adjacent pairs, obtain simultaneous
inner-conjugation corrections that make every pair exact, and every finite
same-parity composition exact. The original first arrow is retained by taking
its correction to be the identity. -/
theorem exactify_chain (g : ∀ n, F n →⋆ₐ[ℂ] F (n + 1))
    (s : ∀ n, F n →⋆ₐ[ℂ] F (n + 2)) (p : ∀ n i, N n i)
    (agree : ∀ n i k,
      (g (n + 1) (g n (matrixUnit i (p n i) (p n i))) k).trace =
      (s n (matrixUnit i (p n i) (p n i)) k).trace) :
    ∃ u : ∀ n, unitary (F (n + 1)),
      u 0 = 1 ∧
      (∀ n, (postConj (u (n + 1)) (g (n + 1))).comp (postConj (u n) (g n)) = s n) ∧
      (∀ n r, viaEdges F (fun j => postConj (u j) (g j)) n r = viaSkips F s n r) ∧
      (∀ n, Function.Injective (postConj (u n) (g n)) ↔ Function.Injective (g n)) := by
  have exists_v (n : ℕ) :=
    product_repr_conjugates_of_trace ((g (n + 1)).comp (g n)) (s n) (p n) (agree n)
  choose v hv using exists_v
  have orig (n : ℕ) : (postConj (v n) (g (n + 1))).comp (g n) = s n := by
    apply StarAlgHom.ext
    exact hv n
  refine ⟨correctedUnits F g v, rfl, ?_, ?_, ?_⟩
  · exact correctedUnits_local F g s v orig
  · exact all_pair_paths F _ s (correctedUnits_local F g s v orig)
  · intro n
    exact postConj_injective_iff _ _

end FiniteMatrix
end Zigzag
end AFFiniteConjugacy.Exactification

#print axioms AFFiniteConjugacy.Exactification.Zigzag.all_pair_paths
#print axioms AFFiniteConjugacy.Exactification.Zigzag.correctedUnits_local
#print axioms AFFiniteConjugacy.Exactification.Zigzag.exactify_chain
