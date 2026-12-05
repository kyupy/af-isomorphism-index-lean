import Mathlib.Data.Part
import Mathlib.Data.Nat.Find

/-! The exact least accepted output used by the Bratteli scheduler.
This source contains the proof-only specification; the Partrec bridge
is in a separate module. -/

namespace AFSchedulerSearch

def leastResult {T : Type*} (test : ℕ → Option T) : Part T :=
  ⟨∃ k, (test k).isSome, fun h => (test (Nat.find h)).get (Nat.find_spec h)⟩

theorem leastResult_of_hit {T : Type*} (test : ℕ → Option T)
    (h : ∃ k, (test k).isSome) :
    leastResult test = Part.some ((test (Nat.find h)).get (Nat.find_spec h)) :=
  Part.eq_some_iff.mpr ⟨h,rfl⟩

theorem leastResult_mapped_hit {A B : Type*} (test : ℕ → Option A) (f : A → B)
    (h : ∃ k, (test k).isSome) :
    leastResult (fun k => (test k).map f) =
      Part.some (f ((test (Nat.find h)).get (Nat.find_spec h))) := by
  have h' : ∃ k, ((test k).map f).isSome := by
    simpa only [Option.isSome_map] using h
  have hk : Nat.find h' = Nat.find h := le_antisymm
    (Nat.find_min' h' (by simpa only [Option.isSome_map] using Nat.find_spec h))
    (Nat.find_min' h (by simpa only [Option.isSome_map] using Nat.find_spec h'))
  rw [leastResult_of_hit _ h']
  congr 1
  apply Option.some.inj
  rw [Option.some_get, hk]
  exact congrArg (Option.map f) (Option.some_get (Nat.find_spec h)).symm

end AFSchedulerSearch
