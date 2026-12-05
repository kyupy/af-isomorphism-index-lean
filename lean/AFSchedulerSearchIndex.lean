import AFSchedulerSearch
import Mathlib.Computability.Partrec

/-! The unbounded least search needs only computable finite candidate
tests; it halts at precisely the scheduler's first accepted index. -/

namespace AFSchedulerSearch

open Part

theorem rfindOpt_eq_leastResult {T : Type*} (test : ℕ → Option T) :
    Nat.rfindOpt test = leastResult test := by
  by_cases h : ∃ k, (test k).isSome
  · have hk : Nat.find h ∈ Nat.rfind (fun n => Part.some (test n).isSome) := by
      apply Nat.mem_rfind.mpr
      refine ⟨?_,?_⟩
      · exact Part.mem_some_iff.mpr (Nat.find_spec h).symm
      · intro j hj
        apply Part.mem_some_iff.mpr
        cases hb : (test j).isSome with
        | false => rfl
        | true => exact (Nat.find_min h hj hb).elim
    rw [leastResult_of_hit _ h, Part.eq_some_iff]
    apply Part.mem_bind_iff.mpr
    exact ⟨Nat.find h,hk,Part.mem_coe.mpr (Option.get_mem (Nat.find_spec h))⟩
  · have h₁ : Nat.rfindOpt test = Part.none := by
      apply Part.eq_none_iff'.mpr
      intro ho
      obtain ⟨n,j,hj⟩ := Nat.rfindOpt_dom.mp ho
      exact h ⟨n,Option.isSome_iff_exists.mpr ⟨j,hj⟩⟩
    exact h₁.trans (Part.eq_none_iff'.mpr h).symm

theorem leastResult_partrec {A T : Type*} [Primcodable A] [Primcodable T]
    {test : A → ℕ → Option T} (h : Computable₂ test) :
    Partrec (fun e => leastResult (test e)) :=
  (Partrec.rfindOpt h).of_eq fun e => rfindOpt_eq_leastResult (test e)

#print axioms rfindOpt_eq_leastResult
#print axioms leastResult_partrec

end AFSchedulerSearch
