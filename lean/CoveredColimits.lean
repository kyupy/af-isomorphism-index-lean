import ParityColimits
import Mathlib.Data.Nat.Init

/-!
# Algebraic unions realize sequential colimits

An injective cocone whose legs jointly cover the target is a sequential
colimit of unital complex star algebras. Everywhere here coverage means exact
membership in a stage image, not merely norm density.
-/

universe u

namespace AFAlgebraicLimit.SeqColimit

section Sequence
variable {S : ℕ → Type u} [∀ n, Semiring (S n)] [∀ n, Star (S n)] [∀ n, Algebra ℂ (S n)]
variable (step : ∀ n, S n →⋆ₐ[ℂ] S (n + 1))

/-- The transition from an earlier stage to a later one. -/
def go {n m : ℕ} (h : n ≤ m) : S n →⋆ₐ[ℂ] S m :=
  Nat.leRecOn (motive := fun j => S n →⋆ₐ[ℂ] S j) h
    (fun {j} f => (step j).comp f) (StarAlgHom.id ℂ (S n))

variable {C : Type u} [Semiring C] [Star C] [Algebra ℂ C]

/-- Nearest-neighbor cocone coherence implies coherence with all transitions. -/
theorem leg_go (leg : ∀ n, S n →⋆ₐ[ℂ] C)
    (near : ∀ n, (leg (n + 1)).comp (step n) = leg n) {n m : ℕ} (h : n ≤ m)
    (x : S n) :
    leg m (go step h x) = leg n x := by
  induction h with
  | refl => simp [go, Nat.leRecOn_self]
  | @step m h ih =>
    rw [go, Nat.leRecOn_succ h]
    change ((leg (m + 1)).comp (step m)) (go step h x) = _
    rw [near, ih]

variable {T : Type u} [Semiring T] [Star T] [Algebra ℂ T]
variable (leg : ∀ n, S n →⋆ₐ[ℂ] C)
    (near : ∀ n, (leg (n + 1)).comp (step n) = leg n)
    (inj : ∀ n, Function.Injective (leg n))
    (cover : ∀ x : C, ∃ (n : ℕ) (y : S n), leg n y = x)

include near inj in
/-- If representatives agree in the union, any compatible target cocone
assigns them the same value. Compare their images at the maximum index. -/
theorem reps_agree (q : ∀ n, S n →⋆ₐ[ℂ] T)
    (qNear : ∀ n, (q (n + 1)).comp (step n) = q n)
    {n m : ℕ} {x : S n} {y : S m} (eq : leg n x = leg m y) :
    q n x = q m y := by
  let k := max n m
  have hn : n ≤ k := le_max_left n m
  have hm : m ≤ k := le_max_right n m
  have he : go step hn x = go step hm y := inj k (by
    rw [leg_go step leg near hn, leg_go step leg near hm, eq])
  rw [← leg_go step q qNear hn, ← leg_go step q qNear hm, he]

include near cover in
/-- Two elements are represented together at one stage, so binary
operations can be checked on a single leg. -/
theorem pair_covered (x y : C) : ∃ (n : ℕ) (a b : S n), leg n a = x ∧ leg n b = y := by
  obtain ⟨n, a, ha⟩ := cover x
  obtain ⟨m, b, hb⟩ := cover y
  exact ⟨max n m, go step (le_max_left n m) a, go step (le_max_right n m) b,
    (leg_go step leg near _ _).trans ha, (leg_go step leg near _ _).trans hb⟩

/-- Realize the universal property from injective legs and exact joint coverage.
The extension is defined on representatives, then proved to preserve all
algebraic operations, and unique by coverage. -/
noncomputable def ofCovered : SeqColimit S step C where
  leg := leg
  leg_step := near
  extend := by
    intro T _ _ _ q qNear
    classical
    let h (x : C) : T := q (cover x).choose (cover x).choose_spec.choose
    have hleg (n : ℕ) (a : S n) : h (leg n a) = q n a :=
      reps_agree step leg near inj q qNear (cover (leg n a)).choose_spec.choose_spec
    let F : C →⋆ₐ[ℂ] T :=
      { toFun := h
        map_one' := by simpa only [map_one] using hleg 0 (1 : S 0)
        map_zero' := by simpa only [map_zero] using hleg 0 (0 : S 0)
        map_add' := by
          intro x y
          obtain ⟨n, a, b, rfl, rfl⟩ := pair_covered step leg near cover x y
          rw [← map_add, hleg, hleg, hleg, map_add]
        map_mul' := by
          intro x y
          obtain ⟨n, a, b, rfl, rfl⟩ := pair_covered step leg near cover x y
          rw [← map_mul, hleg, hleg, hleg, map_mul]
        commutes' := by
          intro r
          simpa only [AlgHomClass.commutes] using hleg 0 (algebraMap ℂ (S 0) r)
        map_star' := by
          intro x
          obtain ⟨n, a, rfl⟩ := cover x
          rw [← map_star, hleg, hleg, map_star] }
    exact ⟨F, fun n => StarAlgHom.ext (hleg n)⟩
  hom_ext := by
    intro T _ _ _ h k agree
    apply StarAlgHom.ext
    intro x
    obtain ⟨n, a, rfl⟩ := cover x
    exact DFunLike.congr_fun (agree n) a

end Sequence
end AFAlgebraicLimit.SeqColimit

#print axioms AFAlgebraicLimit.SeqColimit.leg_go
#print axioms AFAlgebraicLimit.SeqColimit.reps_agree
#print axioms AFAlgebraicLimit.SeqColimit.pair_covered
#print axioms AFAlgebraicLimit.SeqColimit.ofCovered
