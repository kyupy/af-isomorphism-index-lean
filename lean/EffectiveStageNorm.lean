import EffectiveMatrixNorm

/-! Precision-indexed operator norm code for the whole finite stage and
for natural-indexed dense symbols, using the maximum of block enclosures. -/
namespace AFEffectiveStageNorm

open AFDenseStageCode AFEffectiveMatrixNorm
open scoped Matrix.Norms.L2Operator

variable {r : ℕ} {d : Fin r → ℕ}

/-- Including zero gives a total endpoint even at an empty stage. -/
def ends (x : Dense d) (p : ℕ) (endpoint : (ℚ × ℚ) → ℚ) : Finset ℚ :=
  insert 0 (Finset.univ.image fun i ↦ endpoint (bracket (x i) p))

theorem ends_nonempty (x : Dense d) (p : ℕ) (endpoint : (ℚ × ℚ) → ℚ) :
    (ends x p endpoint).Nonempty :=
  ⟨0, Finset.mem_insert_self _ _⟩

def maxEnd (x : Dense d) (p : ℕ) (endpoint : (ℚ × ℚ) → ℚ) : ℚ :=
  (ends x p endpoint).max' (ends_nonempty x p endpoint)

theorem endpoint_le_maxEnd (x : Dense d) (p : ℕ) (endpoint : (ℚ × ℚ) → ℚ) (i : Fin r) :
    endpoint (bracket (x i) p) ≤ maxEnd x p endpoint := by
  unfold maxEnd
  exact Finset.le_max' (ends x p endpoint) _ (by
    unfold ends
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem zero_le_maxEnd (x : Dense d) (p : ℕ) (endpoint : (ℚ × ℚ) → ℚ) :
    0 ≤ maxEnd x p endpoint :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- The output of the complete finite-stage norm program is two rationals. -/
def stageBracket (x : Dense d) (p : ℕ) : ℚ × ℚ :=
  (maxEnd x p Prod.fst, maxEnd x p Prod.snd)

theorem stageBracket_lower (x : Dense d) (p : ℕ) :
    ((stageBracket x p).1 : ℝ) ≤ ‖interpret x‖ := by
  have hm : (maxEnd x p Prod.fst) ∈ ends x p Prod.fst :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with hz | hmat
  · change (maxEnd x p Prod.fst : ℝ) ≤ ‖interpret x‖
    rw [hz, Rat.cast_zero]
    exact norm_nonneg _
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmat
    change (maxEnd x p Prod.fst : ℝ) ≤ ‖interpret x‖
    rw [← hi]
    exact ((bracket_correct (x i) p).1).trans (norm_le_pi_norm (interpret x) i)

theorem stageBracket_upper (x : Dense d) (p : ℕ) :
    ‖interpret x‖ ≤ ((stageBracket x p).2 : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by exact_mod_cast zero_le_maxEnd x p Prod.snd)).mpr
  intro i
  refine ((bracket_correct (x i) p).2.1).trans ?_
  exact_mod_cast endpoint_le_maxEnd x p Prod.snd i

theorem stageBracket_width (x : Dense d) (p : ℕ) :
    (stageBracket x p).2 - (stageBracket x p).1 ≤ 1/(2^p : ℚ) := by
  change maxEnd x p Prod.snd - maxEnd x p Prod.fst ≤ _
  apply sub_le_iff_le_add.mpr
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hmat
  · exact add_nonneg (by positivity) (zero_le_maxEnd x p Prod.fst)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmat
    have hh := (bracket_correct (x i) p).2.2
    have hmax := endpoint_le_maxEnd x p Prod.fst i
    linarith

theorem stageBracket_correct (x : Dense d) (p : ℕ) :
    ((stageBracket x p).1 : ℝ) ≤ ‖interpret x‖ ∧ ‖interpret x‖ ≤ ((stageBracket x p).2 : ℝ) ∧
    (stageBracket x p).2 - (stageBracket x p).1 ≤ 1/(2^p : ℚ) :=
  ⟨stageBracket_lower x p, stageBracket_upper x p, stageBracket_width x p⟩

variable (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
variable (prime : ℕ → ℕ)

/-- End-to-end natural-symbol code interface; ill-formed names return none. -/
def symbolBracket (name p : ℕ) : Option (ℚ × ℚ) :=
  (parseSymbol α prime name).map fun x ↦ stageBracket x.2 p

theorem symbolBracket_correct (x : Symbol α prime) (p : ℕ) :
    ∃ b : ℚ × ℚ, symbolBracket α prime (symbolCode α prime x) p = some b ∧
      (b.1 : ℝ) ≤ ‖interpret x.2‖ ∧ ‖interpret x.2‖ ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ 1/(2^p : ℚ) := by
  exact ⟨stageBracket x.2 p, by simp only [symbolBracket, parse_symbol, Option.map_some],
    stageBracket_correct x.2 p⟩

end AFEffectiveStageNorm
