import QuotientRankIntertwining

/-! Countable exact rank intertwining for supplied canonical quotients. -/
namespace AFPrimeObstruction.QuotientRankIntertwining
noncomputable section

open FiniteStageExtraction

variable {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
  [∀ n, DecidableEq (A n)] [∀ n, DecidableEq (B n)]
variable {RA : RankSystem A} {RB : RankSystem B}

structure CofinalZigzag (E : ConeUnitIso RA RB) where
  state : ℕ → State E
  step : ∀ n, Extension E (state n) (state (n + 1))

private def nextState {E : ConeUnitIso RA RB} (s : State E) : State E :=
  Classical.choose (state_extend s 0 0)

private def nextExtension {E : ConeUnitIso RA RB} (s : State E) :
    Extension E s (nextState s) :=
  Classical.choice (Classical.choose_spec (state_extend s 0 0)).2.2

private def iterateStates {E : ConeUnitIso RA RB} (s : State E) : ℕ → State E
  | 0 => s
  | n + 1 => nextState (iterateStates s n)

/-- Extend any supplied finite state to a countable exact zigzag. -/
def CofinalZigzag.fromState {E : ConeUnitIso RA RB} (s : State E) : CofinalZigzag E where
  state := iterateStates s
  step n := nextExtension (iterateStates s n)

variable {E : ConeUnitIso RA RB} (Z : CofinalZigzag E)

def CofinalZigzag.left (n : ℕ) : ℕ := (Z.state n).left
def CofinalZigzag.right (n : ℕ) : ℕ := (Z.state n).right

def CofinalZigzag.forward (n : ℕ) : Leg RA RB E (Z.left n) (Z.right n) :=
  (Z.state n).forward

def CofinalZigzag.backward (n : ℕ) : Leg RB RA E.symm (Z.right n) (Z.left (n + 1)) :=
  (Z.step n).backward

theorem CofinalZigzag.left_strict : StrictMono Z.left :=
  strictMono_nat_of_lt_succ (fun n => (Z.step n).left_lt)

theorem CofinalZigzag.right_strict : StrictMono Z.right :=
  strictMono_nat_of_lt_succ (fun n => (Z.step n).right_lt)

/-- Quantitative cofinality with any initial floor retained. -/
theorem CofinalZigzag.left_bound (n : ℕ) : Z.left 0 + n ≤ Z.left n := by
  induction n with
  | zero => simp
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt ((Z.step n).left_lt))

theorem CofinalZigzag.right_bound (n : ℕ) : Z.right 0 + n ≤ Z.right n := by
  induction n with
  | zero => simp
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt ((Z.step n).right_lt))

/-- The same zigzag index simultaneously dominates both requested stages. -/
theorem CofinalZigzag.cofinal (i j : ℕ) :
    i ≤ Z.left (max i j) ∧ j ≤ Z.right (max i j) := by
  refine ⟨(le_max_left i j).trans ?_, (le_max_right i j).trans ?_⟩
  · exact (Nat.le_add_left _ _).trans (Z.left_bound _)
  · exact (Nat.le_add_left _ _).trans (Z.right_bound _)

/-- First exact triangle at every successive pair of stages. -/
theorem CofinalZigzag.left_pair (n : ℕ) :
    (Z.backward n).hom.comp (Z.forward n).hom = RA.move (Z.left_strict (Nat.lt_succ_self n)).le :=
  (Z.step n).left_commutes

/-- Second exact triangle at every successive pair of stages. -/
theorem CofinalZigzag.right_pair (n : ℕ) :
    (Z.forward (n+1)).hom.comp (Z.backward n).hom = RB.move (Z.right_strict (Nat.lt_succ_self n)).le :=
  (Z.step n).right_commutes

/-- The full rank zigzag is available above arbitrary initial floors. -/
theorem cofinal_zigzag (E : ConeUnitIso RA RB) (floorA floorB : ℕ) :
    ∃ Z : CofinalZigzag E, floorA ≤ Z.left 0 ∧ floorB ≤ Z.right 0 := by
  obtain ⟨s, hs, ht⟩ := state_initial E floorA floorB
  exact ⟨CofinalZigzag.fromState s, hs, ht⟩

end
end AFPrimeObstruction.QuotientRankIntertwining

#print axioms AFPrimeObstruction.QuotientRankIntertwining.CofinalZigzag.fromState
#print axioms AFPrimeObstruction.QuotientRankIntertwining.CofinalZigzag.left_bound
#print axioms AFPrimeObstruction.QuotientRankIntertwining.CofinalZigzag.right_bound
#print axioms AFPrimeObstruction.QuotientRankIntertwining.CofinalZigzag.cofinal
#print axioms AFPrimeObstruction.QuotientRankIntertwining.CofinalZigzag.left_pair
#print axioms AFPrimeObstruction.QuotientRankIntertwining.CofinalZigzag.right_pair
#print axioms AFPrimeObstruction.QuotientRankIntertwining.cofinal_zigzag
