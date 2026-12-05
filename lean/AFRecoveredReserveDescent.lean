import AFRecoveredOmegaKB
import AFReserveSyntheticKB

/-! Class descent is transported on the natural names of the actual recovered
programs, preserving syntactic name observations. This leaf does not use a
Harrison classification or a comparison of the reserve class with HYP. -/
namespace AFRecoveredReserveDescent

open AFRecoveredUniformFamily AFRecoveredOmegaKB AFReservedHierarchyClosure
open AFReservedHierarchyIndexed AFReserveSyntheticKB

theorem base_no_class_descent (T : AFKleeneBrouwer.Tree)
    (g : ℕ → Point (baseProgram T fixedTree))
    (hg : ∀ n, RawBefore (baseProgram T fixedTree) (g (n + 1)) (g n)) :
    ¬ InClass (fun n => (g n).index) :=
  no_class_raw_descent T (fun n => (g n).index) (fun n => (g n).valid) hg

private theorem omega_step {P : OrderProgram} {a b : Point (omegaProgram P)}
    (h : RawBefore (omegaProgram P) a b) :
    a.index.unpair.1 < b.index.unpair.1 ∨
      (a.index.unpair.1 = b.index.unpair.1 ∧ P.before a.index.unpair.2 b.index.unpair.2 = true) := by
  simpa [RawBefore, omegaProgram, AFOmegaSum.beforeOmega] using h

/-- A decreasing lexicographic sequence has an actual final part in a
single block. Projection and the constant offset are primitive recursive
on natural names, so the new chain is in the same class. -/
theorem omega_descent_to_base (P : OrderProgram)
    (g : ℕ → Point (omegaProgram P))
    (hg : ∀ n, RawBefore (omegaProgram P) (g (n + 1)) (g n))
    (hc : InClass (fun n => (g n).index)) :
    ∃ (k : ℕ) (h : ℕ → Point P),
      (∀ n, (h n).index = (g (k + n)).index.unpair.2) ∧
      (∀ n, RawBefore P (h (n + 1)) (h n)) ∧ InClass (fun n => (h n).index) := by
  classical
  let slot (n : ℕ) := (g n).index.unpair.1
  have antitone : Antitone slot := antitone_nat_of_succ_le fun n =>
    (omega_step (hg n)).elim Nat.le_of_lt (fun h => h.1.le)
  have hmin : ∃ s : ℕ, ∃ n : ℕ, slot n = s := ⟨slot 0, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hmin
  have hTail (n : ℕ) : slot (k + n) = Nat.find hmin := by
    refine le_antisymm ?_ (Nat.find_min' hmin ⟨k + n, rfl⟩)
    rw [← hk]
    exact antitone (Nat.le_add_right k n)
  let h (n : ℕ) : Point P := ⟨(g (k + n)).index.unpair.2, (g (k + n)).valid⟩
  refine ⟨k, h, fun _ => rfl, ?_, ?_⟩
  · intro n
    have hn := omega_step (hg (k + n))
    have he : slot (k + n + 1) = slot (k + n) :=
      (hTail (n + 1)).trans (hTail n).symm
    rcases hn with hn | hn
    · exact (Nat.ne_of_lt hn he).elim
    · exact hn.2
  · have hshift : Primrec (fun n => k + n) := Primrec.nat_add.comp (Primrec.const k) Primrec.id
    exact class_rightBranch (inClass_reindex (fun n => (g n).index) (fun n => k + n) hshift hc)

/-- Conversely a base descent can be kept in block zero; pairing is a
primitive-recursive postcomposition on exact natural names. -/
theorem base_descent_to_omega (P : OrderProgram)
    (h : ℕ → Point P) (hh : ∀ n, RawBefore P (h (n + 1)) (h n))
    (hc : InClass (fun n => (h n).index)) :
    ∃ g : ℕ → Point (omegaProgram P),
      (∀ n, RawBefore (omegaProgram P) (g (n + 1)) (g n)) ∧
        InClass (fun n => (g n).index) := by
  let g (n : ℕ) : Point (omegaProgram P) :=
    ⟨Nat.pair 0 (h n).index, by
      simpa only [omegaProgram, AFOmegaSum.acceptsOmega, Nat.unpair_pair] using (h n).valid⟩
  refine ⟨g, ?_, ?_⟩
  · intro n
    have hn : P.before (h (n + 1)).index (h n).index = true := hh n
    simpa [RawBefore, g, omegaProgram, AFOmegaSum.beforeOmega, Nat.unpair_pair] using hn
  · exact class_comp_value (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id) hc

theorem omega_has_class_descent_iff (P : OrderProgram) :
    (∃ g : ℕ → Point (omegaProgram P),
      (∀ n, RawBefore (omegaProgram P) (g (n + 1)) (g n)) ∧
        InClass (fun n => (g n).index)) ↔
    (∃ h : ℕ → Point P, (∀ n, RawBefore P (h (n + 1)) (h n)) ∧
        InClass (fun n => (h n).index)) := by
  constructor
  · rintro ⟨g, hg, hc⟩
    obtain ⟨_, h, _, hh, hp⟩ := omega_descent_to_base P g hg hc
    exact ⟨h, hh, hp⟩
  · rintro ⟨h, hh, hc⟩
    exact base_descent_to_omega P h hh hc

theorem program_no_class_descent (T : AFKleeneBrouwer.Tree)
    (g : ℕ → Point (AFRecoveredOmegaKB.program T fixedTree))
    (hg : ∀ n, RawBefore (AFRecoveredOmegaKB.program T fixedTree) (g (n + 1)) (g n)) :
    ¬ InClass (fun n => (g n).index) := by
  intro hc
  obtain ⟨_, h, _, hh, hp⟩ := omega_descent_to_base (baseProgram T fixedTree) g hg hc
  exact base_no_class_descent T h hh hp

/-- Base-window transfer of the exact shifted reference theorem: the
record projection is definitionally the original synthetic Nat name. -/
theorem referenceBase_no_class_descent (trees : ℕ → AFKleeneBrouwer.Tree) (i : ℕ)
    (g : ℕ → Point
      (baseProgram (AFSynchronizedTrees.withReference fullTree trees i) fixedTree))
    (hg : ∀ n, RawBefore
      (baseProgram (AFSynchronizedTrees.withReference fullTree trees i) fixedTree)
      (g (n + 1)) (g n)) :
    ¬ InClass (fun n => (g n).index) :=
  referenceFamily_no_class_descent trees i (fun n => (g n).index) (fun n => (g n).valid) hg

/-- The reference is at zero and inputs shift by one, exactly as in
`AFReserveSyntheticKB.withReference`. -/
noncomputable def actualFamily (trees : ℕ → AFKleeneBrouwer.Tree) : Family :=
  AFRecoveredOmegaKB.family fixedTree (AFSynchronizedTrees.withReference fullTree trees)

/-- This is stated on the actual recovered AF family's Input type and its
linear-order instance, with the original natural names, without an
auxiliary presentation or recoding assumption. -/
theorem actualFamily_no_class_descent (trees : ℕ → AFKleeneBrouwer.Tree) (i : ℕ)
    (g : ℕ → Input (actualFamily trees) i) (hg : ∀ n, g (n + 1) < g n) :
    ¬ InClass (fun n => (g n).index) := by
  intro hc
  let T := AFSynchronizedTrees.withReference fullTree trees i
  obtain ⟨_, h, _, hh, hp⟩ := omega_descent_to_base (baseProgram T fixedTree) g hg hc
  exact referenceBase_no_class_descent trees i h hh hp

end AFRecoveredReserveDescent
