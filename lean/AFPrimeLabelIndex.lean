import AFScaledScalarCore

/-! Exact primitive-recursive implementation of the prime labels of
the actual recovered tree group. -/
namespace AFPrimeLabelIndex

open AFEffectiveTree

def factors (n : ℕ) : ℕ :=
  if n < 2 then (if n = 0 then 2 else 1)
  else (List.range (n+1)).findIdx (fun k => decide (2 ≤ k ∧ n % k = 0))

theorem factors_primrec : Primrec factors := by
  have h : Primrec₂ (fun n k : ℕ => decide (2 ≤ k ∧ n % k = 0)) :=
    (Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.snd)
      (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0))).to₂
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 2) (Primrec.const 1))
    (Primrec.list_findIdx (Primrec.list_range.comp Primrec.succ) h)

theorem factors_exact (n : ℕ) : factors n = n.minFac := by
  cases n with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => simp [factors, Nat.minFac_one]
    | succ d =>
      have h₂ : 2 ≤ d.succ.succ := by omega
      have hpos : 0 < d.succ.succ := by omega
      have hi : (d.succ.succ).minFac < (List.range (d.succ.succ+1)).length := by
        simp only [List.length_range]
        exact Nat.lt_succ_of_le (Nat.minFac_le hpos)
      rw [factors, ite_eq_right (not_lt_of_ge h₂), List.findIdx_eq hi]
      simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not, ← Nat.dvd_iff_mod_eq_zero]
      refine ⟨⟨(Nat.minFac_prime (by omega)).two_le, Nat.minFac_dvd _⟩, ?_⟩
      rintro k hk ⟨hk₂,hkd⟩
      exact (not_le_of_gt hk) (Nat.minFac_le_of_dvd hk₂ hkd)

theorem factorial_primrec : Primrec Nat.factorial := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun k a => (k+1)*a) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      ((Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).comp Primrec.snd).to₂
  exact h.of_eq fun n => by induction n <;> simp [Nat.factorial_succ, *]

theorem primeLabels_primrec : Primrec primeLabels := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 2 (fun _ a => (Nat.factorial a + 1).minFac) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const 2)
      (((factors_primrec.of_eq factors_exact).comp (Primrec.succ.comp factorial_primrec)).comp
        (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun n => by induction n <;> simp [primeLabels, *]

end AFPrimeLabelIndex

#print axioms AFPrimeLabelIndex.factors_exact
#print axioms AFPrimeLabelIndex.primeLabels_primrec
