import MarkedTraceMaps
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-! Finite rank-one occurrence profiles of the strictly trace-ordered group.
The multiplicities record sizes of matrix blocks. The objects here are only
ordered-group witnesses, not operators, matrix units or C*-homomorphisms. -/
namespace AFPrimeObstruction
namespace FiniteTraceProfile

open AFTraceKernel
open scoped BigOperators

variable {I H : Type*} [Fintype I] [AddCommGroup H]

/-- A finite weighted list of nonzero positive classes with prescribed
rational traces, summing to the scale with its matrix-block multiplicities. -/
def Occurs (d : I → ℕ) (r : I → ℚ) (e : AFTraceKernel.Group H) : Prop :=
  ∃ a : I → AFTraceKernel.Group H,
    (∀ i, Pos (a i) ∧ a i ≠ 0 ∧ traceQ (a i) = r i) ∧
      (∑ i, d i • a i) = e

/-- Numerical trace conditions, independent of the trace kernel. For a
nonstandard scale one uses its actual (unnormalized) trace in the second slot. -/
def TraceCondition (d : I → ℕ) (r : I → ℚ) (t : ℚ) : Prop :=
  (∀ i, r i ∈ thirds ∧ 0 < r i) ∧ (∑ i, (d i : ℚ) * r i) = t

/-- For any scale, the trace constraints separate exactly from the kernel
equation. In particular, the equation is no additional constraint at zero
kernel mark. -/
theorem occurs_iff (d : I → ℕ) (r : I → ℚ) (e : AFTraceKernel.Group H) :
    Occurs d r e ↔ TraceCondition d r (traceQ e) ∧
      ∃ h : I → H, (∑ i, d i • h i) = e.2 := by
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => (a i).2, ?_⟩⟩
    · have hr := (ha i).2.2
      have hh : traceQ (a i) ∈ thirds := (a i).1.property
      have hpos := ((cone (a i)).mp (ha i).1).resolve_left (ha i).2.1
      exact ⟨hr ▸ hh, hr ▸ hpos⟩
    · have hv := congrArg traceQ he
      rw [map_sum] at hv
      simpa only [map_nsmul, nsmul_eq_mul, (ha _).2.2] using hv
    · let snd := AddMonoidHom.snd thirds H
      have hh := congrArg snd he
      rw [map_sum] at hh
      simp only [map_nsmul] at hh
      exact hh
  · rintro ⟨⟨hr, hs⟩, h, hh⟩
    let a (i : I) : AFTraceKernel.Group H := (⟨r i, (hr i).1⟩, h i)
    refine ⟨a, fun i => ?_, ?_⟩
    · refine ⟨Or.inr (hr i).2, ?_, rfl⟩
      intro hz
      have heq : r i = 0 := congrArg traceQ hz
      exact (hr i).2.ne' heq
    · apply Prod.ext
      · apply Subtype.ext
        change traceQ (∑ i, d i • a i) = traceQ e
        rw [map_sum]
        simp only [map_nsmul, nsmul_eq_mul]
        exact hs
      · let snd := AddMonoidHom.snd thirds H
        change snd (∑ i, d i • a i) = e.2
        rw [map_sum]
        simp only [map_nsmul]
        exact hh

/-- Exactly the same normalized rational tuples occur in every zero-mark
strict trace group, independently of its kernel. -/
theorem occurs_unit_iff (d : I → ℕ) (r : I → ℚ) :
    Occurs d r (unit : AFTraceKernel.Group H) ↔ TraceCondition d r 1 := by
  rw [occurs_iff, traceQ_unit]
  exact ⟨And.left, fun h => ⟨h, fun _ => 0, by simp [unit]⟩⟩

theorem occurs_unit_independent {K : Type*} [AddCommGroup K] (d : I → ℕ) (r : I → ℚ) :
    Occurs d r (unit : AFTraceKernel.Group H) ↔ Occurs d r (unit : AFTraceKernel.Group K) := by
  rw [occurs_unit_iff, occurs_unit_iff]

/-- If the weighted kernel equation is solvable, the whole profile at that
marked scale agrees with the zero-mark profile for that shape of blocks. -/
theorem occurs_markedUnit_iff (d : I → ℕ) (r : I → ℚ) (u : H) :
    Occurs d r (MarkedTrace.markedUnit u) ↔
      TraceCondition d r 1 ∧ ∃ h : I → H, (∑ i, d i • h i) = u := by
  rw [occurs_iff, MarkedTrace.traceQ_markedUnit]
  rfl

omit [Fintype I] in
private theorem gcd_cast (s : Finset I) (d : I → ℕ) :
    ((s.gcd d : ℕ) : ℤ) = s.gcd (fun i => (d i : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.gcd_insert, gcd_eq_nat_gcd]
    rw [← ih, ← Int.coe_gcd, Int.gcd_natCast_natCast]

/-- The exact obstruction from a marked kernel coordinate is divisibility by
the gcd of the matrix sizes. The result includes empty lists and size zero. -/
theorem kernelEquation_iff_gcd (d : I → ℕ) (u : H) :
    (∃ h : I → H, (∑ i, d i • h i) = u) ↔
      ∃ v : H, (Finset.univ.gcd d) • v = u := by
  classical
  let g := Finset.univ.gcd d
  constructor
  · rintro ⟨h, hh⟩
    have hy (i : I) : ∃ m : ℕ, d i = g * m :=
      Finset.gcd_dvd (Finset.mem_univ i)
    choose m hm using hy
    refine ⟨∑ i, m i • h i, ?_⟩
    change g • (∑ i, m i • h i) = u
    rw [Finset.smul_sum, ← hh]
    apply Finset.sum_congr rfl
    intro i _
    rw [hm i, mul_comm, mul_nsmul]
  · rintro ⟨v, hv⟩
    obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun i => (d i : ℤ))
    rw [← gcd_cast] at hc
    refine ⟨fun i => c i • v, ?_⟩
    calc
      (∑ i, d i • (c i • v)) = (∑ i, (d i : ℤ) * c i) • v := by
        rw [Finset.sum_smul]
        simp only [mul_zsmul, natCast_zsmul]
      _ = (Finset.univ.gcd d) • v := by rw [← hc, natCast_zsmul]
      _ = u := hv

/-- At the level of ordered groups the scale can obstruct an entire finite
block shape only through the gcd divisibility of the kernel mark. -/
theorem occurs_iff_gcd (d : I → ℕ) (r : I → ℚ) (e : AFTraceKernel.Group H) :
    Occurs d r e ↔ TraceCondition d r (traceQ e) ∧
      ∃ v : H, (Finset.univ.gcd d) • v = e.2 := by
  rw [occurs_iff, kernelEquation_iff_gcd]

/-- The corner scale with ambient trace 1/3 and arbitrary kernel mark. -/
def thirdScale (u : H) : AFTraceKernel.Group H :=
  (⟨1/3, 1, 1, by norm_num⟩, u)

/-- A single block of size three at scale (1/3,u) is possible if and only if
u admits a 3-root. Its rank-one trace is 1/9 before corner normalization. -/
theorem threeBlock_thirdScale (u : H) :
    Occurs (fun _ : PUnit => 3) (fun _ => 1/9) (thirdScale u) ↔
      ∃ h : H, (3 : ℕ) • h = u := by
  rw [occurs_iff_gcd]
  change TraceCondition (fun _ : PUnit => 3) (fun _ => 1/9) (1/3) ∧
    (∃ h : H, (Finset.univ.gcd (fun _ : PUnit => (3 : ℕ))) • h = u) ↔ _
  have hg : Finset.univ.gcd (fun _ : PUnit => (3 : ℕ)) = 3 := by
    rw [Finset.univ_unique, Finset.gcd_singleton]
    rfl
  rw [hg]
  exact ⟨And.right, fun h => ⟨⟨fun _ => ⟨⟨2, 1, by norm_num⟩, by norm_num⟩, by norm_num⟩, h⟩⟩

/-- Explicit witness that the common standard-unit occurrence profile does not
extend to arbitrary corner scales, even at the same ambient trace 1/3. -/
theorem threeBlock_split_zero_mark :
    Occurs (fun _ : PUnit => 3) (fun _ => 1/9) (thirdScale (0 : ℤ)) ∧
      ¬ Occurs (fun _ : PUnit => 3) (fun _ => 1/9) (thirdScale (1 : ℤ)) := by
  rw [threeBlock_thirdScale, threeBlock_thirdScale]
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro ⟨h, hh⟩
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hh
  omega

end FiniteTraceProfile
end AFPrimeObstruction
#print axioms AFPrimeObstruction.FiniteTraceProfile.occurs_iff
#print axioms AFPrimeObstruction.FiniteTraceProfile.occurs_unit_iff
#print axioms AFPrimeObstruction.FiniteTraceProfile.occurs_unit_independent
#print axioms AFPrimeObstruction.FiniteTraceProfile.occurs_markedUnit_iff
#print axioms AFPrimeObstruction.FiniteTraceProfile.kernelEquation_iff_gcd
#print axioms AFPrimeObstruction.FiniteTraceProfile.occurs_iff_gcd
#print axioms AFPrimeObstruction.FiniteTraceProfile.threeBlock_thirdScale
#print axioms AFPrimeObstruction.FiniteTraceProfile.threeBlock_split_zero_mark
