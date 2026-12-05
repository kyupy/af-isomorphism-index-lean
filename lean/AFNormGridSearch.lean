import EffectiveStageNorm
import Mathlib.Computability.Primrec.List

/-! Primitive-recursive bounded numerical search for the exact existing
trace-moment grid. The inputs are an integer matrix dimension, precision,
coarse bound and the numerator/positive denominator of an exact moment. -/
namespace AFNormGridSearch

open AFEffectiveMatrixNorm
open scoped Matrix.Norms.L2Operator

abbrev GridArgs := ℕ × ℕ × ℕ × ℕ -- precision, moment order, numerator, denominator
abbrev Request := ℕ × ℕ × ℕ × ℕ × ℕ -- precision, dimension, coarse, numerator, denominator

private theorem natPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem resolution_primrec : Primrec resolution :=
  natPow.comp (Primrec.const 2) Primrec.succ

/-- Test by cross multiplication. No division, reduction of fractions,
or comparison on reals enters this predicate. -/
def test (x : GridArgs) (i : ℕ) : Bool :=
  decide (x.2.2.1 * resolution x.1 ^ (2*x.2.1) ≤ x.2.2.2 * i ^ (2*x.2.1))

theorem test_primrec : Primrec₂ test := by
  have harg : Primrec (fun p : GridArgs × ℕ => p.1) := Primrec.fst
  have hprec := Primrec.fst.comp harg
  have htail := Primrec.snd.comp harg
  have horder := Primrec.fst.comp htail
  have hnum := Primrec.fst.comp (Primrec.snd.comp htail)
  have hden := Primrec.snd.comp (Primrec.snd.comp htail)
  have hexp := Primrec.nat_mul.comp (Primrec.const 2) horder
  exact ((Primrec.nat_le.comp
    (Primrec.nat_mul.comp hnum (natPow.comp (resolution_primrec.comp hprec) hexp))
    (Primrec.nat_mul.comp hden (natPow.comp Primrec.snd hexp))).decide).to₂

theorem test_iff (p k u d i : ℕ) (hd : 0 < d) :
    test (p,k,u,d) i = true ↔ (u : ℚ) / d ≤ grid p i ^ (2*k) := by
  have hq : (0 : ℚ) < resolution p := by exact_mod_cast resolution_pos p
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  change decide _ = true ↔ _
  rw [decide_eq_true_eq, grid, div_pow, div_le_div_iff₀ hd' (pow_pos hq _)]
  norm_cast
  rw [mul_comm d]

/-- Return the first successful trial at index at most the supplied bound;
on an arbitrary bad packet with no success return the length of the scan. -/
def scan (x : GridArgs) (B : ℕ) : ℕ := (List.range (B+1)).findIdx (test x)

theorem scan_primrec : Primrec₂ scan :=
  (Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (test_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

/-- Replacing unbounded minimization by the finite scan does not change
its result when the prescribed bound passes. -/
theorem scan_eq_firstGrid (p k u d B : ℕ) (hd : 0 < d) {m : ℚ}
    (hexact : (u : ℚ) / d = m) (hB : m ≤ grid p B ^ (2*k))
    (h : ∃ i, m ≤ grid p i ^ (2*k)) :
    scan (p,k,u,d) B = firstGrid p k m h := by
  have hLe : Nat.find h ≤ B := Nat.find_min' h hB
  have hLt : Nat.find h < (List.range (B+1)).length := by simpa using Nat.lt_succ_of_le hLe
  change (List.range (B+1)).findIdx (test (p,k,u,d)) = Nat.find h
  apply (List.findIdx_eq hLt).2
  simp only [List.getElem_range]
  refine ⟨(test_iff p k u d _ hd).2 (hexact ▸ Nat.find_spec h), ?_⟩
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro hjTrue
  exact (Nat.find_min h hj) (hexact ▸ (test_iff p k u d j hd).1 hjTrue)

/-- The bound used by the actual moment code, now stated at precisely
the final index rather than only as an existential witness. -/
theorem moment_le_lastGrid {n : ℕ} (A : Code n) (p : ℕ) :
    moment A (momentOrder A p) ≤
      grid p (coarse A * resolution p + 1) ^ (2*momentOrder A p) := by
  have hq : (resolution p : ℝ) ≠ 0 := by exact_mod_cast (resolution_pos p).ne'
  have h : (coarse A : ℝ) + (grid p 1 : ℝ) =
      (grid p (coarse A * resolution p + 1) : ℝ) := by
    simp only [grid_cast, Nat.cast_one, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hc : (moment A (momentOrder A p) : ℝ) ≤
      (grid p (coarse A * resolution p + 1) : ℝ)^(2*momentOrder A p) := by
    have hg : 0 ≤ (grid p 1 : ℝ) := by rw [grid_cast]; positivity
    refine (moment_le_shifted A p).trans (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hg) ?_ _)
    rw [← h]
    exact add_le_add (norm_le_coarse A) le_rfl
  exact_mod_cast hc

/-- Numerical output is two grid numerators and the shared denominator.
The lower endpoint clips at zero by a truncated natural subtraction. -/
def endpointData (x : Request) : ℕ × ℕ × ℕ :=
  let (p,n,c,u,d) := x
  let R := resolution p
  let i := scan (p,n*c*R+1,u,d) (c*R+1)
  (i-2,i,R)

theorem endpointData_primrec : Primrec endpointData := by
  have pp : Primrec (fun x : Request => x.1) := Primrec.fst
  have ht : Primrec (fun x : Request => x.2) := Primrec.snd
  have hn := Primrec.fst.comp ht
  have hc := Primrec.fst.comp (Primrec.snd.comp ht)
  have hu := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hd := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hR := resolution_primrec.comp pp
  have hB := Primrec.succ.comp (Primrec.nat_mul.comp hc hR)
  have hk := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hn hc) hR)
  have hi := scan_primrec.comp (Primrec.pair pp (Primrec.pair hk (Primrec.pair hu hd))) hB
  exact (Primrec.pair (Primrec.nat_sub.comp hi (Primrec.const 2)) (Primrec.pair hi hR)).of_eq
    fun ⟨p,n,c,u,d⟩ => rfl

private theorem grid_sub_two (p i : ℕ) :
    grid p (i-2) = max 0 (grid p i - 2 * grid p 1) := by
  have hq : (0 : ℚ) < resolution p := by exact_mod_cast resolution_pos p
  have hrewrite : grid p i - 2 * grid p 1 = ((i:ℚ)-2) / resolution p := by
    unfold grid
    push_cast
    ring
  rw [hrewrite]
  by_cases h : 2 ≤ i
  · have h' : (2 : ℚ) ≤ (i:ℚ) := by exact_mod_cast h
    rw [max_eq_right (div_nonneg (sub_nonneg.mpr h') hq.le), grid, Nat.cast_sub h]
    rfl
  · have h' : (i:ℚ) ≤ 2 := by exact_mod_cast (show i ≤ 2 by omega)
    have hz : i-2=0 := by omega
    rw [hz, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hq.le), grid]
    simp

/-- Decode the data from the finite scan back into the two rational
endpoints of the actual bracket, with exact equality, not just an
alternative approximation. -/
def asRationals (x : ℕ × ℕ × ℕ) : ℚ × ℚ :=
  ((x.1 : ℚ) / x.2.2, (x.2.1 : ℚ) / x.2.2)

theorem bracket_from_packet {n : ℕ} (A : Code n) (p u d : ℕ) (hd : 0 < d)
    (h : (u:ℚ) / d = moment A (momentOrder A p)) :
    asRationals (endpointData (p,n,coarse A,u,d)) = bracket A p := by
  have hscan : scan (p,momentOrder A p,u,d) (coarse A*resolution p+1) = upperIndex A p :=
    scan_eq_firstGrid p (momentOrder A p) u d _ hd h (moment_le_lastGrid A p) (grid_witness A p)
  change (grid p (scan (p,momentOrder A p,u,d) (coarse A*resolution p+1)-2),
    grid p (scan (p,momentOrder A p,u,d) (coarse A*resolution p+1))) = _
  rw [hscan, grid_sub_two]
  rfl

end AFNormGridSearch

#print axioms AFNormGridSearch.scan_primrec
#print axioms AFNormGridSearch.endpointData_primrec
#print axioms AFNormGridSearch.bracket_from_packet
