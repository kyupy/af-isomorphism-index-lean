import DenseStageCode
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Rat.Floor

/-! Exact trace-moment certificates for the operator norm of a
Gaussian-rational matrix. No spectral data enter the executable code. -/
namespace AFEffectiveMatrixNorm

open Matrix AFDenseStageCode
open scoped Matrix.Norms.L2Operator ComplexOrder

abbrev Code (n : ℕ) := Matrix (Fin n) (Fin n) QI

variable {n : ℕ}

/-- Complex semantics; only used in the specification and correctness proofs. -/
def denote (A : Code n) : Matrix (Fin n) (Fin n) ℂ := A.map scalar

def matMul (A B : Code n) : Code n :=
  Matrix.of fun i j ↦ ∑ k, qmul (A i k) (B k j)

def matStar (A : Code n) : Code n :=
  Matrix.of fun i j ↦ qstar (A j i)

def matOne (n : ℕ) : Code n := Matrix.diagonal fun _ ↦ ((1,0) : QI)

theorem denote_mul (A B : Code n) : denote (matMul A B) = denote A * denote B := by
  ext i j
  simp only [denote, matMul, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    scalar_sum, scalar_mul]

theorem denote_star (A : Code n) : denote (matStar A) = (denote A)ᴴ := by
  ext i j
  exact scalar_star _

theorem denote_one : denote (matOne n) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [denote, matOne, AFDenseStageCode.scalar]; rfl
  · simp [denote, matOne, h]

/-- Materialize the finite matrix before multiplying again, avoiding
exponential recomputation of entries in a function-valued matrix. -/
def cacheMat (A : Code n) : Code n :=
  let rows := Array.ofFn fun i : Fin n ↦ Array.ofFn fun j : Fin n ↦ A i j
  Matrix.of fun i j ↦ (((rows[i.val]?).getD #[])[j.val]?).getD 0

theorem cacheMat_eq (A : Code n) : cacheMat A = A := by
  apply Matrix.ext
  intro i j
  simp only [cacheMat, Matrix.of_apply, Array.getElem?_ofFn, dite_eq_left i.isLt,
    dite_eq_left j.isLt, Option.getD_some]

def matPow (A : Code n) : ℕ → Code n
  | 0 => matOne n
  | k+1 => cacheMat (matMul (matPow A k) A)

theorem denote_pow (A : Code n) (k : ℕ) : denote (matPow A k) = (denote A)^k := by
  induction k with
  | zero => simpa only [matPow, pow_zero] using denote_one (n := n)
  | succ k ih => rw [matPow, cacheMat_eq, denote_mul, ih, pow_succ]

/-- Tr((A* A)^k) is real. The code computes its real rational component. -/
def moment (A : Code n) (k : ℕ) : ℚ :=
  (Matrix.trace (matPow (matMul (matStar A) A) k)).1

theorem moment_exact (A : Code n) (k : ℕ) :
    (moment A k : ℝ) = (((denote A)ᴴ * denote A)^k).trace.re := by
  have hd := denote_pow (matMul (matStar A) A) k
  rw [denote_mul, denote_star] at hd
  rw [← hd]
  change (scalar ((matPow (matMul (matStar A) A) k).trace)).re = _
  simp only [denote, Matrix.trace, Matrix.diag, Matrix.map_apply, scalar_sum]

private theorem trace_unitary_conj (u : unitary (Matrix (Fin n) (Fin n) ℂ))
    (D : Matrix (Fin n) (Fin n) ℂ) :
    (Unitary.conjStarAlgAut ℂ _ u D).trace = D.trace := by
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul]

/-- From the spectral theorem only in the proof: on a positive Gram matrix,
the norm is the largest eigenvalue and the trace moment is the sum of powers. -/
theorem complex_moment_bounds (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hk : 0 < k) :
    ‖A‖^(2*k) ≤ ((Aᴴ*A)^k).trace.re ∧
    ((Aᴴ*A)^k).trace.re ≤ (n : ℝ) * ‖A‖^(2*k) := by
  let G := Aᴴ*A
  have hp : G.PosSemidef := posSemidef_conjTranspose_mul_self A
  let h := hp.isHermitian
  let eigs := h.eigenvalues
  let v : Fin n → ℂ := fun i ↦ (eigs i : ℂ)
  let D := Matrix.diagonal v
  have hs : G = Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary D := h.spectral_theorem
  have hn : ‖G‖ = ‖v‖ := by
    calc
      ‖G‖ = ‖Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary D‖ := congrArg norm hs
      _ = ‖v‖ := by
        simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
          CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, D, l2_opNorm_diagonal]
  have hg : ‖G‖ = ‖A‖^2 := by simpa only [G, pow_two] using l2_opNorm_conjTranspose_mul_self A
  have ht : (G^k).trace.re = ∑ i, (eigs i)^k := by
    have ht' : (G^k).trace = ∑ i, (v i)^k := by
      calc
        (G^k).trace = (Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary (D^k)).trace := by
          rw [map_pow, ← hs]
        _ = ∑ i, (v i)^k := by
          rw [trace_unitary_conj]
          simp [D, diagonal_pow]
    rw [ht']
    simp [v, ← Complex.ofReal_pow]
  have heig (i : Fin n) : 0 ≤ eigs i := hp.eigenvalues_nonneg i
  have hv (i : Fin n) : ‖v i‖ = eigs i := by
    simp [v, Real.norm_eq_abs, abs_of_nonneg (heig i)]
  have hsum : 0 ≤ ∑ i, eigs i ^ k :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (heig i) _
  have hlow : ‖v‖^k ≤ ∑ i, eigs i^k := by
    by_cases hn' : n = 0
    · subst n
      have hz : v = 0 := by funext i; exact i.elim0
      rw [hz, norm_zero, zero_pow hk.ne']
      exact hsum
    · let i0 : Fin n := ⟨0,Nat.pos_of_ne_zero hn'⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun i ↦ ‖v i‖) ⟨i0, Finset.mem_univ _⟩
      have hvLe : ‖v‖ ≤ ‖v i‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg (v i))).2 (fun j ↦ hi j (Finset.mem_univ j))
      rw [hv] at hvLe
      exact (pow_le_pow_left₀ (norm_nonneg _) hvLe k).trans
        (Finset.single_le_sum (fun j _ ↦ pow_nonneg (heig j) k) (Finset.mem_univ i))
  have hupp : (∑ i, eigs i^k) ≤ (n : ℝ)*‖v‖^k := by
    calc
      _ ≤ ∑ _i : Fin n, ‖v‖^k :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (heig i) (by rw [← hv]; exact norm_le_pi_norm v i) _
      _ = _ := by simp [nsmul_eq_mul]
  change ‖A‖^(2*k) ≤ (G^k).trace.re ∧ (G^k).trace.re ≤ (n : ℝ)*‖A‖^(2*k)
  rw [ht, pow_mul, ← hg, hn]
  exact ⟨hlow, hupp⟩

theorem moment_bounds (A : Code n) (k : ℕ) (hk : 0 < k) :
    ‖denote A‖^(2*k) ≤ (moment A k : ℝ) ∧
    (moment A k : ℝ) ≤ (n : ℝ) * ‖denote A‖^(2*k) := by
  rw [moment_exact]
  exact complex_moment_bounds (denote A) k hk

/-! A dyadic enclosure via a quantitative Bernoulli bound. Searching only
tests rational dyadic powers against an exact rational moment. -/

def coarse (A : Code n) : ℕ := ⌈moment A 1⌉₊ + 1

theorem norm_le_coarse (A : Code n) : ‖denote A‖ ≤ (coarse A : ℝ) := by
  have h₁ : ‖denote A‖^2 ≤ (moment A 1 : ℝ) := by
    simpa using (moment_bounds A 1 (by decide)).1
  have h₂ : (moment A 1 : ℝ) ≤ (⌈moment A 1⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil (moment A 1)
  unfold coarse
  push_cast
  nlinarith [sq_nonneg (‖denote A‖ - 1/2)]

def resolution (p : ℕ) : ℕ := 2^(p+1)

theorem resolution_pos (p : ℕ) : 0 < resolution p :=
  pow_pos (by decide) _

def grid (p i : ℕ) : ℚ := (i : ℚ) / resolution p

theorem grid_cast (p i : ℕ) : (grid p i : ℝ) = (i : ℝ) / resolution p := by
  simp [grid]

def momentOrder (A : Code n) (p : ℕ) : ℕ := n * coarse A * resolution p + 1

theorem momentOrder_pos (A : Code n) (p : ℕ) : 0 < momentOrder A p := by
  unfold momentOrder
  omega

private theorem bernoulli_scaled (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (a k : ℕ) (hk : 0 < k) (h : (a : ℝ)*r ≤ (k : ℝ)*d) :
    (a : ℝ)*r^k ≤ (r+d)^k := by
  rcases eq_or_lt_of_le hr with hzero | hr'
  · rw [← hzero, zero_pow hk.ne', mul_zero, zero_add]
    exact pow_nonneg hd _
  · have h' : (a : ℝ) ≤ 1 + (k : ℝ)*(d/r) := by
      rw [← mul_div_assoc]
      have hh : (a : ℝ) ≤ (k : ℝ)*d/r := (le_div_iff₀ hr').2 h
      linarith
    calc
      _ ≤ (1+(k : ℝ)*(d/r))*r^k := mul_le_mul_of_nonneg_right h' (pow_nonneg hr _)
      _ ≤ (1+d/r)^k*r^k := mul_le_mul_of_nonneg_right
        (one_add_mul_le_pow (by linarith [div_nonneg hd hr]) k) (pow_nonneg hr _)
      _ = _ := by
        rw [← mul_pow]
        congr 1
        field_simp

/-- Raising the target by one grid step is already enough to pass the
rational test, even if the top eigenvalue has high multiplicity. -/
theorem moment_le_shifted (A : Code n) (p : ℕ) :
    (moment A (momentOrder A p) : ℝ) ≤
      (‖denote A‖ + (grid p 1 : ℝ))^(2*momentOrder A p) := by
  have hq : 0 < (resolution p : ℝ) := by exact_mod_cast resolution_pos p
  have hk := momentOrder_pos A p
  refine (moment_bounds A _ hk).2.trans (bernoulli_scaled _ _ (norm_nonneg _)
    (by rw [grid_cast]; positivity) n _ (by omega) ?_)
  rw [grid_cast, Nat.cast_one, mul_one_div, le_div_iff₀ hq]
  calc
    (n : ℝ)*‖denote A‖*(resolution p : ℝ) ≤ (n : ℝ)*(coarse A : ℝ)*(resolution p : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_le_coarse A) (by positivity)) hq.le
    _ ≤ ((2 * momentOrder A p : ℕ) : ℝ) := by
      unfold momentOrder
      push_cast
      have hnn : 0 ≤ (n : ℝ)*(coarse A : ℝ)*(resolution p : ℝ) := by positivity
      linarith

theorem grid_witness (A : Code n) (p : ℕ) :
    ∃ i : ℕ, moment A (momentOrder A p) ≤ grid p i ^ (2*momentOrder A p) := by
  refine ⟨coarse A * resolution p + 1, ?_⟩
  have hq : (resolution p : ℝ) ≠ 0 := by exact_mod_cast (resolution_pos p).ne'
  have h : (coarse A : ℝ) + (grid p 1 : ℝ) = (grid p (coarse A * resolution p + 1) : ℝ) := by
    simp only [grid_cast, Nat.cast_one, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hc : (moment A (momentOrder A p) : ℝ) ≤
      (grid p (coarse A * resolution p + 1) : ℝ)^(2*momentOrder A p) := by
    have hg : 0 ≤ (grid p 1 : ℝ) := by
      rw [grid_cast]
      positivity
    refine (moment_le_shifted A p).trans (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hg) ?_ _)
    rw [← h]
    exact add_le_add (norm_le_coarse A) le_rfl
  exact_mod_cast hc

/-- Separating exact search arguments from the matrix computation means
the rational moment is evaluated once before it is used as the search target. -/
def firstGrid (p k : ℕ) (t : ℚ) (h : ∃ i, t ≤ grid p i ^ (2*k)) : ℕ :=
  Nat.find h

def upperIndex (A : Code n) (p : ℕ) : ℕ :=
  firstGrid p (momentOrder A p) (moment A (momentOrder A p)) (grid_witness A p)

def upper (A : Code n) (p : ℕ) : ℚ := grid p (upperIndex A p)

def lower (A : Code n) (p : ℕ) : ℚ := max 0 (upper A p - 2 * grid p 1)

def bracket (A : Code n) (p : ℕ) : ℚ × ℚ := (lower A p, upper A p)

theorem upper_sound (A : Code n) (p : ℕ) : ‖denote A‖ ≤ (upper A p : ℝ) := by
  have he : 2*momentOrder A p ≠ 0 := by have := momentOrder_pos A p; omega
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by unfold upper; rw [grid_cast]; positivity) he).mp
  apply (moment_bounds A _ (momentOrder_pos A p)).1.trans
  have hs := @Nat.find_spec (fun i ↦ moment A (momentOrder A p) ≤ grid p i ^ (2*momentOrder A p)) _ (grid_witness A p)
  change moment A (momentOrder A p) ≤ upper A p ^ (2*momentOrder A p) at hs
  exact_mod_cast hs

theorem lower_sound (A : Code n) (p : ℕ) : (lower A p : ℝ) ≤ ‖denote A‖ := by
  have hq : 0 < (resolution p : ℝ) := by exact_mod_cast resolution_pos p
  have hg : 0 < (grid p 1 : ℝ) := by rw [grid_cast]; positivity
  unfold lower
  push_cast
  refine max_le (norm_nonneg _) ?_
  by_contra! h
  let i := upperIndex A p
  have hi : 0 < i := by
    by_contra! hz
    have hzero : i = 0 := by omega
    have hu : (upper A p : ℝ) = 0 := by
      show (grid p i : ℝ) = 0
      simp [grid_cast, hzero]
    rw [hu] at h
    linarith [norm_nonneg (denote A)]
  have hprev : (grid p (i-1) : ℝ) = (upper A p : ℝ) - (grid p 1 : ℝ) := by
    change (grid p (i-1) : ℝ) = (grid p i : ℝ) - (grid p 1 : ℝ)
    rw [grid_cast, grid_cast, grid_cast, Nat.cast_sub (by omega)]
    simp only [Nat.cast_one, sub_div]
  have hh : (moment A (momentOrder A p) : ℝ) ≤
      (grid p (i-1) : ℝ)^(2*momentOrder A p) := by
    refine (moment_le_shifted A p).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [hprev]
    linarith
  have htest : moment A (momentOrder A p) ≤ grid p (i-1)^(2*momentOrder A p) := by exact_mod_cast hh
  exact (Nat.find_min (grid_witness A p) (show i - 1 < i by omega)) htest

theorem bracket_width (A : Code n) (p : ℕ) :
    upper A p - lower A p ≤ 1/(2^p : ℚ) := by
  have h₁ : upper A p - lower A p ≤ 2 * grid p 1 := by
    have := le_max_right (0 : ℚ) (upper A p - 2 * grid p 1)
    unfold lower
    linarith
  refine h₁.trans_eq ?_
  unfold grid resolution
  push_cast
  rw [pow_succ]
  have hq : (2^p : ℚ) ≠ 0 := by positivity
  field_simp

theorem bracket_correct (A : Code n) (p : ℕ) :
    ((bracket A p).1 : ℝ) ≤ ‖denote A‖ ∧ ‖denote A‖ ≤ ((bracket A p).2 : ℝ) ∧
    (bracket A p).2 - (bracket A p).1 ≤ 1/(2^p : ℚ) :=
  ⟨lower_sound A p, upper_sound A p, bracket_width A p⟩

private def test35 : Code 1 := fun _ _ ↦ (3,4)
private def testRankOne : Code 2 := fun _ _ ↦ (1,0)


end AFEffectiveMatrixNorm
