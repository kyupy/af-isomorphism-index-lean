import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The norm-free strict trace-ordered group model of the split dimension group. -/

namespace AFTraceKernel

/-- The additive subgroup of rationals of denominator a power of three. -/
def thirds : AddSubgroup ℚ where
  carrier := {r | ∃ n : ℕ, ∃ z : ℤ, r * (3 : ℚ)^n = z}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, z, hz⟩ ⟨n, w, hw⟩
    refine ⟨m + n, z * (3 : ℤ)^n + w * (3 : ℤ)^m, ?_⟩
    change (a + b) * (3 : ℚ)^(m+n) = (↑(z * (3 : ℤ)^n + w * (3 : ℤ)^m) : ℚ)
    push_cast
    calc
      _ = (a * 3^m) * 3^n + (b * 3^n) * 3^m := by rw [pow_add]; ring
      _ = _ := by rw [hz, hw]
  neg_mem' := by
    rintro a ⟨n, z, hz⟩
    exact ⟨n, -z, by simpa using congrArg Neg.neg hz⟩

abbrev Group (H : Type*) [AddCommGroup H] := thirds × H

/-- First-coordinate homomorphism. -/
def traceQ {H : Type*} [AddCommGroup H] : Group H →+ ℚ :=
  thirds.subtype.comp (AddMonoidHom.fst thirds H)

@[simp] theorem traceQ_apply {H : Type*} [AddCommGroup H] (x : Group H) :
    traceQ x = (x.1 : ℚ) := rfl

section
variable {H : Type*} [AddCommGroup H]

/-- Strict ordering: unequal elements with equal trace are incomparable. -/
def Le (x y : Group H) : Prop := x = y ∨ traceQ x < traceQ y

/-- The strict positive cone, including zero. -/
def Pos (x : Group H) : Prop := Le 0 x

/-- The distinguished order unit. -/
def unit : Group H := (⟨1, 0, 1, by norm_num⟩, 0)

@[simp] theorem traceQ_unit : traceQ (unit : Group H) = 1 := rfl

theorem le_refl (x : Group H) : Le x x := Or.inl rfl

theorem le_trace {x y : Group H} (h : Le x y) : traceQ x ≤ traceQ y := by
  rcases h with rfl | h
  · rfl
  · exact h.le

theorem le_trans {x y z : Group H} (h : Le x y) (k : Le y z) : Le x z := by
  rcases h with rfl | h
  · exact k
  · exact Or.inr (h.trans_le (le_trace k))

theorem le_antisymm {x y : Group H} (h : Le x y) (k : Le y x) : x = y := by
  rcases h with h | h
  · exact h
  · exact False.elim ((not_lt_of_ge (le_trace k)) h)

theorem le_add_right {x y : Group H} (h : Le x y) (z : Group H) :
    Le (x + z) (y + z) := by
  rcases h with rfl | h
  · exact le_refl _
  · exact Or.inr (by rw [map_add, map_add]; linarith)

theorem cone (x : Group H) : Pos x ↔ x = 0 ∨ 0 < traceQ x := by
  simp [Pos, Le, eq_comm]

theorem pos_add {x y : Group H} (h : Pos x) (k : Pos y) : Pos (x + y) :=
  le_trans k (by simpa only [zero_add] using le_add_right h y)

theorem directed (x y : Group H) : ∃ z : Group H, Le x z ∧ Le y z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (traceQ x) (traceQ y))
  have hz : traceQ (n • (unit : Group H)) = (n : ℚ) := by
    rw [map_nsmul, traceQ_unit, nsmul_eq_mul, mul_one]
  exact ⟨n • unit, Or.inr (hz ▸ (le_max_left _ _).trans_lt hn),
    Or.inr (hz ▸ (le_max_right _ _).trans_lt hn)⟩

/-- Every nonzero element of the positive cone is an order unit. -/
theorem positive_order_unit (v : Group H) (hv : Pos v) (hv₀ : v ≠ 0) (x : Group H) :
    ∃ n : ℕ, Le (-(n • v)) x ∧ Le x (n • v) := by
  have hp : 0 < traceQ v := ((cone v).1 hv).resolve_left hv₀
  obtain ⟨n, hn⟩ := exists_nat_gt (|traceQ x| / traceQ v)
  have ha : |traceQ x| < (n : ℚ) * traceQ v := (div_lt_iff₀ hp).1 hn
  have hb := abs_lt.1 ha
  refine ⟨n, Or.inr ?_, Or.inr ?_⟩
  · simpa only [map_neg, map_nsmul, nsmul_eq_mul] using hb.1
  · simpa only [map_nsmul, nsmul_eq_mul] using hb.2

theorem unit_is_order_unit (x : Group H) :
    ∃ n : ℕ, Le (-(n • (unit : Group H))) x ∧ Le x (n • unit) := by
  have hp : Pos (unit : Group H) := (cone _).2 (Or.inr (by rw [traceQ_unit]; norm_num))
  have hn : (unit : Group H) ≠ 0 := by
    intro h
    have ht := congrArg traceQ h
    simp only [traceQ_unit, map_zero] at ht
    norm_num at ht
  exact positive_order_unit unit hp hn x

theorem unperforated
    (tf : ∀ (n : ℕ), 0 < n → ∀ h : H, n • h = 0 → h = 0)
    (n : ℕ) (hn : 0 < n) (x : Group H) (h : Pos (n • x)) : Pos x := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  rcases (cone _).1 h with hz | hp
  · have hx : (n : ℚ) * traceQ x = 0 := by
      simpa only [map_nsmul, map_zero, nsmul_eq_mul] using congrArg traceQ hz
    have hq : traceQ x = 0 := (mul_eq_zero.mp hx).resolve_left hnQ.ne'
    have hh : x.2 = 0 := tf n hn x.2 (congrArg Prod.snd hz)
    exact (cone _).2 (Or.inl (Prod.ext (Subtype.ext hq) hh))
  · have hp' : 0 < (n : ℚ) * traceQ x := by
      simpa only [map_nsmul, nsmul_eq_mul] using hp
    exact (cone _).2 (Or.inr ((mul_pos_iff.mp hp').elim And.right (fun f => False.elim ((not_lt_of_ge hnQ.le) f.1))))

end

/-- Density of the concrete localization in the rationals. -/
theorem thirds_dense {a b : ℚ} (h : a < b) : ∃ r : thirds, a < (r : ℚ) ∧ (r : ℚ) < b := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (b-a)) (by norm_num : (1 : ℚ) < 3)
  have hp : (0 : ℚ) < 3^n := by positivity
  have hg : 1 < (b-a)*3^n := by
    simpa only [mul_comm] using (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  let z : ℤ := ⌊a * (3 : ℚ)^n⌋ + 1
  have h₁ : a * (3 : ℚ)^n < z := by
    simp [z]
  have h₂ : (z : ℚ) ≤ a * (3 : ℚ)^n + 1 := by
    dsimp [z]
    push_cast
    have hh := Int.floor_le (a * (3 : ℚ)^n)
    linarith
  have h₃ : (z : ℚ) < b * (3 : ℚ)^n := by
    rw [sub_mul] at hg
    linarith
  refine ⟨⟨(z : ℚ) / 3^n, n, z, ?_⟩, ?_, ?_⟩
  · field_simp [hp.ne']
  · exact (lt_div_iff₀ hp).2 h₁
  · exact (div_lt_iff₀ hp).2 h₃

theorem interpolation {H : Type*} [AddCommGroup H] (a₁ a₂ b₁ b₂ : Group H)
    (h₁₁ : Le a₁ b₁) (h₁₂ : Le a₁ b₂) (h₂₁ : Le a₂ b₁) (h₂₂ : Le a₂ b₂) :
    ∃ c, Le a₁ c ∧ Le a₂ c ∧ Le c b₁ ∧ Le c b₂ := by
  let lo := max (traceQ a₁) (traceQ a₂)
  let hi := min (traceQ b₁) (traceQ b₂)
  have hab : lo ≤ hi := le_min (max_le (le_trace h₁₁) (le_trace h₂₁))
    (max_le (le_trace h₁₂) (le_trace h₂₂))
  rcases lt_or_eq_of_le hab with h | h
  · obtain ⟨r, hr, hs⟩ := thirds_dense h
    exact ⟨(r, 0), Or.inr ((le_max_left _ _).trans_lt hr),
      Or.inr ((le_max_right _ _).trans_lt hr), Or.inr (hs.trans_le (min_le_left _ _)),
      Or.inr (hs.trans_le (min_le_right _ _))⟩
  · obtain ⟨a, ha, hqa⟩ : ∃ a, (a = a₁ ∨ a = a₂) ∧ traceQ a = lo := by
      rcases le_total (traceQ a₁) (traceQ a₂) with t | t
      · exact ⟨a₂, Or.inr rfl, (max_eq_right t).symm⟩
      · exact ⟨a₁, Or.inl rfl, (max_eq_left t).symm⟩
    obtain ⟨b, hb, hqb⟩ : ∃ b, (b = b₁ ∨ b = b₂) ∧ traceQ b = hi := by
      rcases le_total (traceQ b₁) (traceQ b₂) with t | t
      · exact ⟨b₁, Or.inl rfl, (min_eq_left t).symm⟩
      · exact ⟨b₂, Or.inr rfl, (min_eq_right t).symm⟩
    have he : Le a b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
    have eq : a = b := by
      rcases he with he | he
      · exact he
      · rw [hqa, hqb, h] at he
        exact (lt_irrefl _ he).elim
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · rw [eq]
      rcases hb with rfl | rfl <;> assumption
    · rw [eq]
      rcases hb with rfl | rfl <;> assumption
    · rcases ha with rfl | rfl <;> assumption
    · rcases ha with rfl | rfl <;> assumption

section
variable {H : Type*} [AddCommGroup H]

/-- The canonical normalized real-valued state. -/
noncomputable def traceR : Group H →+ ℝ :=
  (Rat.castHom ℝ).toAddMonoidHom.comp traceQ

theorem traceR_apply (x : Group H) : traceR x = (traceQ x : ℝ) := rfl

theorem traceR_unit : traceR (unit : Group H) = 1 := by
  rw [traceR_apply, traceQ_unit]
  norm_num

theorem traceR_mono {x y : Group H} (h : Le x y) : traceR x ≤ traceR y := by
  rw [traceR_apply, traceR_apply]
  exact_mod_cast le_trace h

theorem lower_comparison (x : Group H) (m : ℤ) (n : ℕ)
    (h : (m : ℚ) < (n : ℚ) * traceQ x) : Le (m • unit) (n • x) :=
  Or.inr (by simpa only [map_zsmul, traceQ_unit, zsmul_eq_mul, mul_one,
    map_nsmul, nsmul_eq_mul] using h)

theorem upper_comparison (x : Group H) (m : ℤ) (n : ℕ)
    (h : (n : ℚ) * traceQ x < (m : ℚ)) : Le (n • x) (m • unit) :=
  Or.inr (by simpa only [map_zsmul, traceQ_unit, zsmul_eq_mul, mul_one,
    map_nsmul, nsmul_eq_mul] using h)


/-- Rational numbers whose denominator and numerator give a lower order comparison. -/
def lowerCuts (x : Group H) : Set ℝ :=
  {r | ∃ q : ℚ, r = (q : ℝ) ∧ Le (q.num • unit) (q.den • x)}

/-- The first-coordinate trace is the least upper bound of its rational order cut. -/
theorem trace_isLUB (x : Group H) : IsLUB (lowerCuts x) (traceR x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, rfl, hq⟩
    have he := le_trace hq
    simp only [map_zsmul, zsmul_eq_mul, traceQ_unit, mul_one, map_nsmul, nsmul_eq_mul] at he
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, traceR_apply]
    apply (div_le_iff₀ hd).2
    rw [mul_comm]
    exact_mod_cast he
  · intro b hb
    by_contra! h
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have ht : (q.num : ℚ) < (q.den : ℚ) * traceQ x := by
      rw [Rat.cast_def, traceR_apply] at h₂
      have he := (div_lt_iff₀ hd).1 h₂
      rw [mul_comm] at he
      exact_mod_cast he
    exact (not_lt_of_ge (hb ⟨q, rfl, lower_comparison x q.num q.den ht⟩)) h₁

/-- Rational comparisons with integer multiples of the unit force every normalized state. -/
theorem state_unique (f : Group H →+ ℝ) (fu : f unit = 1)
    (fm : ∀ ⦃x y⦄, Le x y → f x ≤ f y) : f = traceR := by
  ext x
  rcases lt_trichotomy (f x) (traceR x) with h | h | h
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def] at h₁ h₂
    have h₂' : (q.num : ℝ) < (q.den : ℝ) * (traceQ x : ℝ) := by
      rw [traceR_apply] at h₂
      simpa only [mul_comm] using (div_lt_iff₀ hd).1 h₂
    have ht : (q.num : ℚ) < (q.den : ℚ) * traceQ x := by exact_mod_cast h₂'
    have hg := fm (lower_comparison x q.num q.den ht)
    simp only [map_zsmul, fu, zsmul_eq_mul, mul_one, map_nsmul, nsmul_eq_mul] at hg
    have h₁' := (lt_div_iff₀ hd).1 h₁
    linarith
  · exact h
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def] at h₁ h₂
    have h₁' : (q.den : ℝ) * (traceQ x : ℝ) < (q.num : ℝ) := by
      rw [traceR_apply] at h₁
      simpa only [mul_comm] using (lt_div_iff₀ hd).1 h₁
    have ht : (q.den : ℚ) * traceQ x < (q.num : ℚ) := by exact_mod_cast h₁'
    have hg := fm (upper_comparison x q.num q.den ht)
    simp only [map_zsmul, fu, zsmul_eq_mul, mul_one, map_nsmul, nsmul_eq_mul] at hg
    have h₂' := (div_lt_iff₀ hd).1 h₂
    linarith

end

/-- A scaled order isomorphism in the (unbundled) strict order. -/
structure ScaledIso (H K : Type*) [AddCommGroup H] [AddCommGroup K] where
  equiv : Group H ≃+ Group K
  map_unit : equiv unit = unit
  map_le : ∀ x y, Le (equiv x) (equiv y) ↔ Le x y

namespace ScaledIso

variable {H K : Type*} [AddCommGroup H] [AddCommGroup K]

def symm (e : ScaledIso H K) : ScaledIso K H where
  equiv := e.equiv.symm
  map_unit := e.equiv.injective (by rw [e.equiv.apply_symm_apply, e.map_unit])
  map_le := by
    intro x y
    simpa only [e.equiv.apply_symm_apply] using
      (e.map_le (e.equiv.symm x) (e.equiv.symm y)).symm

theorem preserves_traceQ (e : ScaledIso H K) (x : Group H) :
    traceQ (e.equiv x) = traceQ x := by
  have hs := state_unique (traceR.comp e.equiv.toAddMonoidHom)
    (by change traceR (e.equiv unit) = 1; rw [e.map_unit, traceR_unit])
    (fun {a b} h => traceR_mono ((e.map_le a b).2 h))
  have h := DFunLike.congr_fun hs x
  change traceR (e.equiv x) = traceR x at h
  exact Rat.cast_injective h

theorem first_of_zero (e : ScaledIso H K) (h : H) :
    (e.equiv (0, h)).1 = 0 := by
  apply Subtype.ext
  change traceQ (e.equiv (0, h)) = 0
  rw [e.preserves_traceQ]
  rfl

/-- Recover the additive equivalence between the two trace kernels. -/
def recoverKernel (e : ScaledIso H K) : H ≃+ K where
  toFun h := (e.equiv (0, h)).2
  invFun k := (e.equiv.symm (0, k)).2
  left_inv h := by
    change (e.equiv.symm (0, (e.equiv (0, h)).2)).2 = h
    have he : (0, (e.equiv (0, h)).2) = e.equiv (0, h) :=
      Prod.ext (e.first_of_zero h).symm rfl
    rw [he, e.equiv.symm_apply_apply]
  right_inv k := by
    change (e.equiv (0, (e.equiv.symm (0, k)).2)).2 = k
    have he : (0, (e.equiv.symm (0, k)).2) = e.equiv.symm (0, k) :=
      Prod.ext (e.symm.first_of_zero k).symm rfl
    rw [he, e.equiv.apply_symm_apply]
  map_add' h k := by
    have hp : ((0, h) : Group H) + (0, k) = (0, h + k) := Prod.ext (zero_add _) rfl
    rw [← hp, map_add]
    rfl

/-- Extend an additive equivalence on kernels by the identity on the trace coordinate. -/
def fromKernel (e : H ≃+ K) : ScaledIso H K where
  equiv := AddEquiv.prodCongr (AddEquiv.refl thirds) e
  map_unit := by
    change ((unit : Group H).1, e 0) = ((unit : Group K).1, (0 : K))
    rw [map_zero]
    rfl
  map_le := by
    intro x y
    unfold Le
    exact or_congr ((AddEquiv.prodCongr (AddEquiv.refl thirds) e).injective.eq_iff) Iff.rfl

end ScaledIso

theorem scaled_iso_iff {H K : Type*} [AddCommGroup H] [AddCommGroup K] :
    Nonempty (ScaledIso H K) ↔ Nonempty (H ≃+ K) :=
  ⟨fun ⟨e⟩ => ⟨e.recoverKernel⟩, fun ⟨e⟩ => ⟨ScaledIso.fromKernel e⟩⟩

#print axioms directed
#print axioms interpolation
#print axioms unit_is_order_unit
#print axioms unperforated
#print axioms trace_isLUB
#print axioms state_unique
#print axioms scaled_iso_iff

end AFTraceKernel
