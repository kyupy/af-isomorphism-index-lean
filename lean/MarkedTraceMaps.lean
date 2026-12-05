import MarkedDirectSum
import StrictTraceKernel

/-! Marked maps of strictly trace-ordered groups.
These results are purely algebraic and do not use an AF lifting theorem. -/
namespace AFPrimeObstruction
namespace MarkedTrace

open AFTraceKernel

/-- Every element in the concrete Z[1/3] subgroup admits every 3-power root. -/
theorem thirds_height (x : thirds) : Height 3 x := by
  intro n
  obtain ⟨m, z, hx⟩ := x.property
  have hn : (3 : ℚ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  let y : ℚ := (x : ℚ) / (3 : ℚ)^n
  have hy : y ∈ thirds := by
    refine ⟨n+m, z, ?_⟩
    change ((x : ℚ) / (3 : ℚ)^n) * (3 : ℚ)^(n+m) = z
    rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ hn]
    exact hx
  refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
  change (3^n : ℕ) • (y : ℚ) = ↑x
  simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, y] using mul_div_cancel₀ (x : ℚ) hn

/-- Every additive map Z[1/3] → K vanishes when K is 3-reduced. -/
theorem thirdsHom_zero {K : Type*} [AddCommGroup K] (hK : PrimeReduced 3 K) (g : thirds →+ K) :
    g = 0 := by
  ext x
  exact hK (g x) ((thirds_height x).map g)

section
variable {H K : Type*} [AddCommGroup H] [AddCommGroup K]

/-- Equip the same strict cone with the scale (1,u), for a specified kernel mark u. -/
def markedUnit (u : H) : AFTraceKernel.Group H := ((unit : AFTraceKernel.Group H).1, u)

@[simp] theorem traceQ_markedUnit (u : H) : traceQ (markedUnit u) = 1 := rfl

theorem markedUnit_orderUnit (u : H) (x : AFTraceKernel.Group H) :
    ∃ n : ℕ, Le (-(n • markedUnit u)) x ∧ Le x (n • markedUnit u) := by
  apply positive_order_unit
  · apply Or.inr
    change (0 : ℚ) < traceQ (markedUnit u)
    rw [traceQ_markedUnit]
    exact zero_lt_one
  · intro hz
    have he := congrArg traceQ hz
    change traceQ (markedUnit u) = traceQ (0 : AFTraceKernel.Group H) at he
    rw [traceQ_markedUnit, map_zero] at he
    exact one_ne_zero he

/-- Retain the trace coordinate, and apply a given homomorphism to the kernel. -/
def lift (f : H →+ K) : AFTraceKernel.Group H →+ AFTraceKernel.Group K :=
  (AddMonoidHom.id thirds).prodMap f

/-- Extract the kernel component by the inclusion into the source and projection
from the target. This definition is available even without trace preservation. -/
def extract (F : AFTraceKernel.Group H →+ AFTraceKernel.Group K) : H →+ K :=
  (AddMonoidHom.snd thirds K).comp (F.comp (AddMonoidHom.inr thirds H))

def PreservesTrace (F : AFTraceKernel.Group H →+ AFTraceKernel.Group K) : Prop :=
  ∀ x, traceQ (F x) = traceQ x

def PreservesOrder (F : AFTraceKernel.Group H →+ AFTraceKernel.Group K) : Prop :=
  ∀ ⦃x y⦄, Le x y → Le (F x) (F y)

def Positive (F : AFTraceKernel.Group H →+ AFTraceKernel.Group K) : Prop :=
  ∀ ⦃x⦄, Pos x → Pos (F x)

theorem preservesOrder_of_trace {F : AFTraceKernel.Group H →+ AFTraceKernel.Group K}
    (hF : PreservesTrace F) : PreservesOrder F := by
  rintro x y (rfl | h)
  · exact le_refl _
  · exact Or.inr (by rwa [hF x, hF y])

theorem positive_iff_order (F : AFTraceKernel.Group H →+ AFTraceKernel.Group K) :
    Positive F ↔ PreservesOrder F := by
  constructor
  · intro h x y hxy
    have hzero : Pos (y-x) := by
      have hh := le_add_right hxy (-x)
      simpa only [Pos, add_neg_cancel, sub_eq_add_neg] using hh
    have himage : Le 0 (F y - F x) := by simpa only [Pos, map_sub] using h hzero
    have hh := le_add_right himage (F x)
    simpa only [zero_add, sub_add_cancel] using hh
  · intro h x hx
    simpa only [Pos, map_zero] using h hx

@[simp] theorem lift_trace (f : H →+ K) : PreservesTrace (lift f) := fun _ => rfl

theorem lift_positive (f : H →+ K) : Positive (lift f) :=
  (positive_iff_order _).mpr (preservesOrder_of_trace (lift_trace f))

@[simp] theorem lift_markedUnit (f : H →+ K) (u : H) :
    lift f (markedUnit u) = markedUnit (f u) := rfl

@[simp] theorem extract_lift (f : H →+ K) : extract (lift f) = f := by ext x; rfl

/-- The 3-reduced target prevents a shear from trace into the target kernel. -/
theorem lift_extract (hK : PrimeReduced 3 K) (F : AFTraceKernel.Group H →+ AFTraceKernel.Group K)
    (hF : PreservesTrace F) : lift (extract F) = F := by
  let g : thirds →+ K :=
    (AddMonoidHom.snd thirds K).comp (F.comp (AddMonoidHom.inl thirds H))
  have hg := thirdsHom_zero hK g
  apply AddMonoidHom.ext
  intro x
  apply Prod.ext
  · exact Subtype.ext (hF x).symm
  · change (F (0, x.2)).2 = (F x).2
    have hx : (x.1, 0) + (0, x.2) = x := by cases x; simp
    have hz : (F (x.1, 0)).2 = 0 :=
      DFunLike.congr_fun hg x.1
    have hFx := congrArg F hx
    rw [map_add] at hFx
    have hh := congrArg Prod.snd hFx
    change (F (x.1, 0)).2 + (F (0, x.2)).2 = (F x).2 at hh
    simpa only [hz, zero_add] using hh

/-- Exact bijection of marked additive maps, with trace preservation on the
strictly ordered side. -/
def markedTraceEquiv (hK : PrimeReduced 3 K) (u : H) (v : K) :
    {F : AFTraceKernel.Group H →+ AFTraceKernel.Group K // PreservesTrace F ∧ F (markedUnit u) = markedUnit v} ≃
      {f : H →+ K // f u = v} where
  toFun F := ⟨extract F.val, by
    have hh := congrArg (fun z : AFTraceKernel.Group H →+ AFTraceKernel.Group K => z (markedUnit u))
      (lift_extract hK F.val F.property.1)
    exact congrArg Prod.snd (hh.trans F.property.2)⟩
  invFun f := ⟨lift f.val, lift_trace f.val, by rw [lift_markedUnit, f.property]⟩
  left_inv F := Subtype.ext (lift_extract hK F.val F.property.1)
  right_inv f := Subtype.ext (extract_lift f.val)

theorem markedTrace_exists_iff (hK : PrimeReduced 3 K) (u : H) (v : K) :
    (∃ F : AFTraceKernel.Group H →+ AFTraceKernel.Group K, PreservesTrace F ∧ F (markedUnit u) = markedUnit v) ↔
      ∃ f : H →+ K, f u = v := by
  let e := markedTraceEquiv hK u v
  exact ⟨fun ⟨F, hF⟩ => ⟨(e ⟨F, hF⟩).val, (e ⟨F, hF⟩).property⟩,
    fun ⟨f, hf⟩ => ⟨(e.symm ⟨f, hf⟩).val, (e.symm ⟨f, hf⟩).property⟩⟩

/-- The rational order comparisons at the tilted scale force trace preservation
for every unital positive map. This does not require reducedness. -/
theorem trace_of_positive_marked {F : AFTraceKernel.Group H →+ AFTraceKernel.Group K}
    {u : H} {v : K} (hm : F (markedUnit u) = markedUnit v) (hpos : Positive F) :
    PreservesTrace F := by
  intro x
  have hmono := (positive_iff_order F).mp hpos
  apply _root_.le_antisymm
  · by_contra! h
    obtain ⟨q, h₁, h₂⟩ := exists_between h
    have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have h₁' : (q.den : ℚ) * traceQ x < (q.num : ℚ) := by
      rw [← q.num_div_den] at h₁
      exact mul_comm (traceQ x) (q.den : ℚ) ▸ (lt_div_iff₀ hd).1 h₁
    have hh : Le (q.den • x) (q.num • markedUnit u) := Or.inr (by
      simpa only [map_nsmul, nsmul_eq_mul, map_zsmul, zsmul_eq_mul, traceQ_markedUnit, mul_one] using h₁')
    have hh' := le_trace (hmono hh)
    rw [map_nsmul F, map_zsmul F, hm] at hh'
    have h₂' : (q.num : ℚ) < (q.den : ℚ) * traceQ (F x) := by
      rw [← q.num_div_den] at h₂
      exact mul_comm (traceQ (F x)) (q.den : ℚ) ▸ (div_lt_iff₀ hd).1 h₂
    exact not_lt_of_ge (by
      simpa only [map_nsmul, nsmul_eq_mul, map_zsmul, zsmul_eq_mul, traceQ_markedUnit, mul_one] using hh') h₂'
  · by_contra! h
    obtain ⟨q, h₁, h₂⟩ := exists_between h
    have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have h₂' : (q.num : ℚ) < (q.den : ℚ) * traceQ x := by
      rw [← q.num_div_den] at h₂
      exact mul_comm (traceQ x) (q.den : ℚ) ▸ (div_lt_iff₀ hd).1 h₂
    have hh : Le (q.num • markedUnit u) (q.den • x) := Or.inr (by
      simpa only [map_nsmul, nsmul_eq_mul, map_zsmul, zsmul_eq_mul, traceQ_markedUnit, mul_one] using h₂')
    have hh' := le_trace (hmono hh)
    rw [map_nsmul F, map_zsmul F, hm] at hh'
    have h₁' : (q.den : ℚ) * traceQ (F x) < (q.num : ℚ) := by
      rw [← q.num_div_den] at h₁
      exact mul_comm (traceQ (F x)) (q.den : ℚ) ▸ (lt_div_iff₀ hd).1 h₁
    exact not_lt_of_ge (by
      simpa only [map_nsmul, nsmul_eq_mul, map_zsmul, zsmul_eq_mul, traceQ_markedUnit, mul_one] using hh') h₁'

/-- A positive map carrying the marked order unit exists exactly when there
is an additive map carrying the corresponding kernel mark. -/
theorem markedPositive_exists_iff (hK : PrimeReduced 3 K) (u : H) (v : K) :
    (∃ F : AFTraceKernel.Group H →+ AFTraceKernel.Group K,
      Positive F ∧ F (markedUnit u) = markedUnit v) ↔ ∃ f : H →+ K, f u = v := by
  rw [← markedTrace_exists_iff hK]
  exact ⟨fun ⟨F, hp, hm⟩ => ⟨F, trace_of_positive_marked hm hp, hm⟩,
    fun ⟨F, ht, hm⟩ => ⟨F, (positive_iff_order F).mpr (preservesOrder_of_trace ht), hm⟩⟩

end

section Ambient

variable {I : Type*} [DecidableEq I] (α : I → Type) [∀ i, Preorder (α i)]

abbrev StrictAmbient (α : I → Type) [∀ i, Preorder (α i)] :=
  AFTraceKernel.Group (MarkedAmbient α (PrimeTags.above 3))

/-- One common strict ordered group with two marks. This is a positive additive
endomorphism characterization and says nothing about AF realization. -/
theorem ambientMarkedPositive_iff_not_wellFounded (i : I) :
    (∃ F : StrictAmbient α →+ StrictAmbient α, Positive F ∧
      F (markedUnit (ambientRayRoot α (PrimeTags.above 3))) =
        markedUnit (ambientDescendingRoot α (PrimeTags.above 3) i)) ↔
      ¬ WellFounded ((· < ·) : α i → α i → Prop) :=
  (markedPositive_exists_iff (threeReduced_markedAmbient_standard α) _ _).trans
    (ambientMarkedEnd_iff_not_wellFounded α (PrimeTags.above 3) i)

end Ambient

end MarkedTrace
end AFPrimeObstruction
#print axioms AFPrimeObstruction.MarkedTrace.thirds_height
#print axioms AFPrimeObstruction.MarkedTrace.thirdsHom_zero
#print axioms AFPrimeObstruction.MarkedTrace.markedUnit_orderUnit
#print axioms AFPrimeObstruction.MarkedTrace.positive_iff_order
#print axioms AFPrimeObstruction.MarkedTrace.lift_positive
#print axioms AFPrimeObstruction.MarkedTrace.lift_extract
#print axioms AFPrimeObstruction.MarkedTrace.markedTraceEquiv
#print axioms AFPrimeObstruction.MarkedTrace.trace_of_positive_marked
#print axioms AFPrimeObstruction.MarkedTrace.markedPositive_exists_iff
#print axioms AFPrimeObstruction.MarkedTrace.ambientMarkedPositive_iff_not_wellFounded
