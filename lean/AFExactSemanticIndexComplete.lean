import AFProtocolNormUpper
import AFTreePostfixAdapter
import AFExactNumericVerifiedJoin
open scoped Matrix.Norms.L2Operator

namespace AFExactUpper
open AFProtocolNormUpper Filter Topology
open scoped Topology

/-- Every quantified object inside this formula is a natural number. The
rational endpoints are the decoded output of a bounded computation. -/
def Fits (raw target : ℕ) (W : ℕ → ℕ) : Prop :=
  let j := imageAt W
  let d := difference
  let zeroTerm := op 0 0 0
  let lc := comparison target (d 0 0) target
  let uc := fun word => comparison target word target (d 0 0)
  (∀ i k, ∃ N, ∀ m ≥ N, ∀ n ≥ N, uc (d (j i m) (j i n)) (eps k)) ∧
  (∀ r i l k, ∃ N, ∀ n ≥ N, uc (d (j (op r i l) n) (op r (j i n) (j l n))) (eps k)) ∧
  (∀ i k, ∃ l N, ∀ n ≥ N, uc (d (j l n) i) (eps k)) ∧
  (∀ i p, ∃ s, (enclosure raw i p s).isSome = true) ∧
  (∀ i p s, match enclosure raw i p s with
    | none => True
    | some b => b.2 - b.1 ≤ eps p ∧
        ∀ k, ∃ N, ∀ n ≥ N,
          lc (d (j i n) zeroTerm) (eps k - b.1) ∧
          uc (d (j i n) zeroTerm) (b.2 + eps k))

variable {A : Type} [CStarAlgebra A]

noncomputable def pt (g : ℕ → A) : ℕ → A := foldTerm g (algOp A)

theorem pt_diff (g : ℕ → A) (i j : ℕ) :
    ‖pt g (difference i j)‖ = dist (pt g i) (pt g j) := by
  rw [pt,difference,foldTerm_op,dist_eq_norm]
  rfl

theorem pt_zero (g : ℕ → A) : pt g (op 0 0 0) = 0 := by
  rw [pt,foldTerm_op]
  rfl

theorem pt_diff_zero (g : ℕ → A) (i : ℕ) :
    ‖pt g (difference i (op 0 0 0))‖ = ‖pt g i‖ := by
  rw [pt_diff,pt_zero,dist_zero_right]

theorem comp_dist {target : ℕ} {g : ℕ → A} (valid : Valid target (fun t => ‖pt g t‖))
    (i j : ℕ) (q : ℚ) :
    comparison target (difference i j) target (difference 0 0) q ↔
      dist (pt g i) (pt g j) < (q : ℝ) := by
  simpa only [pt_diff,dist_self,zero_add] using
    comparison_iff valid valid (difference i j) (difference 0 0) q

theorem comp_norm_hi {target : ℕ} {g : ℕ → A} (valid : Valid target (fun t => ‖pt g t‖))
    (i : ℕ) (q : ℚ) :
    comparison target (difference i (op 0 0 0)) target (difference 0 0) q ↔
      ‖pt g i‖ < (q : ℝ) := by
  simpa only [pt_diff_zero,pt_diff g 0 0,dist_self,zero_add] using
    comparison_iff valid valid (difference i (op 0 0 0)) (difference 0 0) q

theorem comp_norm_lo {target : ℕ} {g : ℕ → A} (valid : Valid target (fun t => ‖pt g t‖))
    (i : ℕ) (q : ℚ) :
    comparison target (difference 0 0) target (difference i (op 0 0 0)) q ↔
      (0 : ℝ) < ‖pt g i‖ + (q : ℝ) := by
  simpa only [pt_diff_zero,pt_diff g 0 0,dist_self] using
    comparison_iff valid valid (difference 0 0) (difference i (op 0 0 0)) q

theorem epsPos (k : ℕ) : 0 < (eps k : ℝ) := by simp [eps]

theorem epsSmall {t : ℝ} (h : 0 < t) : ∃ k, (eps k : ℝ) < t := by
  simpa only [eps,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    (exists_pow_lt_of_lt_one h (show (1/2 : ℝ) < 1 by norm_num))

theorem le_of_eps {a b : ℝ} (h : ∀ k, a ≤ b + (eps k : ℝ)) : a ≤ b := by
  by_contra! hk
  obtain ⟨k,hk'⟩ := epsSmall (sub_pos.mpr hk)
  linarith [h k]

theorem tendsto_op (r : ℕ) (x y : ℕ → A) (a b : A)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => algOp A r (x n) (y n)) atTop (𝓝 (algOp A r a b)) := by
  match r with
  | 0 => exact tendsto_const_nhds
  | 1 => exact tendsto_const_nhds
  | 2 => exact hx.add hy
  | 3 => exact hx.mul hy
  | 4 => exact hx.star
  | 5 => exact hx.sub hy
  | 6 => exact hx.const_smul _
  | k+7 => exact hx.const_smul _

theorem word_eq (v : ℕ → A) (cos : ∀ r i j, v (op r i j) = algOp A r (v i) (v j))
    (n : ℕ) : v n = pt (fun i => v (Nat.pair 0 i)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [pt,foldTerm.eq_1]
    split
    · rename_i h
      exact congrArg v (by rw [← h,Nat.pair_unpair])
    · rename_i h
      have hp := Nat.unpair_add_le n
      have h1 := Nat.unpair_left_le n.unpair.2
      have h2 := Nat.unpair_right_le n.unpair.2
      have h' : op (n.unpair.1 - 1) n.unpair.2.unpair.1 n.unpair.2.unpair.2 = n := by
        unfold op
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h),Nat.pair_unpair,Nat.pair_unpair]
      nth_rw 1 [← h']
      rw [cos,ih _ (by omega : n.unpair.2.unpair.1 < n),
        ih _ (by omega : n.unpair.2.unpair.2 < n)]
      rfl

def Presents (raw : ℕ) (A : Type) [CStarAlgebra A] : Prop :=
  ∃ g : ℕ → A, DenseRange (pt g) ∧ Valid raw (fun t => ‖pt g t‖)

theorem fits_iff_presents {raw target : ℕ} {g : ℕ → A} (hd : DenseRange (pt g))
    (valid : Valid target (fun t => ‖pt g t‖)) :
    (∃ W : ℕ → ℕ, Fits raw target W) ↔ Presents raw A := by
  let a := pt g
  let ζ := op 0 0 0
  have hzero : a ζ = 0 := pt_zero g
  have ha (r i j : ℕ) : a (op r i j) = algOp A r (a i) (a j) := foldTerm_op g _ r i j
  constructor
  · rintro ⟨W,hW⟩
    let w := imageAt W
    let B (i n : ℕ) := a (w i n)
    obtain ⟨hc,ho,hs,ht,hN⟩ := hW
    have hy (i : ℕ) : ∃ y, Tendsto (B i) atTop (𝓝 y) := by
      apply cauchySeq_tendsto_of_complete
      apply Metric.cauchySeq_iff.mpr
      intro δ hδ
      obtain ⟨k,hk⟩ := epsSmall hδ
      obtain ⟨N,hN⟩ := hc i k
      exact ⟨N,fun m hm n hn => ((comp_dist valid _ _ _).mp (hN m hm n hn)).trans hk⟩
    choose v hv using hy
    have hOp (r i j : ℕ) : v (op r i j) = algOp A r (v i) (v j) := by
      have hLim := (hv (op r i j)).dist (tendsto_op r _ _ _ _ (hv i) (hv j))
      apply dist_le_zero.mp
      apply le_of_eps
      intro k
      rw [zero_add]
      obtain ⟨N,hN⟩ := ho r i j k
      apply le_of_tendsto hLim
      apply eventually_atTop.mpr
      refine ⟨N, fun n hn => ?_⟩
      have hn' := (comp_dist valid _ _ _).mp (hN n hn)
      change dist (a (w (op r i j) n)) (a (op r (w i n) (w j n))) < (eps k : ℝ) at hn'
      rw [ha] at hn'
      exact hn'.le
    have hDense : DenseRange v := by
      apply Metric.denseRange_iff.mpr
      intro y δ hδ
      obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hd y (δ/2) (by linarith)
      obtain ⟨k,hk⟩ := epsSmall (show 0 < δ/2 by linarith)
      obtain ⟨i,N,hN⟩ := hs j k
      have hx := le_of_tendsto ((hv i).dist (tendsto_const_nhds (x := a j)))
        (eventually_atTop.mpr ⟨N,fun n hn => ((comp_dist valid _ _ _).mp (hN n hn)).le⟩)
      refine ⟨i,?_⟩
      linarith [dist_triangle y (a j) (v i), dist_comm (a j) (v i)]
    let u := fun i => v (Nat.pair 0 i)
    have huv : pt u = v := funext fun i => (word_eq v hOp i).symm
    refine ⟨u,huv ▸ hDense,?_,?_⟩
    · intro i p
      obtain ⟨s,hs⟩ := ht i p
      cases hb : enclosure raw i p s with
      | none => simp [hb] at hs
      | some b => exact ⟨s,b,hb⟩
    · intro i p s b hb
      have hnear : b.2 - b.1 ≤ eps p ∧
          ∀ k, ∃ N, ∀ n ≥ N,
            comparison target (difference 0 0) target (difference (w i n) ζ) (eps k - b.1) ∧
            comparison target (difference (w i n) ζ) target (difference 0 0) (b.2 + eps k) := by
        have h := hN i p s
        rw [hb] at h
        exact h
      rw [huv]
      refine ⟨?_,?_,hnear.1⟩
      · apply le_of_eps
        intro k
        obtain ⟨N,hN⟩ := hnear.2 k
        apply ge_of_tendsto ((hv i).norm.add (tendsto_const_nhds (x := (eps k : ℝ))))
        exact eventually_atTop.mpr ⟨N,fun n hn => by
          have hm := (comp_norm_lo valid _ _).mp (hN n hn).1
          rw [Rat.cast_sub] at hm
          change (b.1 : ℝ) ≤ ‖B i n‖ + (eps k : ℝ)
          linarith⟩
      · apply le_of_eps
        intro k
        obtain ⟨N,hN⟩ := hnear.2 k
        apply le_of_tendsto (hv i).norm
        exact eventually_atTop.mpr ⟨N,fun n hn => by
          simpa only [Rat.cast_add] using ((comp_norm_hi valid _ _).mp (hN n hn).2).le⟩
  · rintro ⟨u,hu,hvalid⟩
    let v := pt u
    have hop (r i j : ℕ) : v (op r i j) = algOp A r (v i) (v j) := foldTerm_op u _ r i j
    have hb (i : ℕ) : ∃ b : ℕ → ℕ, Tendsto (fun n => a (b n)) atTop (𝓝 (v i)) := by
      obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp (hd (v i))
      choose b hb using hs
      exact ⟨b, (show (fun n => a (b n)) = s from funext hb).symm ▸ hl⟩
    choose b hb using hb
    let W := fun n : ℕ => b n.unpair.1 n.unpair.2
    have hW (i n : ℕ) : imageAt W i n = b i n := by simp [imageAt,W]
    refine ⟨W,?_,?_,?_,?_,?_⟩
    · intro i k
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ((hb i).cauchySeq) _ (epsPos k)
      exact ⟨N,fun m hm n hn => (comp_dist valid _ _ _).mpr (by simpa only [hW] using hN m hm n hn)⟩
    · intro r i j k
      have hT := tendsto_op r _ _ _ _ (hb i) (hb j)
      have hl := (hb (op r i j)).dist hT
      rw [hop,dist_self] at hl
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_lt_const (epsPos k))
      refine ⟨N,fun n hn => (comp_dist valid _ _ _).mpr ?_⟩
      rw [hW,hW,hW]
      change dist (a (b (op r i j) n)) (a (op r (b i n) (b j n))) < (eps k : ℝ)
      rw [ha]
      exact hN n hn
    · intro j k
      obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu (a j) _ (epsPos k)
      rw [dist_comm] at hi
      have ht := ((hb i).dist (tendsto_const_nhds (x := a j))).eventually_lt_const hi
      obtain ⟨N,hN⟩ := eventually_atTop.mp ht
      exact ⟨i,N,fun n hn => (comp_dist valid _ _ _).mpr (by simpa only [hW] using hN n hn)⟩
    · intro i p
      obtain ⟨s,b,hb⟩ := hvalid.total i p
      exact ⟨s,by simp [hb]⟩
    · intro i p s
      cases hz : enclosure raw i p s with
      | none => trivial
      | some z =>
        obtain ⟨hl,hu,hw⟩ := hvalid.sound i p s z hz
        refine ⟨hw,?_⟩
        intro k
        have hy := (hb i).norm
        have h1 := hy.eventually_const_lt (show (z.1 : ℝ) - (eps k : ℝ) < ‖v i‖ by
          linarith [epsPos k])
        have h2 := hy.eventually_lt_const (show ‖v i‖ < (z.2 : ℝ) + (eps k : ℝ) by
          linarith [epsPos k])
        obtain ⟨N,hN⟩ := eventually_atTop.mp (h1.and h2)
        exact ⟨N,fun n hn => ⟨(comp_norm_lo valid _ _).mpr (by
          rw [Rat.cast_sub,hW]
          have hh := (hN n hn).1
          change (0 : ℝ) < ‖a (b i n)‖ + ((eps k : ℝ) - (z.1 : ℝ))
          linarith), (comp_norm_hi valid _ _).mpr (by
            simpa only [Rat.cast_add,hW] using (hN n hn).2)⟩⟩

#print axioms fits_iff_presents

/-- A presentation transported along a star algebra isomorphism has the
same numbered word norms, and its generated words remain dense. -/
theorem presents_transport {raw : ℕ} {B : Type} [CStarAlgebra B] (e : B ≃⋆ₐ[ℂ] A) :
    Presents raw B → Presents raw A := by
  rintro ⟨g,hg,hv⟩
  let u := fun n => e (g n)
  have hOp (r : ℕ) (x y : B) : e (algOp B r x y) = algOp A r (e x) (e y) := by
    match r with
    | 0 => exact map_zero e
    | 1 => exact map_one e
    | 2 => exact map_add e x y
    | 3 => exact map_mul e x y
    | 4 => exact map_star e x
    | 5 => exact map_sub e x y
    | 6 => exact map_smul e _ x
    | k+7 => exact map_smul e _ x
  have hu (i : ℕ) : e (pt g i) = pt u i := foldTerm_hom g u _ _ e (fun _ => rfl) hOp i
  have hnorm (i : ℕ) : ‖pt u i‖ = ‖pt g i‖ := by
    rw [← hu,← dist_zero_right (e (pt g i)),← map_zero e]
    simpa only [dist_zero_right] using (StarAlgEquiv.isometry e).dist_eq (pt g i) 0
  have hDense : DenseRange (pt u) := by
    apply Metric.denseRange_iff.mpr
    intro y δ hδ
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hg (e.symm y) δ hδ
    exact ⟨i, by simpa only [← hu,← (StarAlgEquiv.isometry e).dist_eq, e.symm_apply_apply,
      e.apply_symm_apply] using hi⟩
  refine ⟨u,hDense,?_⟩
  have hvals : (fun t => ‖pt u t‖) = fun t => ‖pt g t‖ := funext hnorm
  exact hvals ▸ hv

theorem presents_eq_namesTarget (raw : ℕ) :
    Presents raw (AFRecoveredUniformFamily.Algebra AFExactFixedTargetRebuilt.F 0) ↔
      AFExactFixedTargetRebuilt.NamesTarget raw := by
  open AFRecoveredUniformFamily AFExactFixedTargetRebuilt in
  constructor
  · rintro ⟨g,hg,hv⟩
    exact ⟨Algebra F 0,inferInstance,g,hg,hv,⟨StarAlgEquiv.refl ℂ _⟩⟩
  · rintro ⟨B,inst,g,hg,hv,⟨e⟩⟩
    let _ : CStarAlgebra B := inst
    exact presents_transport e ⟨g,hg,hv⟩

/-- Exact one-function arithmetic presentation of the TRUE semantic raw
index set. Malformed raw inputs are excluded by the matrix itself. -/
theorem genuine_upper :
    ∃ target : ℕ, ∀ raw, AFExactFixedTargetRebuilt.NamesTarget raw ↔
      ∃ W : ℕ → ℕ, Fits raw target W := by
  obtain ⟨idx,_,hv,_,_⟩ := AFExactFixedTargetRebuilt.fixed_target
  refine ⟨idx 0,fun raw => ?_⟩
  let g := AFDenseGeneratorEnumeration.value AFExactFixedTargetRebuilt.F 0
  have hd : DenseRange (pt g) := foldedDense_of_generators _ _
    (AFDenseGeneratorEnumeration.value_dense _ _)
  exact (presents_eq_namesTarget raw).symm.trans (fits_iff_presents (g := g) hd (hv 0)).symm

theorem genuine_arithmetic_complete :
    ∃ target : ℕ,
      (∀ raw, AFExactFixedTargetRebuilt.NamesTarget raw ↔ ∃ W : ℕ → ℕ, Fits raw target W) ∧
      ∀ c : AFRelativeJump.Code, ∃ r : ℕ → ℕ, Primrec r ∧
        ∀ e, AFExactFixedTargetRebuilt.Source c e ↔ ∃ W : ℕ → ℕ, Fits (r e) target W := by
  obtain ⟨target,hT⟩ := genuine_upper
  refine ⟨target,hT,fun c => ?_⟩
  obtain ⟨r,hr,hcor⟩ := AFExactFixedTargetRebuilt.genuine_raw_hardness c
  exact ⟨r,hr,fun e => (hcor e).trans (hT (r e))⟩

#print axioms genuine_upper
#print axioms genuine_arithmetic_complete

end AFExactUpper
