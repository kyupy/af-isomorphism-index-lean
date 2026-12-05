import AFNormFractionArithmetic

/-! Primitive-recursive trace moments on arbitrary finite Gaussian
fraction packets. The finite loops are verified against the exact matrix
operations and powers used by EffectiveMatrixNorm. -/
namespace AFNormMatrixPacket

open AFNormFractionArithmetic AFEffectiveMatrixNorm
open scoped Matrix.Norms.L2Operator

abbrev Mat := List (List GFrac)

def get (M : Mat) (i j : ℕ) : GFrac := (M.getD i []).getD j gz

theorem get_primrec : Primrec fun p : Mat × ℕ × ℕ => get p.1 p.2.1 p.2.2 :=
  (Primrec.list_getD gz).comp ((Primrec.list_getD []).comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

def generate (n : ℕ) (f : ℕ → ℕ → GFrac) : Mat :=
  (List.range n).map fun i => (List.range n).map (f i)

theorem generate_primrec {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ → GFrac}
    (hn : Primrec n) (hf : Primrec fun p : α × ℕ × ℕ => f p.1 p.2.1 p.2.2) :
    Primrec fun a => generate (n a) (f a) :=
  Primrec.list_map (Primrec.list_range.comp hn)
    (Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst))
      (hf.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂

@[simp] theorem get_generate (n : ℕ) (f : ℕ → ℕ → GFrac) (i j : Fin n) :
    get (generate n f) i j = f i j := by
  simp [get,generate,List.getD_eq_getElem?_getD,i.isLt,j.isLt]

def sum (xs : List GFrac) : GFrac := xs.foldr gadd gz

theorem sum_primrec : Primrec sum :=
  Primrec.list_foldr Primrec.id (Primrec.const gz)
    (gadd_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

@[simp] theorem gval_sum (xs : List GFrac) : gval (sum xs) = (xs.map gval).sum := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih =>
    change gval (gadd a (sum as)) = gval a + (as.map gval).sum
    rw [gval_add,ih]

theorem sum_range (n : ℕ) (f : ℕ → GFrac) :
    gval (sum ((List.range n).map f)) = ∑ i : Fin n, gval (f i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => gval (f i)), ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    gval_sum, List.map_map]
  rfl

def represented (n : ℕ) (M : Mat) : Code n := fun i j => gval (get M i j)

def identity (n : ℕ) : Mat := generate n fun i j => if i=j then go else gz

theorem identity_primrec : Primrec identity :=
  generate_primrec Primrec.id (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)) (Primrec.const go) (Primrec.const gz))

theorem represented_identity (n : ℕ) : represented n (identity n) = matOne n := by
  apply Matrix.ext
  intro i j
  simp only [represented,identity,get_generate,matOne,Matrix.diagonal_apply]
  by_cases h : i=j
  · subst j
    simp
  · have h' : i.val ≠ j.val := fun hval => h (Fin.ext hval)
    simp [h,h']

def starMat (n : ℕ) (A : Mat) : Mat := generate n fun i j => gstar (get A j i)

theorem starMat_primrec : Primrec₂ starMat := by
  have hn : Primrec (fun x : ℕ × Mat => x.1) := Primrec.fst
  have hraw : Primrec (fun p : (ℕ × Mat) × ℕ × ℕ =>
    gstar (get p.1.2 p.2.2 p.2.1)) :=
    gstar_primrec.comp (get_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))
  exact (generate_primrec (f := fun (p : ℕ × Mat) i j => gstar (get p.2 j i)) hn hraw).to₂

theorem represented_star (n : ℕ) (A : Mat) :
    represented n (starMat n A) = matStar (represented n A) := by
  apply Matrix.ext
  intro i j
  simp [represented,starMat,matStar]

def mulMat (n : ℕ) (A B : Mat) : Mat :=
  generate n fun i j =>
    sum ((List.range n).map fun k => gmul (get A i k) (get B k j))

theorem mulMat_primrec : Primrec (fun p : ℕ × Mat × Mat => mulMat p.1 p.2.1 p.2.2) := by
  let Q := ℕ × Mat × Mat
  let U := Q × ℕ × ℕ
  have hn₀ : Primrec (fun p : Q => p.1) := Primrec.fst
  have hn : Primrec (fun x : U => x.1.1) := Primrec.fst.comp Primrec.fst
  have hA : Primrec (fun p : U × ℕ => p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hB : Primrec (fun p : U × ℕ => p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec (fun p : U × ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun p : U × ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact generate_primrec hn₀ (sum_primrec.comp (Primrec.list_map (Primrec.list_range.comp hn)
    (gmul_primrec.comp (get_primrec.comp (Primrec.pair hA (Primrec.pair hi Primrec.snd)))
      (get_primrec.comp (Primrec.pair hB (Primrec.pair Primrec.snd hj)))).to₂))

theorem represented_mul (n : ℕ) (A B : Mat) :
    represented n (mulMat n A B) = matMul (represented n A) (represented n B) := by
  apply Matrix.ext
  intro i j
  simp only [represented,mulMat,get_generate,sum_range,gval_mul,matMul,Matrix.of_apply]

def powMat (n : ℕ) (A : Mat) (k : ℕ) : Mat :=
  (fun B => mulMat n B A)^[k] (identity n)

theorem powMat_primrec : Primrec (fun p : ℕ × Mat × ℕ => powMat p.1 p.2.1 p.2.2) := by
  have hn : Primrec (fun x : (ℕ × Mat × ℕ) × Mat => x.1.1) := Primrec.fst.comp Primrec.fst
  have hA : Primrec (fun x : (ℕ × Mat × ℕ) × Mat => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.nat_iterate (Primrec.snd.comp Primrec.snd) (identity_primrec.comp Primrec.fst)
    (mulMat_primrec.comp (Primrec.pair hn (Primrec.pair Primrec.snd hA))).to₂

theorem represented_pow (n : ℕ) (A : Mat) (k : ℕ) :
    represented n (powMat n A k) = matPow (represented n A) k := by
  induction k with
  | zero => exact represented_identity n
  | succ k ih =>
    change represented n (((fun B => mulMat n B A)^[k.succ]) (identity n)) = _
    rw [Function.iterate_succ_apply',represented_mul,matPow,cacheMat_eq]
    rw [← ih]
    rfl

def traceRaw (n : ℕ) (A : Mat) : GFrac :=
  sum ((List.range n).map fun i => get A i i)

theorem traceRaw_primrec : Primrec₂ traceRaw :=
  (sum_primrec.comp (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (get_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.pair Primrec.snd Primrec.snd))).to₂)).to₂

theorem traceRaw_exact (n : ℕ) (A : Mat) : gval (traceRaw n A) = (represented n A).trace := by
  rw [traceRaw,sum_range,Matrix.trace]
  rfl

/-- The Gram matrix fuses transpose/conjugation with the dot-product
loop rather than building and immediately decoding a second matrix. -/
def gramMat (n : ℕ) (A : Mat) : Mat :=
  generate n fun i j =>
    sum ((List.range n).map fun k => gmul (gstar (get A k i)) (get A k j))

theorem gramMat_primrec : Primrec₂ gramMat := by
  let Q := ℕ × Mat
  let U := Q × ℕ × ℕ
  have hn₀ : Primrec (fun p : Q => p.1) := Primrec.fst
  have hn : Primrec (fun x : U => x.1.1) := Primrec.fst.comp Primrec.fst
  have hA : Primrec (fun p : U × ℕ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun p : U × ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun p : U × ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (generate_primrec (f := fun (p : Q) i j =>
    sum ((List.range p.1).map fun k => gmul (gstar (get p.2 k i)) (get p.2 k j))) hn₀
    (sum_primrec.comp (Primrec.list_map (Primrec.list_range.comp hn)
    (gmul_primrec.comp (gstar_primrec.comp
      (get_primrec.comp (Primrec.pair hA (Primrec.pair Primrec.snd hi))))
      (get_primrec.comp (Primrec.pair hA (Primrec.pair Primrec.snd hj)))).to₂))).to₂

theorem represented_gram (n : ℕ) (A : Mat) :
    represented n (gramMat n A) = matMul (matStar (represented n A)) (represented n A) := by
  apply Matrix.ext
  intro i j
  simp only [represented,gramMat,get_generate,sum_range,gval_mul,gval_star,matMul,matStar,Matrix.of_apply]

def momentRaw (n : ℕ) (A : Mat) (k : ℕ) : Frac :=
  (traceRaw n (powMat n (gramMat n A) k)).1

private abbrev MomentInput := ℕ × Mat × ℕ

private def toGram (x : MomentInput) : MomentInput :=
  (x.1, gramMat x.1 x.2.1, x.2.2)

private theorem toGram_primrec : Primrec toGram := by
  have hn : Primrec (fun p : MomentInput => p.1) := Primrec.fst
  have hA : Primrec (fun p : MomentInput => p.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun p : MomentInput => p.2.2) := Primrec.snd.comp Primrec.snd
  have hG : Primrec (fun p : MomentInput => gramMat p.1 p.2.1) := gramMat_primrec.comp hn hA
  exact Primrec.pair hn (Primrec.pair hG hk)

private def toPowered (x : MomentInput) : ℕ × Mat := (x.1,powMat x.1 x.2.1 x.2.2)

private theorem toPowered_primrec : Primrec toPowered :=
  Primrec.pair Primrec.fst powMat_primrec

private def toRealTrace (x : ℕ × Mat) : Frac := (traceRaw x.1 x.2).1

private theorem toRealTrace_primrec : Primrec toRealTrace :=
  Primrec.fst.comp traceRaw_primrec

theorem momentRaw_primrec : Primrec (fun p : ℕ × Mat × ℕ => momentRaw p.1 p.2.1 p.2.2) :=
  (toRealTrace_primrec.comp (toPowered_primrec.comp toGram_primrec)).of_eq (fun _ => rfl)

theorem momentRaw_exact (n : ℕ) (A : Mat) (k : ℕ) :
    val (momentRaw n A k) = moment (represented n A) k := by
  change (gval (traceRaw n _)).1 = _
  rw [traceRaw_exact,represented_pow,represented_gram]
  rfl

/-- Both exact trace moments, the exact coarse bound, and the block's
prepared numerical certificate are computed from its entry packet. -/
def prepare (n : ℕ) (A : Mat) (p : ℕ) : AFNormStagePacket.Block :=
  let first := momentRaw n A 1
  let c := AFNormReplyCode.coarseFromFraction (nonnegNum first) (den first)
  let high := momentRaw n A (n*c*resolution p+1)
  (n,c,nonnegNum high,den high)

private def firstMoment (x : MomentInput) : Frac := momentRaw x.1 x.2.1 1

private theorem firstMoment_primrec : Primrec firstMoment :=
  momentRaw_primrec.comp (Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))

private def coarsePacket (x : MomentInput) : ℕ :=
  AFNormReplyCode.coarseFromFraction (nonnegNum (firstMoment x)) (den (firstMoment x))

private theorem coarsePacket_primrec : Primrec coarsePacket :=
  AFNormReplyCode.coarseFromFraction_primrec.comp
    (nonnegNum_primrec.comp firstMoment_primrec) (den_primrec.comp firstMoment_primrec)

private def jumpToHigh (x : MomentInput) : MomentInput :=
  (x.1,x.2.1,x.1*coarsePacket x*resolution x.2.2+1)

private theorem jumpToHigh_primrec : Primrec jumpToHigh := by
  have hn : Primrec (fun p : MomentInput => p.1) := Primrec.fst
  have hA : Primrec (fun p : MomentInput => p.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun p : MomentInput => p.2.2) := Primrec.snd.comp Primrec.snd
  have hk := Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp hn coarsePacket_primrec) (AFNormGridSearch.resolution_primrec.comp hp))
  exact Primrec.pair hn (Primrec.pair hA hk)

private def highMoment (x : MomentInput) : Frac :=
  let z := jumpToHigh x
  momentRaw z.1 z.2.1 z.2.2

private theorem highMoment_primrec : Primrec highMoment := momentRaw_primrec.comp jumpToHigh_primrec

private def prepared (x : MomentInput) : AFNormStagePacket.Block :=
  (x.1,coarsePacket x,nonnegNum (highMoment x),den (highMoment x))

private theorem prepared_primrec : Primrec prepared :=
  Primrec.pair Primrec.fst (Primrec.pair coarsePacket_primrec (Primrec.pair
    (nonnegNum_primrec.comp highMoment_primrec) (den_primrec.comp highMoment_primrec)))

theorem prepare_primrec : Primrec (fun p : ℕ × Mat × ℕ => prepare p.1 p.2.1 p.2.2) :=
  prepared_primrec.of_eq (fun _ => rfl)

private theorem val_nonneg_moment (n : ℕ) (A : Mat) (k : ℕ) (hk : 0 < k) :
    0 ≤ val (momentRaw n A k) := by
  rw [momentRaw_exact]
  have h := (moment_bounds (represented n A) k hk).1
  have h' := (pow_nonneg (norm_nonneg (denote (represented n A))) (2*k)).trans h
  exact_mod_cast h'

theorem prepare_models (n : ℕ) (A : Mat) (p : ℕ) :
    AFNormStagePacket.Models (represented n A) p (prepare n A p) := by
  let first := momentRaw n A 1
  let c := AFNormReplyCode.coarseFromFraction (nonnegNum first) (den first)
  have hc : c = coarse (represented n A) := by
    rw [show c = AFNormReplyCode.coarseFromFraction (nonnegNum first) (den first) by rfl,
      AFNormReplyCode.coarseFromFraction_exact _ _ (den_pos first),
      nonnegNum_exact first (val_nonneg_moment n A 1 (by decide)),
      momentRaw_exact,coarse]
  let high := momentRaw n A (n*c*resolution p+1)
  refine ⟨rfl,hc,den_pos high,?_⟩
  change (nonnegNum high:ℚ) / den high = _
  rw [nonnegNum_exact high (val_nonneg_moment n A _ (by omega))]
  unfold high
  rw [momentRaw_exact, hc, momentOrder]

end AFNormMatrixPacket

#print axioms AFNormMatrixPacket.momentRaw_primrec
#print axioms AFNormMatrixPacket.momentRaw_exact
#print axioms AFNormMatrixPacket.prepare_primrec
#print axioms AFNormMatrixPacket.prepare_models
