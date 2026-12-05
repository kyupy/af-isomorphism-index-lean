import PureRefinement
import Mathlib.Tactic.Abel

/-! A constructive width-three refinement with one signed kernel direction. -/
namespace AFPairedRefinement

open Matrix AFEffectiveScaled AFEffectiveBratteli AFStageExtension AFStageScheduler
open AFRelationQueue AFPureRefinement
open scoped BigOperators

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α]

/-- A tiny pure class, shifted in either direction by a named infinitesimal,
and one unshifted tiny class. All three target blocks have the same size. -/
abbrev pairedStage (d k : ℕ) : StageCode :=
  [(3^d, addCode α (anchor α (d+1)) k),
   (3^d, addCode α (anchor α (d+1)) (negCode α k)),
   (3^d, anchor α (d+1))]

def matrix (old : StageCode) (d k : ℕ) : Mult (pairedStage α d k).length old.length :=
  fun _ i ↦ (numeratorAt α d (names old i)).toNat

theorem anchor_three (p : ℕ → ℕ) (d : ℕ) :
    (3 : ℕ) • value α p (anchor α (d+1)) = value α p (anchor α d) := by
  apply Prod.ext
  · apply Subtype.ext
    change AFTraceKernel.traceQ ((3 : ℕ) • value α p (anchor α (d+1))) =
      AFTraceKernel.traceQ (value α p (anchor α d))
    rw [map_nsmul, nsmul_eq_mul, anchor_trace, anchor_trace, pow_succ]
    norm_num
    have hd : (3 : ℚ)^d ≠ 0 := pow_ne_zero _ (by decide)
    field_simp [hd]
  · change (3 : ℕ) • (value α p (anchor α (d+1))).2 = (value α p (anchor α d)).2
    rw [anchor_kernel, anchor_kernel, nsmul_zero]

private theorem row_zero (d k : ℕ) :
    names (pairedStage α d k) (0 : Fin 3) = addCode α (anchor α (d+1)) k := rfl
private theorem row_one (d k : ℕ) :
    names (pairedStage α d k) (1 : Fin 3) = addCode α (anchor α (d+1)) (negCode α k) := rfl
private theorem row_two (d k : ℕ) :
    names (pairedStage α d k) (2 : Fin 3) = anchor α (d+1) := rfl

theorem paired_sum (p : ℕ → ℕ) (d k : ℕ) :
    (∑ j : Fin 3, value α p (names (pairedStage α d k) j)) =
      value α p (anchor α d) := by
  rw [Fin.sum_univ_three, row_zero, row_one, row_two, add_correct, add_correct, neg_correct,
    ← anchor_three α p d]
  abel

theorem pairedStageOK (p : ℕ → ℕ) (d k : ℕ)
    (hk : AFTraceKernel.traceQ (value α p k) = 0) : StageOK α p (pairedStage α d k) := by
  constructor
  · intro j
    change Fin 3 at j
    fin_cases j <;> constructor <;> try (change 0 < (3 : ℕ)^d; positivity)
    · change 0 < AFTraceKernel.traceQ (value α p (addCode α (anchor α (d+1)) k))
      rw [add_correct, map_add, hk, add_zero]
      exact anchor_pos α p (d+1)
    · change 0 < AFTraceKernel.traceQ (value α p (addCode α (anchor α (d+1)) (negCode α k)))
      rw [add_correct, neg_correct, map_add, map_neg, hk, neg_zero, add_zero]
      exact anchor_pos α p (d+1)
    · exact anchor_pos α p (d+1)
  · change (∑ j : Fin 3, dims (pairedStage α d k) j • value α p (names (pairedStage α d k) j)) = _
    have hd (j : Fin 3) : dims (pairedStage α d k) j = 3^d := by fin_cases j <;> rfl
    simp_rw [hd]
    rw [← Finset.smul_sum, paired_sum α p d k]
    have hu := (oneStageOK α p d).2
    change (∑ j : Fin 1, dims (oneStage α d) j • value α p (names (oneStage α d) j)) = _ at hu
    rw [Fin.sum_univ_one] at hu
    exact hu

theorem columns (p : ℕ → ℕ) (old : StageCode) (d k : ℕ)
    (ho : StageOK α p old) (hd : ∀ i, exponent α (names old i) ≤ d)
    (hp : ∀ i, IsPure α p (names old i)) :
    ∀ i, (∑ j, matrix α old d k j i • value α p (names (pairedStage α d k) j)) =
      value α p (names old i) := by
  intro i
  change (∑ j : Fin 3, (numeratorAt α d (names old i)).toNat •
    value α p (names (pairedStage α d k) j)) = _
  rw [← Finset.smul_sum, paired_sum α p d k, ← natCast_zsmul,
    Int.toNat_of_nonneg (numerator_pos α p d _ (hd i) (ho.1 i).2).le]
  exact pure_numerator α p d _ (hd i) (hp i)

theorem pairedLink (p : ℕ → ℕ) (old : StageCode) (d k : ℕ)
    (ho : StageOK α p old) (hd : ∀ i, exponent α (names old i) ≤ d)
    (hp : ∀ i, IsPure α p (names old i)) :
    LinkOK α p old (pairedStage α d k) (matrix α old d k) := by
  have hcols := columns α p old d k ho hd hp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcols⟩
  · funext j
    change Fin 3 at j
    change ((matrix α old d k) *ᵥ dims old) j = dims (pairedStage α d k) j
    have hj (j : Fin 3) : dims (pairedStage α d k) j = 3^d := by fin_cases j <;> rfl
    rw [hj]
    exact congrFun (unital_exact α p old d ho hd) (0 : Fin 1)
  · funext i
    have h := congrArg AFTraceKernel.traceQ (hcols i)
    simp only [map_sum, map_nsmul, nsmul_eq_mul] at h
    change (∑ j, traceCode α (names (pairedStage α d k) j) * (matrix α old d k j i : ℚ)) =
      traceCode α (names old i)
    simpa only [mul_comm, trace_correct α p] using h
  · ext j _
    exact j.elim0
  · intro i
    exact ⟨(0 : Fin 3), Int.pos_iff_toNat_pos.mp (numerator_pos α p d _ (hd i) (ho.1 i).2)⟩

theorem paired_kills {p : ℕ → ℕ} {rq : Requests} {old : StageCode} {n : ℕ}
    (path : Path α p rq old n) (rel : Relations) (d k : ℕ)
    (hd : ∀ i, exponent α (names old i) ≤ d) :
    Kills α p rel (ledger α path) (n+1) (matrix α old d k) := by
  intro o ho i hi hz
  have h := refinement_kills α path rel d hd o ho i hi hz
  have e := congrFun h (0 : Fin 1)
  funext j
  rw [push_action] at e ⊢
  exact e

private def residual (r a : ℤ) : ℤ := r - (a.toNat : ℤ) - ((-a).toNat : ℤ)

private theorem split_coeff {G : Type*} [AddCommGroup G] (D H : G) (r a : ℤ) :
    a.toNat • (D+H) + (-a).toNat • (D-H) + (residual r a).toNat • D -
      (-(residual r a)).toNat • D = r • D + a • H := by
  simp only [← natCast_zsmul]
  have hpos := Int.toNat_sub_toNat_neg a
  have hres := Int.toNat_sub_toNat_neg (residual r a)
  calc
    _ = (((a.toNat : ℤ) + ((-a).toNat : ℤ)) +
        ((residual r a).toNat - (-(residual r a)).toNat : ℤ)) • D +
        ((a.toNat : ℤ) - ((-a).toNat : ℤ)) • H := by
      simp only [sub_eq_add_neg, zsmul_add, add_zsmul, smul_neg, neg_zsmul]
      abel
    _ = _ := by
      rw [hres, hpos]
      congr 2
      simp only [residual]
      omega

def pairedParts (rs : Request) (r a : Fin rs.length → ℤ) : Coeff :=
  List.ofFn fun i ↦ [( (a i).toNat, 0), ((-(a i)).toNat,0),
    ((residual (r i) (a i)).toNat, (-(residual (r i) (a i))).toNat)]

theorem paired_covers (p : ℕ → ℕ) (d k : ℕ) (rs : Request) (r a : Fin rs.length → ℤ)
    (he : ∀ i, r i • value α p (anchor α (d+1)) + a i • value α p k = value α p (rs.get i).2)
    (hb : ∀ i, (rs.get i).1 = true → ((a i).natAbs : ℤ) ≤ r i) :
    Covers α p (pairedStage α d k) rs (pairedParts rs r a) := by
  intro i
  let R := residual (r i) (a i)
  have hrow (j : Fin 3) :
      coeff (pairedParts rs r a) i j =
        ([( (a i).toNat, 0), ((-(a i)).toNat,0), (R.toNat, (-R).toNat)] : List (ℕ × ℕ)).get j := by
    simp [coeff, pairedParts, R, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
  constructor
  · intro hi j
    change Fin 3 at j
    rw [hrow]
    fin_cases j
    · rfl
    · rfl
    · change (-R).toNat = 0
      apply Int.toNat_of_nonpos
      apply neg_nonpos.mpr
      have hm := hb i hi
      have ha := Int.toNat_add_toNat_neg_eq_natAbs (a i)
      have haz : ((a i).toNat : ℤ) + ((-(a i)).toNat : ℤ) = ((a i).natAbs : ℤ) := by
        exact_mod_cast ha
      change 0 ≤ r i - ((a i).toNat : ℤ) - ((-(a i)).toNat : ℤ)
      omega
  · change ((∑ j : Fin 3, (coeff (pairedParts rs r a) i j).1 •
      value α p (names (pairedStage α d k) j)) -
      (∑ j : Fin 3, (coeff (pairedParts rs r a) i j).2 •
      value α p (names (pairedStage α d k) j))) = _
    have h₀ : coeff (pairedParts rs r a) i (0 : Fin 3) = ((a i).toNat,0) := (hrow 0).trans rfl
    have h₁ : coeff (pairedParts rs r a) i (1 : Fin 3) = ((-a i).toNat,0) := (hrow 1).trans rfl
    have h₂ : coeff (pairedParts rs r a) i (2 : Fin 3) = (R.toNat,(-R).toNat) := (hrow 2).trans rfl
    rw [Fin.sum_univ_three, Fin.sum_univ_three, h₀, h₁, h₂, row_zero, row_one, row_two,
      add_correct, add_correct, neg_correct]
    simp only [zero_nsmul, zero_add]
    rw [← sub_eq_add_neg, split_coeff, he]


/-- Exact finite data permit a joint witness with a nonzero infinitesimal
direction: the trace multiples r and kernel multiples a are supplied, and
positive requests carry the checkable budget r >= |a|. -/
def pairedWitness (old : StageCode) (d k : ℕ) (rs : Request) (r a : Fin rs.length → ℤ) :
    Found old := ⟨(pairedStage α d k, pairedParts rs r a), matrix α old d k⟩

theorem paired_joint {p : ℕ → ℕ} {rq : Requests} {old : StageCode} {n : ℕ}
    (path : Path α p rq old n) (rel : Relations) (d k : ℕ)
    (r a : Fin (batch rq (n+1)).length → ℤ)
    (hk : AFTraceKernel.traceQ (value α p k) = 0)
    (hd : ∀ i, exponent α (names old i) ≤ d)
    (hp : ∀ i, IsPure α p (names old i))
    (he : ∀ i, r i • value α p (anchor α (d+1)) + a i • value α p k =
      value α p ((batch rq (n+1)).get i).2)
    (hb : ∀ i, ((batch rq (n+1)).get i).1 = true → ((a i).natAbs : ℤ) ≤ r i) :
    Joint α p rq rel path (pairedWitness α old d k (batch rq (n+1)) r a) :=
  ⟨⟨path_stageOK α path, pairedStageOK α p d k hk, paired_covers α p d k _ r a he hb,
    pairedLink α p old d k (path_stageOK α path) hd hp⟩, paired_kills α path rel d k hd⟩

private def demoP := AFEffectiveTree.primeLabels
private def demoKernel : ℕ := Encodable.encode (((0,0),
  Encodable.encode ([(1, .inl (AFEffectiveTree.root, 0))] : AFEffectiveTree.Word ℕ)) : Raw)
private def demoPositive : ℕ := addCode ℕ (anchor ℕ 1) demoKernel
private def demoStream : Requests := fun _ ↦ (true,demoPositive)
private def demoRel : Relations := fun _ i j ↦ if i=0 then (if j.val=0 then 1 else -1) else 0
private def demoInit := AFPureRefinement.initial ℕ demoP demoStream
private def demoWitness := pairedWitness ℕ demoInit.stage 0 demoKernel (batch demoStream 1)
  (fun _ ↦ 1) (fun _ ↦ 1)
private def demoOld : StageCode := [(1, anchor ℕ 1),(2,anchor ℕ 1)]

#guard !(isZero ℕ demoP demoKernel)
#guard traceCode ℕ demoKernel == 0
#guard isPositive ℕ demoP demoPositive
#guard (tryCandidate ℕ demoP demoStream demoRel demoInit.path demoWitness.candidate).isSome
#guard queueCheck ℕ demoP demoRel [identityOrigin demoOld] 1 (matrix ℕ demoOld 1 demoKernel)

#print axioms paired_sum
#print axioms pairedStageOK
#print axioms pairedLink
#print axioms paired_kills
#print axioms paired_covers
#print axioms paired_joint

end AFPairedRefinement
