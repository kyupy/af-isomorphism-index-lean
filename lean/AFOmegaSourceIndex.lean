import AFTreeOrderIndex
import AFRecoveredOmegaKB

/-! Ordinary source-program indices for the exact recovered omega-KB
order. Raw comparison retains its existing behavior on unaccepted names.
Only the two Boolean source fields are compiled here. -/
namespace AFOmegaSourceIndex

open AFKleeneBrouwer
open AFTreeOrderIndex (bit memberQuery beforeQuery)
open Encodable Denumerable

abbrev Code := Nat.Partrec.Code

/-- The existing omega comparator preserves primitive recursiveness. -/
theorem beforeOmega_primrec {before : ℕ → ℕ → Bool} (h : Primrec₂ before) :
    Primrec₂ (AFOmegaSum.beforeOmega before) := by
  have hx : Primrec (fun p : ℕ × ℕ => p.1.unpair) := Primrec.unpair.comp Primrec.fst
  have hy : Primrec (fun p : ℕ × ℕ => p.2.unpair) := Primrec.unpair.comp Primrec.snd
  have hx₀ := Primrec.fst.comp hx
  have hy₀ := Primrec.fst.comp hy
  have hless := (Primrec.nat_lt.comp hx₀ hy₀).decide
  have heq := (Primrec.eq.comp hx₀ hy₀).decide
  have hwithin := h.comp (Primrec.snd.comp hx) (Primrec.snd.comp hy)
  exact (Primrec.or.comp hless (Primrec.and.comp heq hwithin)).to₂

/-- The existing omega membership accepts the base name, in every block. -/
theorem acceptsOmega_primrec {accepts : ℕ → Bool} (h : Primrec accepts) :
    Primrec (AFOmegaSum.acceptsOmega accepts) :=
  h.comp (Primrec.snd.comp Primrec.unpair)

theorem program_accepts_computable (F : ℕ → Tree) (K : Tree)
    (hF : Computable₂ fun i s => (F i).accepts s) (hK : Computable K.accepts) :
    Computable₂ fun i n => (AFRecoveredOmegaKB.program (F i) K).accepts n := by
  have hb := AFTreeOrderIndex.raw_accepts_computable
    (fun i => AFSyntheticKBOrder.syntheticTree (F i) K)
    (AFTreeOrderIndex.sync_computable F K hF hK)
  exact (hb.comp Computable.fst
    ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp)).to₂

theorem program_before_primrec (T K : Tree) :
    Primrec₂ (AFRecoveredOmegaKB.program T K).before :=
  beforeOmega_primrec (AFTreeOrderIndex.raw_before_primrec (AFSyntheticKBOrder.syntheticTree T K))

/-- The actual input at zero is the stated reference, not tree zero.
The input tree numbered e is used unchanged at e+1. -/
def source (K R : Tree) (F : ℕ → Tree) : AFRecoveredUniformFamily.Family :=
  AFRecoveredOmegaKB.family K (AFSynchronizedTrees.withReference R F)

@[simp] theorem source_zero (K R : Tree) (F : ℕ → Tree) :
    (source K R F).program 0 = AFRecoveredOmegaKB.program R K := rfl

@[simp] theorem source_succ (K R : Tree) (F : ℕ → Tree) (i : ℕ) :
    (source K R F).program (i+1) = AFRecoveredOmegaKB.program (F i) K := rfl

theorem withReference_computable (R : Tree) (F : ℕ → Tree)
    (hR : Computable R.accepts) (hF : Computable₂ fun i s => (F i).accepts s) :
    Computable₂ fun i s => (AFSynchronizedTrees.withReference R F i).accepts s := by
  refine (Computable.nat_casesOn Computable.fst (hR.comp Computable.snd)
    (hF.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂).to₂.of_eq ?_
  rintro ⟨i,s⟩
  cases i <;> rfl

theorem source_accepts_computable (K R : Tree) (F : ℕ → Tree)
    (hK : Computable K.accepts) (hR : Computable R.accepts)
    (hF : Computable₂ fun i s => (F i).accepts s) :
    Computable₂ fun i n => ((source K R F).program i).accepts n :=
  program_accepts_computable _ K (withReference_computable R F hR hF) hK

/-- A code uses the same member and comparison tags as the KB source
compiler. The leading numeral selects the reference or one source tree. -/
def reply (K R : Tree) (F : ℕ → Tree) (p : ℕ × ℕ) : ℕ :=
  let (k,q) := p.2.unpair
  let P := (source K R F).program p.1
  if k = 0 then bit (P.accepts q)
  else if k = 1 then bit (P.before q.unpair.1 q.unpair.2)
  else 0

theorem reply_computable (K R : Tree) (F : ℕ → Tree)
    (hK : Computable K.accepts) (hR : Computable R.accepts)
    (hF : Computable₂ fun i s => (F i).accepts s) : Computable (reply K R F) := by
  have htag : Primrec (fun p : ℕ × ℕ => p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hq : Primrec (fun p : ℕ × ℕ => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hbit : Primrec bit := Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)
  have hmem : Computable (fun p : ℕ × ℕ =>
      bit (((source K R F).program p.1).accepts p.2.unpair.2)) :=
    hbit.to_comp.comp ((source_accepts_computable K R F hK hR hF).comp Computable.fst hq.to_comp)
  have hbefore : Computable (fun p : ℕ × ℕ =>
      bit (((source K R F).program p.1).before p.2.unpair.2.unpair.1 p.2.unpair.2.unpair.2)) := by
    have hp := Primrec.unpair.comp hq
    refine ((hbit.comp ((program_before_primrec R K).comp
      (Primrec.fst.comp hp) (Primrec.snd.comp hp))).to_comp).of_eq ?_
    intro p
    rfl
  have ht₀ : Computable (fun p : ℕ × ℕ => decide (p.2.unpair.1 = 0)) :=
    ((Primrec.eq.comp htag (Primrec.const 0)).decide).to_comp
  have ht₁ : Computable (fun p : ℕ × ℕ => decide (p.2.unpair.1 = 1)) :=
    ((Primrec.eq.comp htag (Primrec.const 1)).decide).to_comp
  exact (Computable.cond ht₀ hmem (Computable.cond ht₁ hbefore (Computable.const 0))).of_eq
    fun p => by
      unfold reply
      rcases p.2.unpair with ⟨k,q⟩
      by_cases h₀ : k = 0 <;> by_cases h₁ : k = 1 <;> simp [h₀,h₁]

theorem reply_member (K R : Tree) (F : ℕ → Tree) (i n : ℕ) :
    reply K R F (i,memberQuery n) = bit (((source K R F).program i).accepts n) := by
  simp [reply, memberQuery]

theorem reply_before (K R : Tree) (F : ℕ → Tree) (i a b : ℕ) :
    reply K R F (i,beforeQuery a b) = bit (((source K R F).program i).before a b) := by
  simp [reply, beforeQuery]

theorem reply_unsupported (K R : Tree) (F : ℕ → Tree) (i q : ℕ) (h : 1 < q.unpair.1) :
    reply K R F (i,q) = 0 := by
  unfold reply
  rcases hq : q.unpair with ⟨k,r⟩
  rw [hq] at h
  simp [Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one h), Nat.ne_of_gt h]

/-- Both tests run in one ordinary total program on paired (source, query)
inputs. Code existence uses the given uniform computability proof. -/
theorem issue (K R : Tree) (F : ℕ → Tree)
    (hK : Computable K.accepts) (hR : Computable R.accepts)
    (hF : Computable₂ fun i s => (F i).accepts s) :
    ∃ c : Code, ∀ i q, c.eval (Nat.pair i q) = Part.some (reply K R F (i,q)) := by
  have hp : Nat.Partrec (fun n => Part.some (reply K R F n.unpair)) :=
    Partrec.nat_iff.mp ((reply_computable K R F hK hR hF).comp Primrec.unpair.to_comp).partrec
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hp
  exact ⟨c,fun i q => by simp [hc]⟩

/-- The literal finite-word program outcomes for the reference and input
branches can be read without unrolling the family definition. -/
theorem issued_choice {K R : Tree} {F : ℕ → Tree} {c : Code}
    (hc : ∀ i q, c.eval (Nat.pair i q) = Part.some (reply K R F (i,q))) :
    (∀ n, c.eval (Nat.pair 0 (memberQuery n)) =
      Part.some (bit ((AFRecoveredOmegaKB.program R K).accepts n))) ∧
    (∀ a b, c.eval (Nat.pair 0 (beforeQuery a b)) =
      Part.some (bit ((AFRecoveredOmegaKB.program R K).before a b))) ∧
    (∀ i n, c.eval (Nat.pair (i+1) (memberQuery n)) =
      Part.some (bit ((AFRecoveredOmegaKB.program (F i) K).accepts n))) ∧
    (∀ i a b, c.eval (Nat.pair (i+1) (beforeQuery a b)) =
      Part.some (bit ((AFRecoveredOmegaKB.program (F i) K).before a b))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    rw [hc,reply_member,source_zero]
  · intro a b
    rw [hc,reply_before,source_zero]
  · intro i n
    rw [hc,reply_member,source_succ]
  · intro i a b
    rw [hc,reply_before,source_succ]

/-- Once the joint program is supplied, every single-source index is
obtained by primitive-recursive specialization. -/
theorem specialize {K R : Tree} {F : ℕ → Tree} {c : Code}
    (hc : ∀ i q, c.eval (Nat.pair i q) = Part.some (reply K R F (i,q))) :
    ∃ index : ℕ → ℕ, Primrec index ∧ ∀ i q,
      (ofNat Code (index i)).eval q = Part.some (reply K R F (i,q)) := by
  exact ⟨fun i => encode (c.curry i),
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id),
    fun i q => by simpa [Nat.Partrec.Code.eval_curry] using hc i q⟩

end AFOmegaSourceIndex

#print axioms AFOmegaSourceIndex.beforeOmega_primrec
#print axioms AFOmegaSourceIndex.program_accepts_computable
#print axioms AFOmegaSourceIndex.program_before_primrec
#print axioms AFOmegaSourceIndex.issue
#print axioms AFOmegaSourceIndex.issued_choice
#print axioms AFOmegaSourceIndex.specialize
