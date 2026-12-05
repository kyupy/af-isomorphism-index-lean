import AFCompiledFamilySuccessor

namespace AFCompiledFamilySuccessor
open AFActualUniformPad AFActualUniformScalars AFRecoveredUniformFamily AFCompiledCandidate
open AFCandidateVerifier AFCandidatePrefix AFEffectiveTree AFDenseStageCode AFDenseEqualityActual Computable

theorem left_c (F : Family) (hm : Computable₂ (fun e n => (F.program e).accepts n)) :
    Computable₂ (leftRecode F) := by
  have hs : Computable (fun x : ℕ × ℕ => some x.2) := option_some.comp snd
  have hd : Computable (fun x : ℕ × ℕ => x.2.div2) := Primrec.nat_div2.to_comp.comp snd
  have hel : Computable (fun p : ℕ × ℕ => if p.2.div2 = 0 then some p.2 else none) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_div2.comp Primrec.snd) (Primrec.const 0))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to_comp
  exact (Computable.cond (Primrec.nat_bodd.to_comp.comp snd)
    (Computable.cond (hm.comp fst hd) hs (const none)) hel).to₂

theorem pad_c (F : Family) (hm : Computable₂ (fun e n => (F.program e).accepts n)) :
    Computable₂ (padRecode F) := by
  have hx : Computable (fun p : ℕ × ℕ => p.2.unpair) := Primrec.unpair.to_comp.comp snd
  exact (option_bind ((left_c F hm).comp fst (fst.comp hx))
    (option_map (ordRecode_primrec.to_comp.comp ((snd.comp hx).comp fst))
      (Primrec₂.natPair.to_comp.comp (snd.comp fst) snd).to₂).to₂).to₂

def gather (xs : List (Option ℕ)) : Option (List ℕ) :=
  xs.foldr (fun o t => o.bind (fun x => t.map (List.cons x))) (some [])
theorem gather_pr : Primrec gather := by
  exact Primrec.list_foldr Primrec.id (Primrec.const (some []))
    (Primrec.option_bind (Primrec.fst.comp Primrec.snd)
      (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
       (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
theorem gather_map (f : ℕ → Option ℕ) (xs : List ℕ) :
    gather (xs.map f) = xs.foldr (fun a t => (f a).bind (fun x => t.map (List.cons x))) (some []) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.foldr_cons,← ih]; rfl

theorem recodeList_c {G : ℕ → ℕ → Option ℕ} (hg : Computable₂ G) :
    Computable₂ (recodeList G) := by
  have h : Computable (fun z : ℕ × ℕ => (Denumerable.ofNat (List ℕ) z.2).map (G z.1)) :=
    cmap 0 ((Primrec.ofNat (List ℕ)).to_comp.comp snd) (hg.comp (fst.comp fst) snd).to₂
  exact (gather_pr.to_comp.comp h).of_eq (fun z => gather_map _ _)

theorem node_c (F : Family) (hm : Computable₂ (fun e n => (F.program e).accepts n))
    (hl : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Computable₂ (nodeRecode F) :=
  (option_bind (recodeList_c (pad_c F hm))
    (Computable.cond ((desc_primrec F (before_primrec F hl)).to_comp.comp (fst.comp fst) snd)
       (option_some.comp (Primrec.encode.to_comp.comp snd)) (const none)).to₂).to₂

theorem generator_c (F : Family) (hm : Computable₂ (fun e n => (F.program e).accepts n))
    (hl : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    Computable₂ (generatorRecode F) := by
  have hd : Primrec (fun p : ℕ × ℕ => p.2.div2.unpair) :=
    Primrec.unpair.comp (Primrec.nat_div2.comp Primrec.snd)
  have ho : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.snd.comp Primrec.fst)
  have hbit : Primrec₂ Nat.bit :=
    (Primrec.cond Primrec.fst
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂.of_eq (fun b n => by cases b <;> rfl)
  exact (option_bind ((node_c F hm hl).comp fst (Primrec.fst.comp hd).to_comp)
    (Primrec.cond (Primrec.and.comp ho (Primrec.beq.comp Primrec.snd (Primrec.const 0)))
      (Primrec.const none) (Primrec.option_some.comp (hbit.comp ho
        (Primrec₂.natPair.comp Primrec.snd (Primrec.snd.comp (hd.comp Primrec.fst)))))).to_comp.to₂).to₂

theorem actualProgram_computable_membership (F : Family)
    (hM : Computable₂ (fun e n => (F.program e).accepts n))
    (hL : Primrec (fun q : ℕ × ℕ × ℕ => (F.program q.1).before q.2.1 q.2.2)) :
    ∃ idx : ℕ → ℕ, Primrec idx ∧
      ∀ e, ImplementsStep (Pad F e) labels (fun i n => (Denumerable.ofNat Nat.Partrec.Code (idx i)).eval n) e := by
  obtain ⟨c,hc,he⟩ := issue_of_generator (Pad F) (generatorRecode F) (generator_c F hM hL)
    (generatorRecode_exact F) (Encodable.encode (0 : QI))
  refine ⟨fun e => Encodable.encode (c.curry e),hc,?_⟩
  intro e i x
  exact (he e (symbolCode (Pad F e) labels ⟨i,x⟩)).trans
    (AFScheduledNumericStep.implements_of_agreement F (test (Pad F)) (agrees F) e i x)

#print axioms actualProgram_computable_membership
end AFCompiledFamilySuccessor
