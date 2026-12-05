import AFCandidatePrefix
import AFScaledTreeEquality
import AFPrimeLabelIndex
import AFScheduledNumericStepIndex
import Mathlib.Computability.PartrecCode

namespace AFCompiledCandidate
open AFCandidateVerifier AFEffectiveScaled AFEffectiveTree AFScaledScalarCore
open AFScaledWordCode AFScaledTreeEquality AFCandidatePrefix
open Computable

variable (S : ℕ → Type*) [∀ e, Preorder (S e)] [∀ e, DecidableLT (S e)]
  [∀ e, Encodable (S e)] [∀ e, DecidableEq (S e)]
variable (G : ℕ → ℕ → Option ℕ)
abbrev GeneratorAgreement := ∀ e n, G e n =
  (Encodable.decode (α := Generator (S e)) n).map Encodable.encode

theorem scalarPrograms (hG : Primrec₂ G) (agree : GeneratorAgreement S G) :
    ScalarPrograms (fun e => actualOps (S e) primeLabels) := by
  constructor
  · exact (Computable.const 0).of_eq (fun e => (zeroCode_exact (S e)).symm)
  · exact (Computable.const 42).of_eq (fun e => (unitCode_exact (S e)).symm)
  · exact (add_primrec hG).to_comp.of_eq (fun z => add_exact G z.1 (agree z.1) z.2.1 z.2.2)
  · exact (neg_primrec hG).to_comp.of_eq (fun z => neg_exact G z.1 (agree z.1) z.2)
  · exact (tracePositive_primrec.to_comp.comp Computable.snd).of_eq
      (fun z => tracePositive_exact (S z.1) z.2)
  · exact (equal_primrec (evalEq_primrec AFPrimeLabelIndex.primeLabels_primrec hG)).to_comp.of_eq
      (fun z => equal_exact primeLabels (evalEq primeLabels G) z.1
        (evalEq_exact primeLabels (fun i => (primeLabels_isPrime i).pos) G z.1 (agree z.1)) z.2.1 z.2.2)

def test (key k : ℕ) := actualTry (S key.unpair.1) primeLabels key.unpair.2 k
@[simp] theorem test_at (e n k : ℕ) :
    test S (Nat.pair e n) k = actualTry (S e) primeLabels n k := by unfold test; rw [Nat.unpair_pair]

theorem test_computable_of_scalars (h : ScalarPrograms (fun e => actualOps (S e) primeLabels)) :
    Computable₂ (test S) :=
  ((source_try_computable S (fun _ => primeLabels) h).comp
    ((fst.comp (Primrec.unpair.to_comp.comp fst)).pair
      ((snd.comp (Primrec.unpair.to_comp.comp fst)).pair snd))).to₂

def rawRun (zeroCode : ℕ) := AFScheduledNumericStep.run (test S) zeroCode

theorem rawRun_partrec_of_scalars (h : ScalarPrograms (fun e => actualOps (S e) primeLabels))
    (zeroCode : ℕ) : Partrec₂ (rawRun S zeroCode) :=
  AFScheduledNumericStep.run_partrec (test_computable_of_scalars S h) zeroCode

theorem issue_of_scalars (h : ScalarPrograms (fun e => actualOps (S e) primeLabels))
    (z : ℕ) : ∃ c : Nat.Partrec.Code,
    Primrec (fun e => Encodable.encode (c.curry e)) ∧
      ∀ e n, (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode (c.curry e))).eval n = rawRun S z e n := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec₂.unpaired'.mpr (rawRun_partrec_of_scalars S h z))
  refine ⟨c,Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id),?_⟩
  intro e n
  rw [Denumerable.ofNat_encode,Nat.Partrec.Code.eval_curry,hc]
  simp [Nat.unpaired]


section generalDecoder

/-- Separate the finite oracle query tape from primitive-recursive word assembly. -/
def collect (l : List (ℤ × Option ℕ)) : Option RawWord :=
  l.foldr (fun a t => a.2.bind fun k => t.map fun v => (a.1,k)::v) (some [])

theorem collect_pr : Primrec collect := by
  exact Primrec.list_foldr Primrec.id (Primrec.const (some []))
    (Primrec.option_bind (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (((Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair (Primrec.snd.comp Primrec.fst))) Primrec.snd).to₂).to₂).to₂

theorem collect_exact (e : ℕ) (G : ℕ → ℕ → Option ℕ) (l : RawWord) :
    collect (l.map (fun t => (t.1,G e t.2))) =
      l.foldr (fun a ih => recodeHead G e a ih) (some []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (G e a.2).bind _ = (G e a.2).bind _
    rw [← ih]
    rfl

theorem wordOrEmpty_c {G : ℕ → ℕ → Option ℕ} (hg : Computable₂ G) :
    Computable₂ (wordOrEmpty G) := by
  have hTape : Computable (fun z : ℕ × ℕ =>
      (Denumerable.ofNat RawWord z.2).map (fun t => (t.1,G z.1 t.2))) :=
    cmap (0,0) ((Primrec.ofNat RawWord).to_comp.comp snd)
      ((fst.comp snd).pair (hg.comp (fst.comp fst) (snd.comp snd))).to₂
  exact (option_getD (collect_pr.to_comp.comp hTape) (const [])).of_eq
    (fun z => by unfold wordOrEmpty decodeRawWord; rw [collect_exact])

theorem add_c {G : ℕ → ℕ → Option ℕ} (hg : Computable₂ G) :
    Computable (fun z : ℕ × ℕ × ℕ => add G z.1 z.2.1 z.2.2) := by
  have hx : Computable (fun z : ℕ × ℕ × ℕ => Denumerable.ofNat Raw z.2.1) :=
    (Primrec.ofNat Raw).to_comp.comp (fst.comp snd)
  have hy : Computable (fun z : ℕ × ℕ × ℕ => Denumerable.ofNat Raw z.2.2) :=
    (Primrec.ofNat Raw).to_comp.comp (snd.comp snd)
  have hh := wordOrEmpty_c hg
  exact Primrec.encode.to_comp.comp ((sumQ_primrec.to_comp.comp (fst.comp hx) (fst.comp hy)).pair
    (Primrec.encode.to_comp.comp (list_append.comp
      (hh.comp fst (snd.comp hx)) (hh.comp fst (snd.comp hy)))))

theorem neg_c {G : ℕ → ℕ → Option ℕ} (hg : Computable₂ G) : Computable₂ (neg G) := by
  have hx : Computable (fun z : ℕ × ℕ => Denumerable.ofNat Raw z.2) := (Primrec.ofNat Raw).to_comp.comp snd
  have hn : Primrec (fun l : RawWord => l.map (fun t => (-t.1,t.2))) :=
    Primrec.list_map Primrec.id ((intNeg_primrec.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.encode.to_comp.comp ((negQ_primrec.to_comp.comp (fst.comp hx)).pair
    (Primrec.encode.to_comp.comp (hn.to_comp.comp ((wordOrEmpty_c hg).comp fst (snd.comp hx)))))).to₂

theorem equal_c {G : ℕ → ℕ → Option ℕ} (hg : Computable₂ G) :
    Computable (fun z : ℕ × ℕ × ℕ => equal (evalEq primeLabels G) z.1 z.2.1 z.2.2) := by
  have hx : Computable (fun z : ℕ × ℕ × ℕ => Denumerable.ofNat Raw z.2.1) :=
    (Primrec.ofNat Raw).to_comp.comp (fst.comp snd)
  have hy : Computable (fun z : ℕ × ℕ × ℕ => Denumerable.ofNat Raw z.2.2) :=
    (Primrec.ofNat Raw).to_comp.comp (snd.comp snd)
  have ha := (allRaw_primrec AFPrimeLabelIndex.primeLabels_primrec).to_comp
  exact Primrec.and.to_comp.comp (eqQ_primrec.to_comp.comp (fst.comp hx) (fst.comp hy))
    (compare_primrec.to_comp.comp (ha.comp ((wordOrEmpty_c hg).comp fst (snd.comp hx)))
      (ha.comp ((wordOrEmpty_c hg).comp fst (snd.comp hy))))

theorem scalarPrograms_c (hG : Computable₂ G) (agree : GeneratorAgreement S G) :
    ScalarPrograms (fun e => actualOps (S e) primeLabels) := by
  constructor
  · exact (Computable.const 0).of_eq (fun e => (zeroCode_exact (S e)).symm)
  · exact (Computable.const 42).of_eq (fun e => (unitCode_exact (S e)).symm)
  · exact (add_c hG).of_eq (fun z => add_exact G z.1 (agree z.1) z.2.1 z.2.2)
  · exact (neg_c hG).of_eq (fun z => neg_exact G z.1 (agree z.1) z.2)
  · exact (tracePositive_primrec.to_comp.comp Computable.snd).of_eq
      (fun z => tracePositive_exact (S z.1) z.2)
  · exact (equal_c hG).of_eq (fun z => equal_exact primeLabels (evalEq primeLabels G) z.1
      (evalEq_exact primeLabels (fun i => (primeLabels_isPrime i).pos) G z.1 (agree z.1)) z.2.1 z.2.2)
end generalDecoder

theorem issue_of_generator (hG : Computable₂ G) (agree : GeneratorAgreement S G) (z : ℕ) :
    ∃ c : Nat.Partrec.Code, Primrec (fun e => Encodable.encode (c.curry e)) ∧
      ∀ e n, (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode (c.curry e))).eval n = rawRun S z e n :=
  issue_of_scalars S (scalarPrograms_c S G hG agree) z

#print axioms scalarPrograms
#print axioms issue_of_generator
end AFCompiledCandidate
