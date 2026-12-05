import AFScheduledNumericStep
import AFSchedulerSearchIndex
import AFSchedulerLayoutIndex
import AFNumericPacketCodecIndex

namespace AFScheduledNumericStep

open AFNumericTransport AFSchedulerLayout AFSchedulerSearch

theorem request_primrec : Primrec₂ request :=
  (Primrec.encode.comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to₂

/-- No hidden infinite operation after the finite candidate check: the
least-search and all processing of its output are actual Partrec code. -/
theorem run_partrec {test : ℕ → ℕ → Option RawLayout} (h : Computable₂ test)
    (zeroCode : ℕ) : Partrec₂ (run test zeroCode) := by
  have hs : Partrec (fun p : ℕ × ℕ => leastResult (test (request p.1 p.2))) :=
    Partrec.comp (f := fun i => leastResult (test i)) (g := fun p : ℕ × ℕ => request p.1 p.2)
      (leastResult_partrec h) request_primrec.to_comp
  have hb : Primrec build := packetLayout_primrec
  have hm : Computable₂ (fun (p : ℕ × ℕ) d => oneStepCode zeroCode (build d) p.2) :=
    ((oneStepCode_primrec zeroCode).to_comp.comp (hb.to_comp.comp Computable.snd)
      (Computable.snd.comp Computable.fst)).to₂
  exact (hs.map hm).to₂

#print axioms run_partrec

end AFScheduledNumericStep
