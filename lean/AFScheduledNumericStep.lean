import AFSchedulerSearch
import AFSchedulerLayout
import AFNumericPacketCodec

/-! Complete numeric successor pipeline. Only the finite candidate
verifier (including any calls to the source order) is a parameter. -/

namespace AFScheduledNumericStep

open AFNumericTransport AFSchedulerLayout AFSchedulerSearch

abbrev RawLayout := (List ℕ × List ℕ) × List (List ℕ)

def request (e name : ℕ) : ℕ := Nat.pair e name.unpair.1

def build (d : RawLayout) : Plan := packetLayout d.1.1 d.1.2 d.2

def run (test : ℕ → ℕ → Option RawLayout) (zeroCode e name : ℕ) : Part ℕ :=
  (leastResult (test (request e name))).map fun d => oneStepCode zeroCode (build d) name

end AFScheduledNumericStep
