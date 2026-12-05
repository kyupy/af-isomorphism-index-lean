import AFSchedulerSearch
import AFSchedulerLayoutActual
import RecoveredUniformFamily

/-! The bounded layout certificate is precisely what comes out of the
actual relation-queue least-candidate search. -/

namespace AFSchedulerSearch

open AFRelationQueue AFStageExtension AFExecutablePresentation
open AFRecoveredUniformFamily

abbrev LayoutData := (List ℕ × List ℕ) × List (List ℕ)

def ofFound (old : StageCode) (f : Found old) : LayoutData :=
  ((List.ofFn (dims old),List.ofFn (dims f.candidate.1)),
    List.ofFn fun j => List.ofFn (f.matrix j))

variable (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α]
  [Encodable α] (p : ℕ → ℕ)

def beforeStep (n : ℕ) : AFStageScheduler.State α p (AFSchedulerLimit.allRequests α p) :=
  AFRelationQueue.run α (AFBasisAvailability.canonical_available α p)
    (AFPureRefinement.initial α p (AFSchedulerLimit.allRequests α p)) n

def tryLayout (n k : ℕ) : Option LayoutData :=
  (tryIndex α p (AFSchedulerLimit.allRequests α p) allVectors
    (beforeStep α p n).path k).map (ofFound (beforeStep α p n).stage)

def projectedPacket (n : ℕ) : LayoutData :=
  (((packet α p n).source.map BlockData.dim,
    (packet α p n).target.map BlockData.dim), (packet α p n).rows)

theorem selected_has_layout (n : ℕ) :
    ofFound (beforeStep α p n).stage
      (selected α (AFBasisAvailability.canonical_available α p) (beforeStep α p n)).val =
    projectedPacket α p n := by
  unfold ofFound projectedPacket
  simp only [packet, List.map_ofFn]
  rfl

/-- The same least accepted candidate as the original scheduler supplies
the exact finite packet, not just some admissible candidate. -/
theorem leastTryLayout_eq_packet (n : ℕ) :
    leastResult (tryLayout α p n) = Part.some (projectedPacket α p n) := by
  have h := AFBasisAvailability.search_has_witness α p (beforeStep α p n).path
  unfold tryLayout
  calc
    _ = Part.some (ofFound (beforeStep α p n).stage
        (selected α (AFBasisAvailability.canonical_available α p) (beforeStep α p n)).val) :=
      leastResult_mapped_hit _ _ h
    _ = _ := congrArg Part.some (selected_has_layout α p n)

/-- For every supplied valid source order, including the recovered actual
family, the numeric least search is defined and supplies its exact packet. -/
theorem family_layout_search (F : Family) (e n : ℕ) :
    leastResult (tryLayout (Pad F e) labels n) =
      Part.some (projectedPacket (Pad F e) labels n) :=
  leastTryLayout_eq_packet (Pad F e) labels n

theorem family_layout_halts (F : Family) (e n : ℕ) :
    (leastResult (tryLayout (Pad F e) labels n)).Dom := by
  rw [family_layout_search]
  trivial

#print axioms leastTryLayout_eq_packet
#print axioms family_layout_halts

end AFSchedulerSearch
