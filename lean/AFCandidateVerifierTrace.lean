import AFCandidateVerifier

namespace AFCandidateVerifier
open AFStageExtension AFStageScheduler AFRelationQueue AFEffectiveBratteli AFEffectiveScaled

def arithmetic (s t : StageCode) (m : Rows ℕ) :=
  allN t.length (fun j => decide (sumN s.length (fun i => atRow m j i * (coord s i).1) = (coord t j).1)) &&
  allN s.length (fun i => anyN t.length fun j => decide (0 < atRow m j i))

def weightOK (o : Ops) (s t : StageCode) (m : Rows ℕ) :=
  allN s.length (fun i => decide (sumN t.length (fun j => o.trace (coord t j).2 * ((atRow m j i : ℕ) : ℚ)) =
    o.trace (coord s i).2))

theorem split_matrix (o : Ops) (s t : StageCode) (m : Rows ℕ) :
    matrixOK o s t m = (arithmetic s t m && weightOK o s t m) := by
  unfold matrixOK arithmetic weightOK
  grind only

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] [DecidableEq α]
theorem weight_of_ambient (p : ℕ → ℕ) (s t : StageCode) (m : Rows ℕ)
    (h : ambient (actualOps α p) s t m = true) : weightOK (actualOps α p) s t m = true := by
  rw [ambient,allN_iff] at h
  rw [weightOK,allN_iff]
  intro i
  have hi := h i
  simp only [decide_eq_true_eq,sumN_eq,coord_fin]
  have hsum := (eq_correct α p _ _).mp hi
  rw [lin_actual,sumCodes_correct] at hsum
  have ht := congrArg AFTraceKernel.traceQ hsum
  simpa only [map_sum,map_nsmul,nsmul_eq_mul,← trace_correct α p,mul_comm,
    coord_fin,names,actualOps] using ht

def finiteCheck (o : Ops) (s : StageCode) (os : List RawOrigin) (d : ℕ) (rs : Request) (c : Candidate) :
    Option Output :=
  if stage o s && stage o c.1 && cover o c.1 rs c.2 then
    ((enumerateRows (sumN c.1.length (fun j => (coord c.1 j).1) + 1) c.1.length s.length).find?
      (fun m => arithmetic s c.1 m && (ambient o s c.1 m && queue o s c.1 os d m))).map
      (fun m => (c,m))
  else none

theorem finiteCheck_eq (p : ℕ → ℕ) (s : StageCode) (os : List RawOrigin) (d : ℕ)
    (rs : Request) (c : Candidate) :
    finiteCheck (actualOps α p) s os d rs c = check (actualOps α p) s os d rs c := by
  unfold finiteCheck check
  split
  · congr 2
    funext m
    rw [split_matrix]
    cases h : ambient (actualOps α p) s c.1 m with
    | false => simp
    | true => simp [weight_of_ambient α p s c.1 m h]
  · rfl

#print axioms finiteCheck_eq
end AFCandidateVerifier
