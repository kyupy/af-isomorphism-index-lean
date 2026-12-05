import StageExtension

/-!
# A resumable bounded scheduler for stage extensions

Hints are untrusted data and never bypass the audited one-step verifier.
On a miss, increase the search bound without changing the stage or request.
Success adds a checked edge and resets the bound for the next request prefix.
Termination of each finite run is unconditional; advancing forever requires
the explicit witness hypothesis for every reachable prefix.
-/

namespace AFStageScheduler

open AFStageExtension AFEffectiveScaled AFTraceKernel

abbrev Requests := ℕ → Bool × ℕ
abbrev Hint := ℕ → StageCode → Option Candidate

def batch (rs : Requests) (done : ℕ) : Request := (List.range done).map rs

variable (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]

/-- The indexed path stores actual matrices, with the exact old/new dimensions
and ambient class identities certified at each consecutive edge. -/
inductive Path (p : ℕ → ℕ) (rs : Requests) : StageCode → ℕ → Type
  | start (s : StageCode) (h : StageOK α p s) : Path p rs s 0
  | step {old : StageCode} {n : ℕ} (prev : Path p rs old n) (f : Found old)
      (ok : Certified α p old (batch rs (n+1)) f) : Path p rs f.candidate.1 (n+1)

omit [DecidableEq α] in
theorem path_stageOK {p : ℕ → ℕ} {rs : Requests} {s : StageCode} {n : ℕ}
    (path : Path α p rs s n) : StageOK α p s := by
  cases path with
  | start _ h => exact h
  | step _ _ h => exact h.2.1

omit [DecidableEq α] in
theorem path_covers {p : ℕ → ℕ} {rs : Requests} {s : StageCode} {n : ℕ}
    (path : Path α p rs s n) (h : 0 < n) : ∃ cs, Covers α p s (batch rs n) cs := by
  cases path with
  | start _ _ => exact (Nat.lt_irrefl _ h).elim
  | step _ f hcert => exact ⟨f.candidate.2, hcert.2.2.1⟩

/-- The computed stages in order, including the initial stage. The path
itself additionally retains the matrices and proofs for its adjacent edges. -/
def stageCodes {p : ℕ → ℕ} {rs : Requests} {s : StageCode} {n : ℕ} :
    Path α p rs s n → List StageCode
  | .start s _ => [s]
  | .step prev f _ => stageCodes prev ++ [f.candidate.1]

omit [DecidableEq α] in
theorem stageCodes_length {p : ℕ → ℕ} {rs : Requests} {s : StageCode} {n : ℕ}
    (path : Path α p rs s n) : (stageCodes α path).length = n + 1 := by
  induction path with
  | start => rfl
  | step _ _ _ ih => simp only [stageCodes, List.length_append, List.length_singleton, ih]

structure State (p : ℕ → ℕ) (rs : Requests) where
  stage : StageCode
  done : ℕ
  budget : ℕ
  path : Path α p rs stage done

def init (p : ℕ → ℕ) (rs : Requests) (s : StageCode) : Option (State α p rs) :=
  if h : stageTest α p s then
    some ⟨s, 0, 0, .start s ((stageTest_correct α p s).mp h)⟩
  else none

def offer {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs) : Option (Found s.stage) :=
  let target := batch rs (s.done+1)
  match (hint s.done s.stage).bind (verifyCandidate α p s.stage target) with
  | some f => some f
  | none => boundedSearch α p s.stage target s.budget

theorem offer_sound {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs)
    {f : Found s.stage} (h : offer α hint s = some f) :
    Certified α p s.stage (batch rs (s.done+1)) f := by
  unfold offer at h
  cases he : hint s.done s.stage with
  | none =>
    simp only [he, Option.bind_none] at h
    exact boundedSearch_sound α p h
  | some c =>
    simp only [he, Option.bind_some] at h
    cases hc : verifyCandidate α p s.stage (batch rs (s.done+1)) c with
    | none =>
      simp only [hc] at h
      exact boundedSearch_sound α p h
    | some x =>
      simp only [hc, Option.some.injEq] at h
      subst f
      exact (verifyCandidate_sound α p hc).2

theorem offer_of_bounded {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs)
    {f : Found s.stage} (h : boundedSearch α p s.stage (batch rs (s.done+1)) s.budget = some f) :
    ∃ g, offer α hint s = some g := by
  cases he : hint s.done s.stage with
  | none => exact ⟨f, by simpa only [offer, he, Option.bind_none] using h⟩
  | some c =>
    cases hc : verifyCandidate α p s.stage (batch rs (s.done+1)) c with
    | none => exact ⟨f, by simpa only [offer, he, Option.bind_some, hc] using h⟩
    | some g => exact ⟨g, by simp only [offer, he, Option.bind_some, hc]⟩

def certifiedOffer {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs) :
    Option {f : Found s.stage // Certified α p s.stage (batch rs (s.done+1)) f} :=
  (offer α hint s).pbind (fun f h ↦ some ⟨f, offer_sound α hint s h⟩)

def tick {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs) : State α p rs :=
  match certifiedOffer α hint s with
  | none => {s with budget := s.budget+1}
  | some ⟨f,h⟩ => ⟨f.candidate.1, s.done+1, 0, .step s.path f h⟩

theorem tick_miss {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs)
    (h : offer α hint s = none) : tick α hint s = {s with budget := s.budget+1} := by
  rw [tick, certifiedOffer, Option.pbind_none' h]

theorem tick_hit {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs)
    {f : Found s.stage} (h : offer α hint s = some f) :
    tick α hint s = ⟨f.candidate.1, s.done+1, 0, .step s.path f (offer_sound α hint s h)⟩ := by
  rw [tick, certifiedOffer, Option.pbind_some' h]

theorem tick_nondecreasing {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs) :
    s.done ≤ (tick α hint s).done := by
  cases h : offer α hint s with
  | none => rw [tick_miss α hint s h]
  | some f =>
    rw [tick_hit α hint s h]
    exact Nat.le_succ _

def run {p : ℕ → ℕ} {rs : Requests} (hint : Hint) : ℕ → State α p rs → State α p rs
  | 0, s => s
  | n+1, s => run hint n (tick α hint s)

theorem run_add {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (m n : ℕ) (s : State α p rs) :
    run α hint (m+n) s = run α hint n (run α hint m s) := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add, run]
  | succ m ih => rw [Nat.succ_add, run, run, ih]

theorem run_nondecreasing {p : ℕ → ℕ} {rs : Requests} (hint : Hint)
    (n : ℕ) (s : State α p rs) : s.done ≤ (run α hint n s).done := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (tick_nondecreasing α hint s).trans (ih _)

theorem run_length_bound {p : ℕ → ℕ} {rs : Requests} (hint : Hint)
    (n : ℕ) (s : State α p rs) : (run α hint n s).done ≤ s.done+n := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    apply (ih _).trans
    cases he : offer α hint s with
    | none =>
      rw [tick_miss α hint s he]
      change s.done+n ≤ s.done+(n+1)
      omega
    | some f =>
      rw [tick_hit α hint s he]
      change (s.done+1)+n ≤ s.done+(n+1)
      omega

/-- A concrete in-sight witness yields progress within a concrete number of
ticks even when every hint is absent or invalid. -/
theorem progress_within {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (k : ℕ) (s : State α p rs)
    (w : Found s.stage) (hw : Certified α p s.stage (batch rs (s.done+1)) w)
    (hb : Encodable.encode w.candidate ≤ s.budget+k) :
    ∃ t ≤ k+1, s.done < (run α hint t s).done := by
  induction k generalizing s with
  | zero =>
    obtain ⟨f, hf⟩ := boundedSearch_complete α p w hb hw
    obtain ⟨g, hg⟩ := offer_of_bounded α hint s hf
    refine ⟨1, le_rfl, ?_⟩
    rw [run, run, tick_hit α hint s hg]
    exact Nat.lt_succ_self _
  | succ k ih =>
    cases he : offer α hint s with
    | some g =>
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      rw [run, run, tick_hit α hint s he]
      exact Nat.lt_succ_self _
    | none =>
      let s' : State α p rs := {s with budget := s.budget+1}
      have hb' : Encodable.encode w.candidate ≤ s'.budget+k := by
        change Encodable.encode w.candidate ≤ (s.budget+1)+k
        omega
      obtain ⟨t, ht, hp⟩ := ih s' w hw hb'
      refine ⟨t+1, Nat.succ_le_succ ht, ?_⟩
      rw [run, tick_miss α hint s he]
      exact hp

/-- The only infinitary hypothesis. Every prefix reached by successful
transitions must admit a next certified extension. The initial state and the
path are part of the quantified data; no witness is selected by classical choice. -/
def Available (p : ℕ → ℕ) (rs : Requests) : Prop :=
  ∀ (s : State α p rs), ∃ w : Found s.stage,
    Certified α p s.stage (batch rs (s.done+1)) w

/-- Only states actually visited by this particular run need witnesses. -/
def AvailableFrom {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (start : State α p rs) : Prop :=
  ∀ t, let s := run α hint t start
    ∃ w : Found s.stage, Certified α p s.stage (batch rs (s.done+1)) w

theorem reaches {p : ℕ → ℕ} {rs : Requests} (hint : Hint) (s : State α p rs)
    (h : AvailableFrom α hint s) (n : ℕ) :
    ∃ t, n ≤ (run α hint t s).done := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    let s' := run α hint t s
    obtain ⟨w, hw⟩ := h t
    have hb : Encodable.encode w.candidate ≤ s'.budget + Encodable.encode w.candidate :=
      Nat.le_add_left _ _
    obtain ⟨k, _, hk⟩ := progress_within α hint _ s' w hw hb
    refine ⟨t+k, ?_⟩
    rw [run_add]
    exact (Nat.succ_le_succ ht).trans (Nat.succ_le_of_lt hk)

def Represented (p : ℕ → ℕ) (s : StageCode) (request : Bool × ℕ) : Prop :=
  ∃ a b : Fin s.length → ℕ,
    (request.1 = true → ∀ j, b j = 0) ∧
    ((∑ j, a j • value α p (names s j)) - (∑ j, b j • value α p (names s j))) =
      value α p request.2

omit [DecidableEq α] in
theorem completed_request {p : ℕ → ℕ} {rs : Requests} (s : State α p rs)
    (j : ℕ) (hj : j < s.done) :
    Represented α p s.stage (rs j) := by
  obtain ⟨cs, hc⟩ := path_covers α s.path (Nat.zero_lt_of_lt hj)
  let i : Fin (batch rs s.done).length := ⟨j, by simpa [batch] using hj⟩
  have hi : (batch rs s.done).get i = rs j := by
    simp [batch, i]
  refine ⟨fun k ↦ (coeff cs i k).1, fun k ↦ (coeff cs i k).2, ?_⟩
  simpa only [hi] using hc i

theorem request_eventually_included {p : ℕ → ℕ} {rs : Requests} (hint : Hint)
    (s : State α p rs) (h : AvailableFrom α hint s) (j : ℕ) :
    ∃ t, ∀ k ≥ t, Represented α p (run α hint k s).stage (rs j) := by
  obtain ⟨t, ht⟩ := reaches α hint s h (j+1)
  refine ⟨t, fun k htk ↦ ?_⟩
  apply completed_request α _ j
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le htk
  rw [run_add]
  exact (Nat.lt_of_succ_le ht).trans_le (run_nondecreasing α hint v _)

/-- A universal callback assigning existence on certified paths is sufficient,
but the fairness theorem itself needs only the weaker visited-state hypothesis. -/
theorem availableFrom_of_available {p : ℕ → ℕ} {rs : Requests} (hint : Hint)
    (s : State α p rs) (h : Available α p rs) : AvailableFrom α hint s :=
  fun t ↦ h (run α hint t s)

private def demoPrime := AFEffectiveTree.primeLabels
private def unitStage : StageCode := [(1, unitCode ℕ)]
private def thirdsStage : StageCode := [(3, thirdName)]
where thirdName := Encodable.encode (((1,1), AFEffectiveTree.indexZero ℕ) : Raw)
private def stream : Requests := fun _ ↦ (true, (thirdsStage.headD (0,0)).2)
private def hintStream : Hint := fun n _ ↦ some (thirdsStage, List.replicate (n+1) [(1,0)])
private def demoDone (h : Hint) (ticks : ℕ) : Option ℕ :=
  (init ℕ demoPrime stream unitStage).map (fun s ↦ (run ℕ h ticks s).done)

#guard demoDone hintStream 0 == some 0
#guard demoDone hintStream 1 == some 1
#guard demoDone hintStream 2 == some 2
#guard demoDone (fun _ _ ↦ none) 2 == some 0
#guard demoDone (fun _ _ ↦ some ([], [])) 2 == some 0
#guard (init ℕ demoPrime stream []).isNone

private def ninthCode := Encodable.encode (((1,2), AFEffectiveTree.indexZero ℕ) : Raw)
private def mixedStream : Requests := fun n ↦ if n = 0 then stream 0 else (true, ninthCode)
private def mixedHint : Hint := fun n _ ↦
  if n = 0 then hintStream n unitStage
  else some ([(9, ninthCode)], [(3,0)] :: List.replicate n [(1,0)])

-- The second stage must cover the newly requested ninth and still cover the third.
#guard ((init ℕ demoPrime mixedStream unitStage).map fun s ↦
    (stageCodes ℕ (run ℕ mixedHint 2 s).path).map (fun c ↦ (c.headD (0,0)).1)) == some [1,3,9]

#print axioms path_stageOK
#print axioms path_covers
#print axioms stageCodes_length
#print axioms offer_sound
#print axioms tick_miss
#print axioms tick_hit
#print axioms tick_nondecreasing
#print axioms run_add
#print axioms run_nondecreasing
#print axioms run_length_bound
#print axioms progress_within
#print axioms reaches
#print axioms completed_request
#print axioms request_eventually_included
#print axioms availableFrom_of_available

end AFStageScheduler
