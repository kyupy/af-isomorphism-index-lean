import StageScheduler
import Mathlib.Data.Nat.Find

/-! A finite checked queue of signed relations, tracked from their original stages. -/
namespace AFRelationQueue

open Matrix AFStageExtension AFStageScheduler AFEffectiveBratteli AFEffectiveScaled

abbrev Vector (s : StageCode) := Fin s.length → ℤ
abbrev Relations := (s : StageCode) → ℕ → Vector s

structure Origin (current : StageCode) where
  stage : StageCode
  matrix : Matrix (Fin current.length) (Fin stage.length) ℤ

def identityOrigin (s : StageCode) : Origin s := ⟨s, 1⟩

def intMatrix {r s : ℕ} (m : Mult s r) : Matrix (Fin s) (Fin r) ℤ :=
  m.map Int.ofNat

def push {old new : StageCode} (m : Mult new.length old.length) (o : Origin old) : Origin new :=
  ⟨o.stage, intMatrix m * o.matrix⟩

theorem push_action {old new : StageCode} (m : Mult new.length old.length)
    (o : Origin old) (v : Vector o.stage) :
    (push m o).matrix *ᵥ v = intMatrix m *ᵥ (o.matrix *ᵥ v) :=
  (Matrix.mulVec_mulVec _ _ _).symm

theorem push_zero {old new : StageCode} (m : Mult new.length old.length)
    (o : Origin old) (v : Vector o.stage) (h : o.matrix *ᵥ v = 0) :
    (push m o).matrix *ᵥ v = 0 := by rw [push_action, h, Matrix.mulVec_zero]

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α]

/-- The ledger paths are actual composites of the chosen successive matrices. -/
def ledger {p : ℕ → ℕ} {rq : Requests} {s : StageCode} {n : ℕ} :
    Path α p rq s n → List (Origin s)
  | .start s _ => [identityOrigin s]
  | .step prev f _ => identityOrigin f.candidate.1 :: (ledger prev).map (push f.matrix)

theorem ledger_identity {p : ℕ → ℕ} {rq : Requests} {s : StageCode} {n : ℕ}
    (path : Path α p rq s n) : identityOrigin s ∈ ledger α path := by
  cases path <;> exact List.Mem.head _

theorem ledger_push {p : ℕ → ℕ} {rq : Requests} {old : StageCode} {n : ℕ}
    (path : Path α p rq old n) (f : Found old)
    (hf : Certified α p old (batch rq (n+1)) f)
    (o : Origin old) (ho : o ∈ ledger α path) :
    push f.matrix o ∈ ledger α (.step path f hf) :=
  List.Mem.tail _ (List.mem_map.mpr ⟨o, ho, rfl⟩)

def relationCode (s : StageCode) (v : Vector s) : ℕ :=
  addCode α (sumCodes α (names s) (fun j ↦ (v j).toNat))
    (negCode α (sumCodes α (names s) (fun j ↦ (-v j).toNat)))

theorem relationCode_value (p : ℕ → ℕ) (s : StageCode) (v : Vector s) :
    value α p (relationCode α s v) = ∑ j, v j • value α p (names s j) := by
  rw [relationCode, add_correct, neg_correct, sumCodes_correct, sumCodes_correct, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← sub_zsmul, Int.toNat_sub_toNat_neg]

def AmbientZero (p : ℕ → ℕ) (s : StageCode) (v : Vector s) : Prop :=
  ∑ j, v j • value α p (names s j) = 0

variable [DecidableEq α]

def zeroTest (p : ℕ → ℕ) (s : StageCode) (v : Vector s) : Bool :=
  isZero α p (relationCode α s v)

theorem zeroTest_iff (p : ℕ → ℕ) (s : StageCode) (v : Vector s) :
    zeroTest α p s v = true ↔ AmbientZero α p s v := by
  rw [zeroTest, isZero_correct, relationCode_value, AmbientZero]

def Kills (p : ℕ → ℕ) (rel : Relations) {old new : StageCode}
    (os : List (Origin old)) (depth : ℕ) (m : Mult new.length old.length) : Prop :=
  ∀ o ∈ os, ∀ i < depth, AmbientZero α p o.stage (rel o.stage i) →
    (push m o).matrix *ᵥ rel o.stage i = 0

/-- Only validated exact ambient-zero words generate obligations. -/
def queueCheck (p : ℕ → ℕ) (rel : Relations) {old new : StageCode}
    (os : List (Origin old)) (depth : ℕ) (m : Mult new.length old.length) : Bool :=
  os.all fun o ↦ (List.range depth).all fun i ↦
    !zeroTest α p o.stage (rel o.stage i) || decide ((push m o).matrix *ᵥ rel o.stage i = 0)

theorem queueCheck_iff (p : ℕ → ℕ) (rel : Relations) {old new : StageCode}
    (os : List (Origin old)) (depth : ℕ) (m : Mult new.length old.length) :
    queueCheck α p rel os depth m = true ↔ Kills α p rel os depth m := by
  simp only [queueCheck, Kills, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h o ho i hi hz
    exact (h o ho i hi).resolve_left (fun hfalse ↦ by
      have ht := (zeroTest_iff α p o.stage _).mpr hz
      simp [ht] at hfalse)
  · intro h o ho i hi
    cases hb : zeroTest α p o.stage (rel o.stage i) with
    | false => exact .inl rfl
    | true => exact .inr (h o ho i hi ((zeroTest_iff α p o.stage _).mp hb))

def Joint (p : ℕ → ℕ) (rq : Requests) (rel : Relations) {old : StageCode} {n : ℕ}
    (path : Path α p rq old n) (f : Found old) : Prop :=
  Certified α p old (batch rq (n+1)) f ∧
    Kills α p rel (ledger α path) (n+1) f.matrix

def extra (p : ℕ → ℕ) (rel : Relations) {old new : StageCode}
    (os : List (Origin old)) (depth : ℕ) (m : Mult new.length old.length) : Bool :=
  ambientGood α p (names old) (names new) m && queueCheck α p rel os depth m

theorem extra_iff (p : ℕ → ℕ) (rel : Relations) {old new : StageCode}
    (os : List (Origin old)) (depth : ℕ) (m : Mult new.length old.length) :
    Valid (linkProblem α old new) m ∧ extra α p rel os depth m = true ↔
    LinkOK α p old new m ∧ Kills α p rel os depth m := by
  simp only [extra, Bool.and_eq_true, ambientGood_iff, queueCheck_iff, LinkOK, and_assoc]

def tryCandidate (p : ℕ → ℕ) (rq : Requests) (rel : Relations) {old : StageCode} {n : ℕ}
    (path : Path α p rq old n) (c : Candidate) : Option (Found old) :=
  if stageTest α p old ∧ stageTest α p c.1 ∧ coversTest α p c.1 (batch rq (n+1)) c.2 then
    (searchWith (linkProblem α old c.1) (extra α p rel (ledger α path) (n+1))).map (fun m ↦ ⟨c,m⟩)
  else none

theorem tryCandidate_sound (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n : ℕ} {path : Path α p rq old n} {c : Candidate} {f : Found old}
    (h : tryCandidate α p rq rel path c = some f) : f.candidate = c ∧ Joint α p rq rel path f := by
  by_cases hc : stageTest α p old ∧ stageTest α p c.1 ∧ coversTest α p c.1 (batch rq (n+1)) c.2
  · rw [tryCandidate, ite_eq_left hc] at h
    cases hm : searchWith (linkProblem α old c.1) (extra α p rel (ledger α path) (n+1)) with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      subst f
      have h' := (extra_iff α p rel (ledger α path) (n+1) m).mp (searchWith_sound hm)
      exact ⟨rfl, ⟨(stageTest_correct α p old).mp hc.1,
        (stageTest_correct α p c.1).mp hc.2.1,
        (coversTest_correct α p c.1 _ c.2).mp hc.2.2, h'.1⟩, h'.2⟩
  · simp [tryCandidate, hc] at h

theorem tryCandidate_complete (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n : ℕ} {path : Path α p rq old n} (w : Found old)
    (h : Joint α p rq rel path w) :
    ∃ f, tryCandidate α p rq rel path w.candidate = some f := by
  have ho := (stageTest_correct α p old).mpr h.1.1
  have hn := (stageTest_correct α p w.candidate.1).mpr h.1.2.1
  have hr := (coversTest_correct α p w.candidate.1 _ w.candidate.2).mpr h.1.2.2.1
  have hd : ∀ i, 0 < (linkProblem α old w.candidate.1).sourceDims i := fun i ↦ (h.1.1.1 i).1
  have h' := (extra_iff α p rel (ledger α path) (n+1) w.matrix).mpr ⟨h.1.2.2.2, h.2⟩
  cases hm : searchWith (linkProblem α old w.candidate.1) (extra α p rel (ledger α path) (n+1)) with
  | none => exact ((searchWith_none_iff _ hd).mp hm ⟨w.matrix, h'⟩).elim
  | some m => exact ⟨⟨w.candidate,m⟩, by simp [tryCandidate, ho, hn, hr, hm]⟩

def tryIndex (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n : ℕ} (path : Path α p rq old n) (i : ℕ) : Option (Found old) :=
  tryCandidate α p rq rel path (Denumerable.ofNat Candidate i)

theorem index_exists (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n : ℕ} {path : Path α p rq old n}
    (h : ∃ w, Joint α p rq rel path w) :
    ∃ i, (tryIndex α p rq rel path i).isSome := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨f,hf⟩ := tryCandidate_complete α p rq rel w hw
  refine ⟨Encodable.encode w.candidate, Option.isSome_iff_exists.mpr ⟨f, ?_⟩⟩
  rw [tryIndex, Denumerable.ofNat_encode, hf]

/-- Because the predicate is decidable, Nat.find executes a least-index
search. The existence proof ensures termination and is erased. -/
def chooseStep (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n : ℕ} (path : Path α p rq old n)
    (h : ∃ w, Joint α p rq rel path w) :
    {f : Found old // Joint α p rq rel path f} :=
  let ex := index_exists α p rq rel h
  let k := Nat.find ex
  let hk := Nat.find_spec ex
  let a := tryIndex α p rq rel path k
  ⟨a.get hk, (tryCandidate_sound α p rq rel (Option.some_get hk).symm).2⟩

/-- Callback stating the exact joint witness condition on finite certified paths.
This is an input to the conditional chain, not a conclusion of the search. -/
def Available (p : ℕ → ℕ) (rq : Requests) (rel : Relations) : Prop :=
  ∀ {old n} (path : Path α p rq old n), ∃ w, Joint α p rq rel path w

def selected {p : ℕ → ℕ} {rq : Requests} {rel : Relations} (h : Available α p rq rel)
    (s : State α p rq) : {f : Found s.stage // Joint α p rq rel s.path f} :=
  chooseStep α p rq rel s.path (h s.path)

def advance {p : ℕ → ℕ} {rq : Requests} {rel : Relations} (h : Available α p rq rel)
    (s : State α p rq) : State α p rq :=
  let f := selected α h s
  ⟨f.val.candidate.1, s.done+1, 0, .step s.path f.val f.property.1⟩

/-- Conditional executable finite prefixes. Each transition search terminates
under the supplied joint certificate existence callback. -/
def run {p : ℕ → ℕ} {rq : Requests} {rel : Relations} (h : Available α p rq rel)
    (s : State α p rq) : ℕ → State α p rq
  | 0 => s
  | n+1 => advance α h (run h s n)

theorem run_done {p : ℕ → ℕ} {rq : Requests} {rel : Relations} (h : Available α p rq rel)
    (s : State α p rq) (n : ℕ) : (run α h s n).done = s.done+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run α h s n).done+1 = s.done+(n+1)
    rw [ih, Nat.add_assoc]

theorem run_request {p : ℕ → ℕ} {rq : Requests} {rel : Relations}
    (h : Available α p rq rel) (s : State α p rq) (n i : ℕ) (hi : i < s.done+n) :
    Represented α p (run α h s n).stage (rq i) := by
  apply completed_request α (run α h s n) i
  rw [run_done]
  exact hi

def Seen {p : ℕ → ℕ} {rq : Requests} (s : State α p rq) (old : StageCode) : Prop :=
  ∃ o ∈ ledger α s.path, o.stage = old

/-- A recorded composite kills the indicated integer vector exactly. -/
def Dead {p : ℕ → ℕ} {rq : Requests} (s : State α p rq) (old : StageCode)
    (rel : Relations) (i : ℕ) : Prop :=
  ∃ o ∈ ledger α s.path, o.stage = old ∧ o.matrix *ᵥ rel o.stage i = 0

omit [DecidableEq α] in
theorem seen_self {p : ℕ → ℕ} {rq : Requests} (s : State α p rq) :
    Seen α s s.stage := ⟨identityOrigin s.stage, ledger_identity α s.path, rfl⟩

theorem seen_advance {p : ℕ → ℕ} {rq : Requests} {rel : Relations}
    (h : Available α p rq rel) {s : State α p rq} {old : StageCode} (ho : Seen α s old) :
    Seen α (advance α h s) old := by
  obtain ⟨o, ho, he⟩ := ho
  let f := selected α h s
  exact ⟨push f.val.matrix o, ledger_push α s.path f.val f.property.1 o ho, he⟩

theorem dead_advance {p : ℕ → ℕ} {rq : Requests} {rel : Relations}
    (h : Available α p rq rel) {s : State α p rq} {old : StageCode} {i : ℕ}
    (ho : Dead α s old rel i) : Dead α (advance α h s) old rel i := by
  obtain ⟨o, ho, he, hz⟩ := ho
  let f := selected α h s
  exact ⟨push f.val.matrix o, ledger_push α s.path f.val f.property.1 o ho,
    he, push_zero _ o _ hz⟩

theorem advance_kills {p : ℕ → ℕ} {rq : Requests} {rel : Relations}
    (h : Available α p rq rel) {s : State α p rq} {old : StageCode} {i : ℕ}
    (ho : Seen α s old) (hi : i < s.done+1) (hz : AmbientZero α p old (rel old i)) :
    Dead α (advance α h s) old rel i := by
  obtain ⟨o, ho, he⟩ := ho
  let f := selected α h s
  refine ⟨push f.val.matrix o, ledger_push α s.path f.val f.property.1 o ho, he, ?_⟩
  apply f.property.2 o ho i hi
  rwa [he]

theorem seen_later {p : ℕ → ℕ} {rq : Requests} {rel : Relations}
    (h : Available α p rq rel) (s : State α p rq) {old : StageCode} {k t : ℕ}
    (hkt : k ≤ t) (ho : Seen α (run α h s k) old) :
    Seen α (run α h s t) old := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
  clear hkt
  induction d with
  | zero => exact ho
  | succ d ih => exact seen_advance α h ih

theorem dead_later {p : ℕ → ℕ} {rq : Requests} {rel : Relations}
    (h : Available α p rq rel) (s : State α p rq) {old : StageCode} {k t i : ℕ}
    (hkt : k ≤ t) (ho : Dead α (run α h s k) old rel i) :
    Dead α (run α h s t) old rel i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
  clear hkt
  induction d with
  | zero => exact ho
  | succ d ih => exact dead_advance α h ih

/-- Relation number i originating at stage k is killed by stage (max k i)+1
and remains zero. Indices refer to the output chain, not to search wall time. -/
theorem eventually_eliminated {p : ℕ → ℕ} {rq : Requests} {rel : Relations}
    (h : Available α p rq rel) (s : State α p rq) (k i : ℕ)
    (hz : AmbientZero α p (run α h s k).stage (rel (run α h s k).stage i)) :
    ∀ t ≥ max k i + 1, Dead α (run α h s t) (run α h s k).stage rel i := by
  intro t ht
  apply dead_later α h s ht
  apply advance_kills α h
  · exact seen_later α h s (le_max_left k i) (seen_self α (run α h s k))
  · rw [run_done]
    have := le_max_right k i
    omega
  · exact hz

/-- Bounded inspection can be run without any existential assumption. -/
def boundedTry (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n : ℕ} (path : Path α p rq old n) (bound : ℕ) : Option (Found old) :=
  (List.range (bound+1)).findSome? (tryIndex α p rq rel path)

theorem boundedTry_sound (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n bound : ℕ} {path : Path α p rq old n} {f : Found old}
    (h : boundedTry α p rq rel path bound = some f) : Joint α p rq rel path f := by
  obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
  exact (tryCandidate_sound α p rq rel hi).2

theorem boundedTry_complete (p : ℕ → ℕ) (rq : Requests) (rel : Relations)
    {old : StageCode} {n bound : ℕ} {path : Path α p rq old n} (w : Found old)
    (hw : Joint α p rq rel path w) (hb : Encodable.encode w.candidate ≤ bound) :
    ∃ f, boundedTry α p rq rel path bound = some f := by
  obtain ⟨f,hf⟩ := tryCandidate_complete α p rq rel w hw
  apply Option.isSome_iff_exists.mp
  apply List.findSome?_isSome_iff.mpr
  refine ⟨Encodable.encode w.candidate, List.mem_range.mpr (Nat.lt_succ_of_le hb),
    Option.isSome_iff_exists.mpr ⟨f, ?_⟩⟩
  rw [tryIndex, Denumerable.ofNat_encode, hf]

private def demoP := AFEffectiveTree.primeLabels
private def third : ℕ := Encodable.encode (((1,1), AFEffectiveTree.indexZero ℕ) : Raw)
private def twoBlocks : StageCode := [(1,third),(2,third)]
private def oneBlock : StageCode := [(3,third)]
private def identity : Mult twoBlocks.length twoBlocks.length := 1
private def merge : Mult oneBlock.length twoBlocks.length := fun _ _ ↦ 1
private def requestToKill : Relations := fun _s i j ↦ if i=0 then (if j.val=0 then 1 else -1)
  else if j.val=0 then 1 else 0
private def requestStream : Requests := fun _ ↦ (true, third)

#guard zeroTest ℕ demoP twoBlocks (requestToKill twoBlocks 0)
#guard !(zeroTest ℕ demoP twoBlocks (requestToKill twoBlocks 1))
#guard queueCheck ℕ demoP requestToKill [identityOrigin twoBlocks] 2 merge
#guard !(queueCheck ℕ demoP requestToKill [identityOrigin twoBlocks] 2 identity)
#guard ((AFStageScheduler.init ℕ demoP requestStream twoBlocks).map (fun s ↦
  (tryCandidate ℕ demoP requestStream requestToKill s.path (oneBlock, [[(1,0)]])).isSome)).getD false
#guard ((AFStageScheduler.init ℕ demoP requestStream twoBlocks).map (fun s ↦
  (tryCandidate ℕ demoP requestStream requestToKill s.path (twoBlocks, [[(1,0),(0,0)]])).isNone)).getD false

/-- Supplied explicitly, the default clock enumerates every signed vector
at each origin, not merely those used in the examples. -/
def allVectors : Relations := fun _s i j ↦ (Denumerable.ofNat (List ℤ) i).getD j.val 0

theorem allVectors_surjective (s : StageCode) : Function.Surjective (allVectors s) := by
  intro v
  refine ⟨Encodable.encode (List.ofFn v), ?_⟩
  funext j
  rw [allVectors, Denumerable.ofNat_encode, List.getD_eq_getElem?_getD]
  simp [j.isLt]

theorem eventually_eliminates_every_zero_vector {p : ℕ → ℕ} {rq : Requests}
    (h : Available α p rq allVectors) (s : State α p rq) (k : ℕ)
    (v : Vector (run α h s k).stage)
    (hz : AmbientZero α p (run α h s k).stage v) :
    ∃ i, allVectors (run α h s k).stage i = v ∧
      ∀ t ≥ max k i + 1, Dead α (run α h s t) (run α h s k).stage allVectors i := by
  obtain ⟨i, hi⟩ := allVectors_surjective _ v
  refine ⟨i, hi, eventually_eliminated α h s k i ?_⟩
  rw [hi]
  exact hz

#print axioms relationCode_value
#print axioms zeroTest_iff
#print axioms queueCheck_iff
#print axioms tryCandidate_sound
#print axioms tryCandidate_complete
#print axioms index_exists
#print axioms chooseStep
#print axioms run_done
#print axioms run_request
#print axioms advance_kills
#print axioms dead_later
#print axioms eventually_eliminated
#print axioms boundedTry_sound
#print axioms boundedTry_complete
#print axioms allVectors_surjective
#print axioms eventually_eliminates_every_zero_vector

end AFRelationQueue
