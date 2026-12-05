import RelationQueue

namespace AFCandidateVerifier
open AFStageExtension AFStageScheduler AFRelationQueue AFEffectiveBratteli AFEffectiveScaled
open Matrix

abbrev Rows (T : Type) := List (List T)
abbrev RawOrigin := StageCode × Rows ℤ
abbrev Output := Candidate × Rows ℕ

def tab {T : Type*} (n : ℕ) (f : ℕ → T) := (List.range n).map f
def allN (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
def anyN (n : ℕ) (f : ℕ → Bool) := (List.range n).any f
def sumN {T : Type*} [AddCommMonoid T] (n : ℕ) (f : ℕ → T) := (tab n f).sum
def atRow {T : Type*} [Zero T] (m : List (List T)) (i j : ℕ) := (m.getD i []).getD j 0
def repr {T : Type*} {r c : ℕ} (m : Matrix (Fin r) (Fin c) T) := List.ofFn (fun i => List.ofFn (m i))
def encodeOrigin {s : StageCode} (o : Origin s) : RawOrigin := (o.stage,repr o.matrix)
def encodeFound {s : StageCode} (f : Found s) : Output := (f.candidate,repr f.matrix)

theorem tab_eq {T : Type*} (n : ℕ) (f : ℕ → T) :
    tab n f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n <;> simp [tab, h, List.getElem_range]
theorem sumN_eq {T : Type*} [AddCommMonoid T] (n : ℕ) (f : ℕ → T) :
    sumN n f = ∑ i : Fin n, f i := by rw [sumN,tab_eq,List.sum_ofFn]
theorem allN_iff (n : ℕ) (f : ℕ → Bool) :
    allN n f = true ↔ ∀ i : Fin n, f i = true := by
  simp only [allN,List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h _ i.isLt,fun h j hj => h ⟨j,hj⟩⟩
theorem anyN_iff (n : ℕ) (f : ℕ → Bool) :
    anyN n f = true ↔ ∃ i : Fin n, f i = true := by
  simp only [anyN,List.any_eq_true,List.mem_range]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩
@[simp] theorem atRow_repr {T : Type*} [Zero T] {r c : ℕ} (m : Matrix (Fin r) (Fin c) T)
    (i : Fin r) (j : Fin c) : atRow (repr m) i.val j.val = m i j := by
  simp [atRow,repr,List.getD_eq_getElem?_getD,i.isLt,j.isLt]

def tuples {T : Type*} (a : List T) : ℕ → List (List T)
  | 0 => [[]]
  | n+1 => a.flatMap fun x => (tuples a n).map (List.cons x)
theorem tuples_vectors {A B : Type*} (f : A → B) (a : List A) (n : ℕ) :
    (vectors a n).map (fun v => List.ofFn (fun i => f (v i))) = tuples (a.map f) n := by
  induction n with
  | zero => simp [vectors,tuples]
  | succ n ih =>
    simp only [vectors,tuples,List.map_flatMap,List.flatMap_map,List.map_map]
    apply List.flatMap_congr
    intro x _
    rw [← ih,List.map_map]
    apply List.map_congr_left
    intro v _
    exact List.ofFn_succ

def enumerateRows (bound rows cols : ℕ) : List (Rows ℕ) :=
  tuples (tuples (List.range bound) cols) rows
theorem enumerateRows_eq (b r c : ℕ) :
    (matrices b r c).map repr = enumerateRows b r c := by
  have h : (List.finRange b).map Fin.val = List.range b := by
    rw [← List.ofFn_id, List.map_ofFn]
    simpa [tab] using (tab_eq b id).symm
  unfold matrices enumerateRows
  rw [List.map_map]
  change (vectors (vectors (List.finRange b) c) r).map
    (fun v => List.ofFn (fun i => List.ofFn (fun j => (v i j).val))) = _
  rw [tuples_vectors (fun v : Fin c → Fin b => List.ofFn (fun j => (v j).val)),tuples_vectors,h]

structure Ops where
  zero : ℕ
  unit : ℕ
  add : ℕ → ℕ → ℕ
  neg : ℕ → ℕ
  trace : ℕ → ℚ
  eqv : ℕ → ℕ → Bool

def scale (o : Ops) (x : ℕ) : ℕ → ℕ
  | 0 => o.zero
  | n+1 => o.add (scale o x n) x

def lin (o : Ops) : StageCode → (ℕ → ℕ) → ℕ
  | [], _ => o.zero
  | x::xs, f => o.add (scale o x.2 (f 0)) (lin o xs (fun j => f (j+1)))

def coord (s : StageCode) (i : ℕ) := s.getD i (0,0)
def stage (o : Ops) (s : StageCode) :=
  allN s.length (fun j => decide (0 < (coord s j).1 ∧ 0 < o.trace (coord s j).2)) &&
  o.eqv (lin o s fun j => (coord s j).1) o.unit

def cover (o : Ops) (s : StageCode) (rs : Request) (cs : Coeff) :=
  allN rs.length fun i =>
    let q := rs.getD i (false,0)
    (!q.1 || allN s.length (fun j => decide ((coeff cs i j).2 = 0))) &&
    o.eqv (o.add (lin o s (fun j => (coeff cs i j).1))
      (o.neg (lin o s (fun j => (coeff cs i j).2)))) q.2

def matrixOK (o : Ops) (s t : StageCode) (m : Rows ℕ) :=
  allN t.length (fun j => decide (sumN s.length (fun i => atRow m j i * (coord s i).1) = (coord t j).1)) &&
  allN s.length (fun i => decide (sumN t.length (fun j => o.trace (coord t j).2 * ((atRow m j i : ℕ) : ℚ)) =
    o.trace (coord s i).2)) &&
  allN s.length (fun i => anyN t.length fun j => decide (0 < atRow m j i))

def ambient (o : Ops) (s t : StageCode) (m : Rows ℕ) :=
  allN s.length fun i => o.eqv (lin o t (fun j => atRow m j i)) (coord s i).2

def pushRows (s t : StageCode) (m : Rows ℕ) (a : RawOrigin) : RawOrigin :=
  (a.1, tab t.length fun j => tab a.1.length fun k =>
    sumN s.length (fun i => ((atRow m j i : ℕ) : ℤ) * atRow a.2 i k))

def relation (o : Ops) (s : StageCode) (v : List ℤ) := o.add
  (lin o s (fun j => (v.getD j 0).toNat))
  (o.neg (lin o s (fun j => (-(v.getD j 0)).toNat)))

def queue (o : Ops) (s t : StageCode) (os : List RawOrigin) (d : ℕ) (m : Rows ℕ) :=
  os.all fun a => allN d fun z =>
    let v := Denumerable.ofNat (List ℤ) z
    let b := pushRows s t m a
    !(o.eqv (relation o a.1 v) o.zero) || allN t.length (fun j =>
      decide (sumN a.1.length (fun k => atRow b.2 j k * v.getD k 0) = 0))

def check (o : Ops) (s : StageCode) (os : List RawOrigin) (d : ℕ) (rs : Request) (c : Candidate) :
    Option Output :=
  if stage o s && stage o c.1 && cover o c.1 rs c.2 then
    ((enumerateRows (sumN c.1.length (fun j => (coord c.1 j).1) + 1) c.1.length s.length).find?
      (fun m => matrixOK o s c.1 m && (ambient o s c.1 m && queue o s c.1 os d m))).map
      (fun m => (c,m))
  else none

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] [DecidableEq α]
def actualOps (p : ℕ → ℕ) : Ops :=
  ⟨zeroCode α,unitCode α,addCode α,negCode α,traceCode α,eqCode α p⟩
@[simp] theorem coord_fin (s : StageCode) (i : Fin s.length) :
    coord s i.val = s.get i := by simp [coord,List.getD_eq_getElem?_getD,i.isLt]
theorem scale_actual (p : ℕ → ℕ) (x n : ℕ) :
    scale (actualOps α p) x n = scaleCode α x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun k => addCode α k x) ih

theorem lin_actual (p : ℕ → ℕ) (s : StageCode) (f : ℕ → ℕ) :
    lin (actualOps α p) s f = sumCodes α (names s) (fun j => f j) := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih =>
    change addCode α (scale (actualOps α p) x.2 (f 0)) (lin _ s _) = addCode α _ _
    rw [scale_actual,ih]
    rfl

theorem stage_iff (p : ℕ → ℕ) (s : StageCode) :
    stage (actualOps α p) s = true ↔ stageTest α p s := by
  simp only [stage,Bool.and_eq_true,allN_iff,decide_eq_true_eq,lin_actual,coord_fin]
  rfl

theorem cover_iff (p : ℕ → ℕ) (s : StageCode) (rs : Request) (cs : Coeff) :
    cover (actualOps α p) s rs cs = true ↔ coversTest α p s rs cs := by
  simp only [cover,allN_iff,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,lin_actual,List.getD_eq_getElem?_getD]
  unfold coversTest coversCode
  apply forall_congr'
  intro i
  simp only [List.getElem?_eq_getElem i.isLt,Option.getD_some]
  cases (rs[i.val]).1 <;> simp [actualOps]

theorem matrix_iff (p : ℕ → ℕ) (s t : StageCode) (m : Mult t.length s.length) :
    matrixOK (actualOps α p) s t (repr m) = true ↔ Valid (linkProblem α s t) m := by
  simp only [matrixOK,Bool.and_eq_true,allN_iff,anyN_iff,decide_eq_true_eq,sumN_eq,
    coord_fin,atRow_repr]
  constructor
  · rintro ⟨⟨hd,hw⟩,hi⟩
    refine ⟨funext hd,funext ?_,funext (fun i => i.elim0),hi⟩
    intro i
    exact hw i
  · rintro ⟨hd,hw,_,hi⟩
    exact ⟨⟨congrFun hd,congrFun hw⟩,hi⟩

theorem ambient_eq (p : ℕ → ℕ) (s t : StageCode) (m : Mult t.length s.length) :
    ambient (actualOps α p) s t (repr m) = ambientGood α p (names s) (names t) m := by
  apply Bool.eq_iff_iff.mpr
  simp only [ambient,allN_iff,lin_actual,coord_fin,atRow_repr,ambientGood,decide_eq_true_eq]
  rfl

theorem pushRows_actual {s t : StageCode} (m : Mult t.length s.length) (a : Origin s) :
    pushRows s t (repr m) (encodeOrigin a) = encodeOrigin (push m a) := by
  refine Prod.ext ?_ ?_
  · rfl
  dsimp only [pushRows,encodeOrigin,push,repr]
  rw [tab_eq]
  congr 1
  funext j
  rw [tab_eq]
  congr 1
  funext k
  rw [sumN_eq,Matrix.mul_apply]
  change (∑ i : Fin s.length, ((atRow (repr m) j.val i.val : ℕ) : ℤ) * atRow (repr a.matrix) i.val k.val) = _
  simp only [atRow_repr]
  rfl

theorem queue_eq (p : ℕ → ℕ) {s t : StageCode} (m : Mult t.length s.length)
    (os : List (Origin s)) (d : ℕ) :
    queue (actualOps α p) s t (os.map encodeOrigin) d (repr m) =
    queueCheck α p allVectors os d m := by
  apply Bool.eq_iff_iff.mpr
  simp only [queue,queueCheck,List.all_map,List.all_eq_true,Function.comp_apply]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  change ((List.range d).all _) = true ↔ _
  rw [List.all_eq_true]
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _
  rw [pushRows_actual]
  simp only [Bool.or_eq_true,Bool.not_eq_true',allN_iff,decide_eq_true_eq,sumN_eq]
  apply or_congr
  · simp only [zeroTest,isZero,relationCode,relation,encodeOrigin,lin_actual,allVectors]
    rfl
  · change (∀ i : Fin t.length, (∑ k : Fin a.stage.length, atRow (repr (push m a).matrix) i.val k.val * (Denumerable.ofNat (List ℤ) z).getD k.val 0) = 0) ↔ _
    have hh (i : Fin t.length) (k : Fin a.stage.length) :
        atRow (repr (push m a).matrix) i.val k.val = (push m a).matrix i k :=
      atRow_repr _ i k
    simp only [hh]
    exact ⟨fun h => funext h,congrFun⟩

theorem check_exact (p : ℕ → ℕ) (rq : Requests) {s : StageCode} {d : ℕ}
    (path : Path α p rq s d) (c : Candidate) :
    check (actualOps α p) s ((ledger α path).map encodeOrigin) (d+1) (batch rq (d+1)) c =
      (AFRelationQueue.tryCandidate α p rq allVectors path c).map encodeFound := by
  unfold check AFRelationQueue.tryCandidate
  simp only [Bool.and_eq_true,stage_iff,cover_iff,and_assoc]
  split
  · unfold searchWith
    have hb : sumN c.1.length (fun j => (coord c.1 j).1) + 1 = bound (linkProblem α s c.1) := by
      rw [sumN_eq]
      simp only [coord_fin]
      rfl
    rw [hb,← enumerateRows_eq,List.find?_map]
    simp only [Option.map_map]
    congr 1
    apply congrArg (fun f => (matrices (bound (linkProblem α s c.1)) c.1.length s.length).find? f)
    funext m
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Bool.and_eq_true,matrix_iff,good_iff,ambient_eq,queue_eq,extra]
  · rfl

def checkIndex (o : Ops) (s : StageCode) (os : List RawOrigin) (depth : ℕ)
    (rs : Request) (k : ℕ) : Option Output :=
  check o s os depth rs (Denumerable.ofNat Candidate k)

theorem checkIndex_exact (p : ℕ → ℕ) (rq : Requests) {s : StageCode} {n : ℕ}
    (path : Path α p rq s n) (k : ℕ) :
    checkIndex (actualOps α p) s ((ledger α path).map encodeOrigin) (n+1) (batch rq (n+1)) k =
      (AFRelationQueue.tryIndex α p rq allVectors path k).map encodeFound :=
  check_exact α p rq path _

#print axioms checkIndex_exact

end AFCandidateVerifier
