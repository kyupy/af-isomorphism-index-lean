import AFCandidateVerifierIndex
import AFSchedulerSearchIndex
import BasisAvailability

namespace AFCandidatePrefix
open AFCandidateVerifier AFStageExtension AFStageScheduler AFRelationQueue AFEffectiveScaled
open AFSchedulerSearch

abbrev Prefix := StageCode × List RawOrigin
abbrev Layout := (List ℕ × List ℕ) × Rows ℕ

def start (o : Ops) : Prefix :=
  let s : StageCode := [(1,o.unit)]
  (s,[(s,[[1]])])

def origin (s : StageCode) : RawOrigin :=
  (s,tab s.length (fun i => tab s.length (fun j => if i=j then (1 : ℤ) else 0)))

def extend (v : Prefix) (f : Output) : Prefix :=
  (f.1.1,origin f.1.1 :: v.2.map (pushRows v.1 f.1.1 f.2))

def requests (o : Ops) (depth : ℕ) : Request :=
  tab depth (fun j => (o.eqv o.zero j || decide (0 < o.trace j),j))

def probe (o : Ops) (n : ℕ) (v : Prefix) (k : ℕ) : Option Output :=
  finiteCheck o v.1 v.2 (n+1) (requests o (n+1)) (Denumerable.ofNat Candidate k)

def advance (o : Ops) (n : ℕ) (v : Prefix) : Part Prefix :=
  (leastResult (probe o n v)).map (extend v)

def runPrefix (o : Ops) : ℕ → Part Prefix
  | 0 => Part.some (start o)
  | n+1 => (runPrefix o n).bind (advance o n)

def layout (v : Prefix) (f : Output) : Layout :=
  ((v.1.map Prod.fst,f.1.1.map Prod.fst),f.2)

def evalTry (o : Ops) (n k : ℕ) : Part (Option Layout) :=
  (runPrefix o n).map fun v => (probe o n v k).map (layout v)

variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] [DecidableEq α]
variable (p : ℕ → ℕ)

abbrev req := AFSchedulerLimit.allRequests α p
abbrev actual (n : ℕ) :=
  AFRelationQueue.run α (AFBasisAvailability.canonical_available α p)
    (AFPureRefinement.initial α p (req α p)) n

def projected (n : ℕ) : Prefix :=
  ((actual α p n).stage,(ledger α (actual α p n).path).map encodeOrigin)

theorem actual_done (n : ℕ) : (actual α p n).done = n := by
  rw [actual,run_done]
  exact Nat.zero_add n

theorem requests_actual (d : ℕ) :
    requests (actualOps α p) d = batch (req α p) d := by
  unfold requests batch tab
  apply List.map_congr_left
  intro j _
  change (eqCode α p (zeroCode α) j || decide (0 < traceCode α j),j) =
    (eqCode α p (zeroCode α) j || decide (traceCode α (zeroCode α) < traceCode α j),j)
  have hz : traceCode α (zeroCode α) = 0 := by
    rw [trace_correct α p, zero_correct, map_zero]
  rw [hz]

theorem identity_origin (s : StageCode) : origin s = encodeOrigin (identityOrigin s) := by
  refine Prod.ext rfl ?_
  dsimp only [origin,encodeOrigin,identityOrigin,AFCandidateVerifier.repr]
  rw [tab_eq]
  congr 1
  funext i
  rw [tab_eq]
  congr 1
  funext j
  simp [Matrix.one_apply,Fin.ext_iff]

theorem probe_exact (n k : ℕ) :
    probe (actualOps α p) n (projected α p n) k =
    (AFRelationQueue.tryIndex α p (req α p) allVectors (actual α p n).path k).map encodeFound := by
  unfold probe
  rw [finiteCheck_eq,requests_actual]
  have h := checkIndex_exact α p (req α p) (actual α p n).path k
  simpa only [actual_done,projected,checkIndex] using h

theorem selected_extend (n : ℕ) :
    extend (projected α p n)
      (encodeFound (selected α (AFBasisAvailability.canonical_available α p) (actual α p n)).val) =
    projected α p (n+1) := by
  generalize hf : (selected α (AFBasisAvailability.canonical_available α p) (actual α p n)) = f
  have h : projected α p (n+1) = (f.val.candidate.1,
      (identityOrigin f.val.candidate.1 :: (ledger α (actual α p n).path).map (push f.val.matrix)).map encodeOrigin) := by
    unfold projected
    change ((selected α _ (actual α p n)).val.candidate.1,
      (identityOrigin _ :: (ledger α (actual α p n).path).map (push (selected α _ (actual α p n)).val.matrix)).map encodeOrigin) = _
    rw [hf]
  rw [h]
  unfold extend projected encodeFound
  simp only [List.map_cons,List.map_map,identity_origin]
  congr 2
  apply List.map_congr_left
  intro a _
  exact pushRows_actual f.val.matrix a

theorem prefix_exact (n : ℕ) : runPrefix (actualOps α p) n = Part.some (projected α p n) := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    rw [runPrefix,ih,Part.bind_some]
    unfold advance
    rw [funext (probe_exact α p n)]
    have hit := AFBasisAvailability.search_has_witness α p (actual α p n).path
    rw [leastResult_mapped_hit _ _ hit,Part.map_some]
    exact congrArg Part.some (selected_extend α p n)

def actualTry (n k : ℕ) : Option Layout :=
  (AFRelationQueue.tryIndex α p (req α p) allVectors (actual α p n).path k).map fun f =>
    ((List.ofFn (dims (actual α p n).stage),List.ofFn (dims f.candidate.1)),AFCandidateVerifier.repr f.matrix)

theorem evalTry_exact (n k : ℕ) : evalTry (actualOps α p) n k = Part.some (actualTry α p n k) := by
  rw [evalTry,prefix_exact,Part.map_some,probe_exact,Option.map_map]
  apply congrArg Part.some
  unfold actualTry
  congr 1
  funext f
  have hd (s : StageCode) : s.map Prod.fst = List.ofFn (dims s) := by
    change s.map Prod.fst = List.ofFn (Prod.fst ∘ s.get)
    rw [← List.map_ofFn]
    simp
  simp [Function.comp,layout,projected,encodeFound,hd]

#print axioms prefix_exact
#print axioms evalTry_exact

section machine
open Computable
variable {A B T U : Type*} [Primcodable A] [Primcodable B] [Primcodable T] [Primcodable U]
attribute [local fun_prop] Computable
attribute [local fun_prop] Computable.id Computable.const Computable.comp Computable.pair
  Computable.fst Computable.snd Computable.list_length AFCandidateVerifier.cgetD

theorem cmap (d : T) {l : B → List T} {f : B → T → U}
    (hl : Computable l) (hf : Computable₂ f) : Computable (fun b => (l b).map (f b)) := by
  refine (ctab (list_length.comp hl) (hf.comp fst (cgetD d (hl.comp fst) snd)).to₂).of_eq ?_
  intro b
  rw [tab_eq]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,Fin.isLt,Option.getD_some]
  exact (List.map_ofFn (f := (l b).get) (g := f b)).symm.trans (by simp)

theorem origin_c : Computable origin := by
  unfold origin
  apply Computable.pair Computable.id
  apply ctab list_length
  unfold Computable₂
  apply ctab (list_length.comp fst)
  unfold Computable₂
  have h : Computable (fun z : (StageCode × ℕ) × ℕ => cond (decide (z.1.2 = z.2)) (1 : ℤ) 0) :=
    Computable.cond (Primrec.eq.decide.to_comp.comp (snd.comp fst) snd)
      (const (1 : ℤ)) (const (0 : ℤ))
  exact h.of_eq (fun x => by by_cases he : x.1.2 = x.2 <;> simp [he])

theorem extend_c : Computable₂ extend := by
  unfold Computable₂ extend
  apply Computable.pair (by fun_prop)
  apply Computable.list_cons.comp (origin_c.comp (by fun_prop))
  apply cmap ([],[]) (by fun_prop)
  unfold Computable₂
  apply cPush <;> fun_prop

variable {o : A → Ops}
theorem start_c (ho : ScalarPrograms o) : Computable (fun a => start (o a)) := by
  let s (a : A) : StageCode := [(1,(o a).unit)]
  have hs : Computable s := list_cons.comp ((const 1).pair ho.unit) (const [])
  exact hs.pair (list_cons.comp (hs.pair (const [[1]])) (const []))

theorem requests_c (ho : ScalarPrograms o) {u : B → A} {d : B → ℕ}
    (hu : Computable u) (hd : Computable d) : Computable (fun b => requests (o (u b)) (d b)) := by
  unfold requests
  apply ctab hd
  unfold Computable₂
  apply Computable.pair _ snd
  apply Primrec.or.to_comp.comp
  · exact cEqv ho (hu.comp fst) (ho.zero.comp (hu.comp fst)) snd
  · exact cTracePos ho (hu.comp fst) snd

theorem probe_c (ho : ScalarPrograms o) {u : B → A} {n : B → ℕ} {v : B → Prefix} {k : B → ℕ}
    (hu : Computable u) (hn : Computable n) (hv : Computable v) (hk : Computable k) :
    Computable (fun b => probe (o (u b)) (n b) (v b) (k b)) := by
  have hd := Primrec.nat_add.to_comp.comp hn (const 1)
  exact cFinite ho hu (fst.comp hv) (snd.comp hv) hd (requests_c ho hu hd)
    ((Primrec.ofNat Candidate).to_comp.comp hk)

theorem advance_pr (ho : ScalarPrograms o) {u : B → A} {n : B → ℕ} {v : B → Prefix}
    (hu : Computable u) (hn : Computable n) (hv : Computable v) :
    Partrec (fun b => advance (o (u b)) (n b) (v b)) := by
  have h : Computable₂ (fun b k => probe (o (u b)) (n b) (v b) k) :=
    (probe_c ho (hu.comp fst) (hn.comp fst) (hv.comp fst) snd).to₂
  exact (leastResult_partrec h).map (extend_c.comp (hv.comp fst) snd).to₂

theorem prefix_pr (ho : ScalarPrograms o) :
    Partrec (fun z : A × ℕ => runPrefix (o z.1) z.2) := by
  have h := Partrec.nat_rec (f := fun z : A × ℕ => z.2)
    (g := fun z => Part.some (start (o z.1))) (h := fun z t => advance (o z.1) t.1 t.2)
    snd ((start_c ho).comp fst) ((advance_pr ho (fst.comp fst) (fst.comp snd) (snd.comp snd)).to₂)
  apply h.of_eq
  intro z
  generalize z.2 = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [runPrefix,ih]

theorem layout_c : Computable₂ layout := by
  unfold Computable₂ layout
  apply Computable.pair _ (by fun_prop)
  apply Computable.pair
  · apply cmap (0,0) (by fun_prop)
    unfold Computable₂
    fun_prop
  · apply cmap (0,0) (by fun_prop)
    unfold Computable₂
    fun_prop

theorem evalTry_pr (ho : ScalarPrograms o) :
    Partrec (fun z : A × ℕ × ℕ => evalTry (o z.1) z.2.1 z.2.2) := by
  have hp : Partrec (fun z : A × ℕ × ℕ => runPrefix (o z.1) z.2.1) := (prefix_pr ho).comp (Computable.fst.pair (fst.comp snd))
  apply hp.map
  unfold Computable₂
  apply option_map (probe_c ho (fst.comp fst) (fst.comp (snd.comp fst)) snd (snd.comp (snd.comp fst)))
  unfold Computable₂
  exact layout_c.comp (snd.comp fst) snd

/-- The last numerical step needs only a totality/agreement proof; for valid
families evalTry_exact discharges it at every stage and candidate. -/
theorem total_try_computable (ho : ScalarPrograms o) (f : A → ℕ → ℕ → Option Layout)
    (h : ∀ a n k, evalTry (o a) n k = Part.some (f a n k)) :
    Computable (fun z : A × ℕ × ℕ => f z.1 z.2.1 z.2.2) :=
  (evalTry_pr ho).of_eq_tot (fun z => (h z.1 z.2.1 z.2.2).symm ▸ Part.mem_some _)

theorem source_try_computable (S : A → Type*) [∀ a, Preorder (S a)] [∀ a, DecidableLT (S a)]
    [∀ a, Encodable (S a)] [∀ a, DecidableEq (S a)] (label : A → ℕ → ℕ)
    (ho : ScalarPrograms (fun a => actualOps (S a) (label a))) :
    Computable (fun z : A × ℕ × ℕ => actualTry (S z.1) (label z.1) z.2.1 z.2.2) :=
  total_try_computable ho _ (fun a => evalTry_exact (S a) (label a))

end machine

#print axioms source_try_computable
end AFCandidatePrefix
