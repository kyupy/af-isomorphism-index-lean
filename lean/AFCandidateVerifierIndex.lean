import AFCandidateVerifierTrace
import Mathlib.Computability.Partrec

namespace AFCandidateVerifier
open AFStageExtension

theorem tuples_pr {T : Type*} [Primcodable T] : Primrec₂ (@tuples T) := by
  open Primrec in
  have hs : Primrec₂ (fun (a : List T) (nxs : ℕ × List (List T)) =>
      a.flatMap (fun x => nxs.2.map (List.cons x))) :=
    (list_flatMap fst (list_map (snd.comp (snd.comp fst))
      (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  exact (Primrec.nat_rec (Primrec.const [[]]) hs).of_eq (fun a n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [tuples,ih])

theorem enumerateRows_pr : Primrec (fun x : ℕ × ℕ × ℕ => enumerateRows x.1 x.2.1 x.2.2) :=
  tuples_pr.comp (tuples_pr.comp (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp Primrec.snd)

section
open Computable
variable {A T : Type*} [Primcodable A] [Primcodable T]

theorem ctab {n : A → ℕ} {f : A → ℕ → T} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => tab (n a) (f a)) := by
  refine (nat_rec hn (const ([] : List T)) (h := fun a t => t.2 ++ [f a t.1])
    ((list_concat.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂)).of_eq ?_
  intro a
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ih,tab,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem callN {n : A → ℕ} {f : A → ℕ → Bool} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => allN (n a) (f a)) := by
  refine (nat_rec hn (const true) (h := fun a t => t.2 && f a t.1)
    ((Primrec.and.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂)).of_eq ?_
  intro a
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih,allN,List.range_succ]

theorem canyN {n : A → ℕ} {f : A → ℕ → Bool} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => anyN (n a) (f a)) := by
  refine (nat_rec hn (const false) (h := fun a t => t.2 || f a t.1)
    ((Primrec.or.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂)).of_eq ?_
  intro a
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih,anyN,List.range_succ]

theorem csumN [AddCommMonoid T] (hadd : Computable₂ ((·+·) : T → T → T))
    {n : A → ℕ} {f : A → ℕ → T} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => sumN (n a) (f a)) := by
  refine (nat_rec hn (const (0 : T)) (h := fun a t => t.2 + f a t.1)
    ((hadd.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂)).of_eq ?_
  intro a
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih,sumN,tab,List.range_succ]

theorem cgetD (d : T) {l : A → List T} {i : A → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable (fun a => (l a).getD (i a) d) :=
  (option_getD (list_getElem?.comp hl hi) (const d)).of_eq
    (fun _ => List.getD_eq_getElem?_getD.symm)

theorem cfind {l : A → List T} {f : A → T → Bool} (hl : Computable l) (hf : Computable₂ f) :
    Computable (fun a => (l a).find? (f a)) := by
  have hm : Computable (fun a => tab (l a).length (fun i => ((l a)[i]?).map (f a))) :=
    ctab (list_length.comp hl) (option_map (list_getElem?.comp (hl.comp fst) snd)
      (hf.comp (fst.comp fst) snd).to₂).to₂
  have hindex : Primrec (fun xs : List (Option Bool) => xs.findIdx (fun x => decide (x = some true))) :=
    Primrec.list_findIdx Primrec.id (Primrec.eq.decide.comp Primrec.snd (Primrec.const (some true))).to₂
  refine (list_getElem?.comp hl (hindex.to_comp.comp hm)).of_eq ?_
  intro a
  have ht : tab (l a).length (fun i => ((l a)[i]?).map (f a)) =
      (l a).map (some ∘ f a) := by
    rw [tab_eq]
    simp only [List.getElem?_eq_getElem,Fin.isLt,Option.map_some]
    exact (List.map_ofFn (f := (l a).get) (g := some ∘ f a)).symm.trans (by simp)
  rw [ht]
  rw [List.findIdx_map,List.find?_eq_getElem?_findIdx]
  congr 2
  funext x
  simp [Function.comp]

end

section
open Primrec
theorem ofNatInt_pr : Primrec Int.ofNat :=
  Primrec.encode_iff.mp (show Primrec (fun n : ℕ => Encodable.encode (Int.ofNat n)) from nat_double)

theorem negSuccInt_pr : Primrec Int.negSucc :=
  Primrec.encode_iff.mp (show Primrec (fun n : ℕ => Encodable.encode (Int.negSucc n)) from nat_double_succ)

theorem signRep_pr : Primrec Equiv.intEquivNatSumNat.toFun :=
  Primrec.encode_iff.mp ((@Primrec.encode ℤ _).of_eq (fun z => by cases z <;> rfl))

theorem posInt_pr : Primrec Int.toNat :=
  (sumCasesOn signRep_pr (snd.to₂) (const 0).to₂).of_eq (fun z => by cases z <;> rfl)

theorem minusInt_pr : Primrec (fun z : ℤ => (-z).toNat) :=
  (sumCasesOn signRep_pr (const 0).to₂ (succ.comp snd).to₂).of_eq
    (fun z => by
      cases z with
      | ofNat n => change 0 = (-((n : ℕ) : ℤ)).toNat; omega
      | negSucc n => rfl)

theorem diffInt_pr : Primrec₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ)) :=
  (Primrec.ite (nat_le.comp snd fst) (ofNatInt_pr.comp (nat_sub.comp fst snd))
    (negSuccInt_pr.comp (pred.comp (nat_sub.comp snd fst)))).to₂.of_eq
    (fun a b => by dsimp; split <;> omega)

theorem int_add_pr : Primrec₂ ((·+·) : ℤ → ℤ → ℤ) :=
  (diffInt_pr.comp (nat_add.comp (posInt_pr.comp fst) (posInt_pr.comp snd))
    (nat_add.comp (minusInt_pr.comp fst) (minusInt_pr.comp snd))).to₂.of_eq
    (fun x y => by omega)

theorem int_mul_pr : Primrec₂ ((·*·) : ℤ → ℤ → ℤ) := by
  let pos (x : ℤ) := x.toNat
  let neg (x : ℤ) := (-x).toNat
  have h (x : ℤ) : (pos x : ℤ) - neg x = x := by dsimp [pos,neg]; omega
  refine (diffInt_pr.comp
    (nat_add.comp (nat_mul.comp (posInt_pr.comp fst) (posInt_pr.comp snd))
      (nat_mul.comp (minusInt_pr.comp fst) (minusInt_pr.comp snd)))
    (nat_add.comp (nat_mul.comp (posInt_pr.comp fst) (minusInt_pr.comp snd))
      (nat_mul.comp (minusInt_pr.comp fst) (posInt_pr.comp snd)))).to₂.of_eq ?_
  intro x y
  change (↑(pos x * pos y + neg x * neg y) : ℤ) - ↑(pos x * neg y + neg x * pos y) = x * y
  conv_rhs => rw [← h x,← h y]
  push_cast
  ring

end


section compil
open Computable
variable {A B : Type*} [Primcodable A] [Primcodable B]

/-- These are the only source-specific scalar operations needed by the integer/list verifier. -/
structure ScalarPrograms (o : A → Ops) : Prop where
  zero : Computable (fun a => (o a).zero)
  unit : Computable (fun a => (o a).unit)
  add : Computable (fun z : A × ℕ × ℕ => (o z.1).add z.2.1 z.2.2)
  neg : Computable (fun z : A × ℕ => (o z.1).neg z.2)
  positiveTrace : Computable (fun z : A × ℕ => decide (0 < (o z.1).trace z.2))
  eqv : Computable (fun z : A × ℕ × ℕ => (o z.1).eqv z.2.1 z.2.2)

variable {o : A → Ops}
theorem cadd (ho : ScalarPrograms o) {u : B → A} {f g : B → ℕ}
    (hu : Computable u) (hf : Computable f) (hg : Computable g) :
    Computable (fun b => (o (u b)).add (f b) (g b)) := ho.add.comp (hu.pair (hf.pair hg))

theorem cscale (ho : ScalarPrograms o) {u : B → A} {x n : B → ℕ}
    (hu : Computable u) (hx : Computable x) (hn : Computable n) :
    Computable (fun b => scale (o (u b)) (x b) (n b)) := by
  refine (nat_rec hn (ho.zero.comp hu) (h := fun b t => (o (u b)).add t.2 (x b))
    (cadd ho (hu.comp fst) (snd.comp snd) (hx.comp fst)).to₂).of_eq ?_
  intro b
  generalize n b = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [scale,ih]

theorem cfold {l : B → List ℕ} {init : B → ℕ} {op : B → ℕ × ℕ → ℕ}
    (hl : Computable l) (hi : Computable init) (hp : Computable₂ op) :
    Computable (fun b => (l b).foldl (fun h x => op b (h,x)) (init b)) := by
  refine (nat_rec (list_length.comp hl) hi
    (h := fun b t => op b (t.2,(l b).getD t.1 0))
    (hp.comp fst ((snd.comp snd).pair (cgetD 0 (hl.comp fst) (fst.comp snd)))).to₂).of_eq ?_
  intro b
  suffices ∀ k ≤ (l b).length, Nat.rec (init b) (fun i h => op b (h,(l b).getD i 0)) k =
      ((l b).take k).foldl (fun h x => op b (h,x)) (init b) by
    simpa only [List.take_length] using this (l b).length le_rfl
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h : k < (l b).length := hk
    dsimp only
    rw [ih (Nat.le_of_lt h),List.take_succ_eq_append_getElem h,List.foldl_append]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some,List.foldl_cons,List.foldl_nil]

theorem lin_fold (o : Ops) (s : StageCode) (f : ℕ → ℕ) :
    lin o s f =
    ((s.zipIdx).map fun t => scale o t.1.2 (f t.2)).foldr o.add o.zero := by
  suffices ∀ (k : ℕ) (t : StageCode), lin o t (fun j => f (k+j)) =
      ((t.zipIdx k).map fun z => scale o z.1.2 (f z.2)).foldr o.add o.zero by
    simpa using this 0 s
  intro k t
  induction t generalizing k with
  | nil => rfl
  | cons x t ih =>
    rw [lin,List.zipIdx_cons,List.map_cons,List.foldr_cons,← ih (k+1)]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem clin (ho : ScalarPrograms o) {u : B → A} {s : B → StageCode} {f : B → ℕ → ℕ}
    (hu : Computable u) (hs : Computable s) (hf : Computable₂ f) :
    Computable (fun b => lin (o (u b)) (s b) (f b)) := by
  let vals (b : B) := tab (s b).length (fun j => scale (o (u b)) (coord (s b) j).2 (f b j))
  have hv : Computable vals := ctab (list_length.comp hs) (cscale ho
    (hu.comp fst) (snd.comp (cgetD (0,0) (hs.comp fst) snd)) hf).to₂
  refine (cfold (list_reverse.comp hv) (ho.zero.comp hu)
    (cadd ho (hu.comp fst) (snd.comp snd) (fst.comp snd)).to₂).of_eq ?_
  intro b
  rw [List.foldl_reverse,lin_fold]
  congr 1
  unfold vals tab
  apply List.ext_getElem?
  intro i
  by_cases h : i < (s b).length <;> simp [h,coord,List.getD_eq_getElem?_getD]
end compil


section arithmeticPrograms
open Computable
attribute [local fun_prop] Computable
attribute [local fun_prop] Computable.id Computable.const Computable.comp Computable.pair
  Computable.fst Computable.snd Computable.list_length

variable {A B T : Type*} [Primcodable A] [Primcodable B] [Primcodable T]
local notation "C" => Computable

@[local fun_prop] theorem cNatAdd : C (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add.to_comp
@[local fun_prop] theorem cNatMul : C (fun p : ℕ × ℕ => p.1 * p.2) := Primrec.nat_mul.to_comp
@[local fun_prop] theorem cIntAdd : C (fun p : ℤ × ℤ => p.1 + p.2) := int_add_pr.to_comp
@[local fun_prop] theorem cIntMul : C (fun p : ℤ × ℤ => p.1 * p.2) := int_mul_pr.to_comp
@[local fun_prop] theorem cNatInt : C (fun x : ℕ => (x : ℤ)) := ofNatInt_pr.to_comp
@[local fun_prop] theorem cNegPart : C (fun x : ℤ => (-x).toNat) := minusInt_pr.to_comp
@[local fun_prop] theorem cPosPart : C Int.toNat := posInt_pr.to_comp
@[local fun_prop] theorem ccastLT : C (fun p : ℕ × ℕ => decide (p.1 < p.2)) := Primrec.nat_lt.decide.to_comp
@[local fun_prop] theorem cBoolAnd : C (fun p : Bool × Bool => p.1 && p.2) := Primrec.and.to_comp
@[local fun_prop] theorem cBoolOr : C (fun p : Bool × Bool => p.1 || p.2) := Primrec.or.to_comp
@[local fun_prop] theorem cBoolNot : C (fun p : Bool => !p) := Primrec.not.to_comp
theorem cAtRow [Zero T] {m : A → List (List T)} {i j : A → ℕ} (hm : C m) (hi : C i) (hj : C j) :
    C (fun a => atRow (m a) (i a) (j a)) := cgetD 0 (cgetD [] hm hi) hj
theorem cCoord {s : A → StageCode} {j : A → ℕ} (hs : C s) (hj : C j) :
    C (fun a => coord (s a) (j a)) := cgetD (0,0) hs hj
theorem cCoeff {cs : A → Coeff} {i j : A → ℕ} (hcs : C cs) (hi : C i) (hj : C j) :
    C (fun a => coeff (cs a) (i a) (j a)) := cgetD (0,0) (cgetD [] hcs hi) hj
attribute [local fun_prop] cAtRow cCoord cCoeff cgetD


variable {o : A → Ops}
theorem cNeg (ho : ScalarPrograms o) {u : B → A} {x : B → ℕ} (hu : C u) (hx : C x) :
    C (fun b => (o (u b)).neg (x b)) := ho.neg.comp (hu.pair hx)
theorem cEqv (ho : ScalarPrograms o) {u : B → A} {x y : B → ℕ} (hu : C u) (hx : C x) (hy : C y) :
    C (fun b => (o (u b)).eqv (x b) (y b)) := ho.eqv.comp (hu.pair (hx.pair hy))
theorem cTracePos (ho : ScalarPrograms o) {u : B → A} {x : B → ℕ} (hu : C u) (hx : C x) :
    C (fun b => decide (0 < (o (u b)).trace (x b))) := by
  have h := ho.positiveTrace.comp (hu.pair hx)
  exact h
theorem cZero (ho : ScalarPrograms o) {u : B → A} (hu : C u) :
    C (fun b => (o (u b)).zero) := ho.zero.comp hu
theorem cUnit (ho : ScalarPrograms o) {u : B → A} (hu : C u) :
    C (fun b => (o (u b)).unit) := ho.unit.comp hu
theorem cEq [DecidableEq T] {l r : B → T} (hl : C l) (hr : C r) :
    C (fun b => decide (l b = r b)) := by
  exact (Primrec.eq (α := T)).decide.to_comp.comp hl hr

theorem cStage (ho : ScalarPrograms o) {u : B → A} {s : B → StageCode} (hu : C u) (hs : C s) :
    C (fun b => stage (o (u b)) (s b)) := by
  unfold stage
  apply Primrec.and.to_comp.comp
  · apply callN (list_length.comp hs)
    unfold Computable₂
    dsimp only
    simp only [Bool.decide_and]
    apply Primrec.and.to_comp.comp
    · exact Primrec.nat_lt.decide.to_comp.comp (const 0) (by fun_prop)
    · apply cTracePos ho <;> fun_prop
  · apply cEqv ho hu _ (cUnit ho hu)
    apply clin ho hu hs
    unfold Computable₂
    dsimp only
    fun_prop

theorem cCover (ho : ScalarPrograms o) {u : B → A} {s : B → StageCode}
    {rs : B → Request} {cs : B → Coeff} (hu : C u) (hs : C s) (hr : C rs) (hc : C cs) :
    C (fun b => cover (o (u b)) (s b) (rs b) (cs b)) := by
  unfold cover
  apply callN (list_length.comp hr)
  unfold Computable₂
  dsimp only
  apply Primrec.and.to_comp.comp
  · apply Primrec.or.to_comp.comp
    · fun_prop
    · apply callN (list_length.comp (hs.comp fst))
      unfold Computable₂
      dsimp only
      apply cEq <;> fun_prop
  · apply cEqv ho (hu.comp fst) _ (by fun_prop)
    apply cadd ho (hu.comp fst)
    · apply clin ho (hu.comp fst) (hs.comp fst)
      unfold Computable₂
      dsimp only
      fun_prop
    · apply cNeg ho (hu.comp fst)
      apply clin ho (hu.comp fst) (hs.comp fst)
      unfold Computable₂
      dsimp only
      fun_prop

theorem cArithmetic {s t : B → StageCode} {m : B → Rows ℕ} (hs : C s) (ht : C t) (hm : C m) :
    C (fun b => arithmetic (s b) (t b) (m b)) := by
  unfold arithmetic
  apply Primrec.and.to_comp.comp
  · apply callN (list_length.comp ht)
    unfold Computable₂
    dsimp only
    apply cEq _ (by fun_prop)
    apply csumN Primrec.nat_add.to_comp (list_length.comp (hs.comp fst))
    unfold Computable₂
    dsimp only
    fun_prop
  · apply callN (list_length.comp hs)
    unfold Computable₂
    dsimp only
    apply canyN (list_length.comp (ht.comp fst))
    unfold Computable₂
    dsimp only
    exact Primrec.nat_lt.decide.to_comp.comp (const 0) (by fun_prop)

theorem cAmbient (ho : ScalarPrograms o) {u : B → A} {s t : B → StageCode} {m : B → Rows ℕ}
    (hu : C u) (hs : C s) (ht : C t) (hm : C m) :
    C (fun b => ambient (o (u b)) (s b) (t b) (m b)) := by
  unfold ambient
  apply callN (list_length.comp hs)
  unfold Computable₂
  dsimp only
  apply cEqv ho (hu.comp fst) _ (by fun_prop)
  apply clin ho (hu.comp fst) (ht.comp fst)
  unfold Computable₂
  dsimp only
  fun_prop

theorem cPush {s t : B → StageCode} {m : B → Rows ℕ} {a : B → RawOrigin}
    (hs : C s) (ht : C t) (hm : C m) (ha : C a) :
    C (fun b => pushRows (s b) (t b) (m b) (a b)) := by
  unfold pushRows
  apply Computable.pair (by fun_prop)
  apply ctab (list_length.comp ht)
  unfold Computable₂
  dsimp only
  apply ctab (list_length.comp (fst.comp (ha.comp fst)))
  unfold Computable₂
  dsimp only
  apply csumN int_add_pr.to_comp (list_length.comp (hs.comp (fst.comp fst)))
  unfold Computable₂
  dsimp only
  fun_prop

theorem cRelation (ho : ScalarPrograms o) {u : B → A} {s : B → StageCode} {v : B → List ℤ}
    (hu : C u) (hs : C s) (hv : C v) :
    C (fun b => relation (o (u b)) (s b) (v b)) := by
  unfold relation
  apply cadd ho hu
  · apply clin ho hu hs
    unfold Computable₂
    dsimp only
    fun_prop
  · apply cNeg ho hu
    apply clin ho hu hs
    unfold Computable₂
    dsimp only
    apply minusInt_pr.to_comp.comp
    fun_prop


theorem cAllList (defaultVal : T) {l : B → List T} {p : B → T → Bool}
    (hl : C l) (hp : Computable₂ p) : C (fun b => (l b).all (p b)) := by
  refine (callN (list_length.comp hl) (hp.comp fst (cgetD defaultVal (hl.comp fst) snd)).to₂).of_eq ?_
  intro b
  apply Bool.eq_iff_iff.mpr
  rw [allN_iff,List.all_eq_true]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,Fin.isLt,Option.getD_some]
  exact ⟨fun h x hx => by obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx; exact he ▸ h ⟨i,hi⟩,
    fun h i => h _ (List.getElem_mem _)⟩

@[local fun_prop] theorem cAllVec : C (Denumerable.ofNat (List ℤ)) := (Primrec.ofNat _).to_comp

theorem cQueue (ho : ScalarPrograms o) {u : B → A} {s t : B → StageCode} {os : B → List RawOrigin}
    {d : B → ℕ} {m : B → Rows ℕ}
    (hu : C u) (hs : C s) (ht : C t) (ho' : C os) (hd : C d) (hm : C m) :
    C (fun b => queue (o (u b)) (s b) (t b) (os b) (d b) (m b)) := by
  unfold queue
  apply cAllList ([],[]) ho'
  unfold Computable₂
  dsimp only
  apply callN (hd.comp fst)
  unfold Computable₂
  dsimp only
  apply Primrec.or.to_comp.comp
  · apply Primrec.not.to_comp.comp
    apply cEqv ho (by fun_prop) _ (cZero ho (by fun_prop))
    apply cRelation ho <;> fun_prop
  · apply callN (list_length.comp (ht.comp (fst.comp fst)))
    unfold Computable₂
    dsimp only
    apply cEq _ (const 0)
    apply csumN int_add_pr.to_comp (by fun_prop)
    unfold Computable₂
    dsimp only
    apply int_mul_pr.to_comp.comp
    · apply cAtRow _ (by fun_prop) (by fun_prop)
      apply Computable.snd.comp
      apply cPush <;> fun_prop
    · fun_prop

theorem cFinite (ho : ScalarPrograms o) {u : B → A} {s : B → StageCode} {os : B → List RawOrigin}
    {d : B → ℕ} {rs : B → Request} {c : B → Candidate} (hu : C u) (hs : C s) (ho' : C os)
    (hd : C d) (hr : C rs) (hc : C c) :
    C (fun b => finiteCheck (o (u b)) (s b) (os b) (d b) (rs b) (c b)) := by
  let ok (b : B) := stage (o (u b)) (s b) && stage (o (u b)) (c b).1 &&
      cover (o (u b)) (c b).1 (rs b) (c b).2
  have hg : C ok := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (cStage ho hu hs) (cStage ho hu (fst.comp hc))) (cCover ho hu (fst.comp hc) hr (snd.comp hc))
  let en (b : B) := enumerateRows (sumN (c b).1.length (fun j => (coord (c b).1 j).1) + 1)
      (c b).1.length (s b).length
  have he : C en := by
    apply enumerateRows_pr.to_comp.comp (g := fun b => (sumN (c b).1.length (fun j => (coord (c b).1 j).1) + 1,(c b).1.length,(s b).length))
    apply Computable.pair _ (by fun_prop)
    apply Primrec.nat_add.to_comp.comp _ (const 1)
    apply csumN Primrec.nat_add.to_comp (by fun_prop)
    unfold Computable₂
    dsimp only
    fun_prop
  let gate (b : B) (m : Rows ℕ) := arithmetic (s b) (c b).1 m &&
    (ambient (o (u b)) (s b) (c b).1 m && queue (o (u b)) (s b) (c b).1 (os b) (d b) m)
  have hp : Computable₂ gate := by
    unfold Computable₂ gate
    apply Primrec.and.to_comp.comp
    · apply cArithmetic <;> fun_prop
    · apply Primrec.and.to_comp.comp
      · apply cAmbient ho <;> fun_prop
      · apply cQueue ho <;> fun_prop
  have hh := option_map (cfind he hp) ((hc.comp fst).pair snd).to₂
  exact (Computable.cond hg hh (const none)).of_eq (fun b => by
    unfold finiteCheck
    change (cond (ok b) _ _) = (if ok b then _ else _)
    cases ok b <;> rfl)

abbrev Input := StageCode × List RawOrigin × ℕ × Request × ℕ

/-- A single machine for finite candidate verification; the source operations
are assumed uniformly computable in the source parameter. -/
theorem finiteIndex_computable (ho : ScalarPrograms o) :
    C (fun x : A × Input =>
      finiteCheck (o x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        (Denumerable.ofNat Candidate x.2.2.2.2.2)) := by
  apply cFinite ho <;> first | fun_prop | exact (Primrec.ofNat Candidate).to_comp.comp (by fun_prop)

#print axioms finiteIndex_computable

end arithmeticPrograms

end AFCandidateVerifier
