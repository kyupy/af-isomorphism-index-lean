import AFHarrisonPlateauWitness
import AFHarrisonComputableLoops
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

/-! Actual computability of the finite witness checker; the arithmetic
presentation supplies only its ordinary Boolean domain and comparator. -/
namespace AFHarrisonPlateauWitness

set_option maxHeartbeats 1300000

open AFHarrisonQuery AFReserveJumpHierarchy

private theorem c1 {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp hf
private theorem c2 {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp hf

private theorem cSub {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem cSucc {α : Type*} [Primcodable α] {f : α → ℕ}
    (hf : Computable f) : Computable fun a => f a + 1 :=
  Computable.succ.comp hf

private theorem cLoc {α : Type*} [Primcodable α] {t i c u : α → ℕ}
    (ht : Computable t) (hi : Computable i) (hc : Computable c) (hu : Computable u) :
    Computable fun a => Nat.pair (t a) (Nat.pair (i a) (Nat.pair (c a) (u a))) :=
  (Primrec₂.to_comp Primrec₂.natPair).comp ht
    ((Primrec₂.to_comp Primrec₂.natPair).comp hi ((Primrec₂.to_comp Primrec₂.natPair).comp hc hu))

private theorem cRead {α : Type*} [Primcodable α] {s : α → List ℕ} {i : α → ℕ}
    {f : α → ℕ → Option Bool}
    (hs : Computable s) (hi : Computable i) (hf : Computable₂ f) :
    Computable fun a => (s a)[i a]?.bind (f a) :=
  Computable.option_bind (Computable.list_getElem?.comp hs hi) hf

private theorem cSome {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : Computable fun a => some (f a) :=
  Computable.option_some.comp hf

private theorem cAnd {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

private theorem cOr {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

private theorem cNot {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

private theorem cEq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a == g a :=
  Primrec.beq.to_comp.comp hf hg

private theorem cIf {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Bool} {g h : α → β} (hf : Computable f) (hg : Computable g)
    (hh : Computable h) : Computable fun a => if f a then g a else h a :=
  (Computable.cond hf hg hh).of_eq (fun a => by cases f a <;> rfl)

private theorem cClip {α : Type*} [Primcodable α] (P : OrderCode)
    (ha : Computable P.accepts) (hc : Computable₂ P.before)
    {b x u : α → ℕ} (hb : Computable b) (hx : Computable x) (hu : Computable u) :
    Computable fun a => inClip P (b a) (x a) (u a) :=
  cAnd (cAnd (ha.comp hu) (cNot (hc.comp hu hx))) (cNot (hc.comp hb hu))

private theorem cSlot {α : Type*} [Primcodable α] {s : α → List ℕ}
    (hs : Computable s) (j : ℕ) : Computable fun a => (s a).getD j 0 :=
  (Primrec₂.to_comp (Primrec.list_getD 0)).comp hs (Computable.const j)

-- Each column is computable on the same argument and a flat list of registers.
private abbrev Columns (A : Type*) := List (A × List ℕ → ℕ)

private def built {A : Type*} (p : A) (cs : Columns A)
    (finish : A → List ℕ → Bool) (r : List ℕ) : Query :=
  match cs with
  | [] => .stop (finish p r)
  | f :: fs => .read (f (p,r)) (fun x => built p fs finish (r ++ [x]))

private def runCols {A : Type*} (p : A) (s : List ℕ)
    (cs : Columns A) (r : Option (List ℕ)) : Option (List ℕ) :=
  cs.foldl (fun acc f => AFHarrisonComputableLoops.bindRead s acc (fun rs => f (p,rs))) r

private theorem runCols_none {A : Type*} (p : A) (s : List ℕ)
    (cs : Columns A) : runCols p s cs none = none := by
  induction cs with
  | nil => rfl
  | cons f fs ih => exact ih

private theorem built_run {A : Type*} (p : A) (s : List ℕ) (cs : Columns A)
    (finish : A → List ℕ → Bool) (r : List ℕ) :
    (built p cs finish r).runPrefix s = (runCols p s cs (some r)).map (finish p) := by
  induction cs generalizing r with
  | nil => rfl
  | cons f fs ih =>
    change s[f (p,r)]?.bind (fun x => (built p fs finish (r ++ [x])).runPrefix s) =
      (runCols p s fs (s[f (p,r)]?.map (fun x => r ++ [x]))).map (finish p)
    cases h : s[f (p,r)]? with
    | none => simp only [Option.bind_none, Option.map_none, runCols_none]
    | some x => exact ih (r ++ [x])

private theorem cCols {A : Type*} [Primcodable A] {s : A → List ℕ}
    (hs : Computable s) (cs : Columns A) (hf : ∀ f ∈ cs, Computable f)
    {r : A → Option (List ℕ)} (hr : Computable r) :
    Computable fun p => runCols p (s p) cs (r p) := by
  induction cs generalizing r with
  | nil => exact hr
  | cons f fs ih =>
    exact ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
      (AFHarrisonComputableLoops.computable_bindRead hs hr (hf f List.mem_cons_self).to₂)

private def columns {A : Type*} (i c u v : A → ℕ) : Columns A :=
  [fun p => Nat.pair 0 (Nat.pair (i p.1) (Nat.pair 0 0)),
   fun p => Nat.pair 0 (Nat.pair (i p.1 - 1) (Nat.pair 0 0)),
   fun _ => Nat.pair 1 (Nat.pair 0 (Nat.pair 0 0)),
   fun p => Nat.pair 0 (Nat.pair (p.2.getD 2 0) (Nat.pair 0 0)),
   fun p => Nat.pair 2 (Nat.pair (i p.1) (Nat.pair (c p.1) (u p.1))),
   fun p => Nat.pair 2 (Nat.pair (i p.1) (Nat.pair (c p.1) (v p.1))),
   fun p => Nat.pair 3 (Nat.pair (i p.1) (Nat.pair (c p.1) (u p.1))),
   fun p => Nat.pair 3 (Nat.pair (i p.1) (Nat.pair (c p.1) (p.2.getD 4 0))),
   fun p => Nat.pair 2 (Nat.pair (i p.1) (Nat.pair (c p.1) (p.2.getD 6 0))),
   fun p => Nat.pair 4 (Nat.pair (i p.1) (Nat.pair (c p.1) 0)),
   fun p => Nat.pair 5 (Nat.pair (i p.1) (Nat.pair (c p.1) (u p.1))),
   fun p => Nat.pair 5 (Nat.pair (i p.1) (Nat.pair (c p.1) (u p.1 + 1))),
   fun p => Nat.pair 6 (Nat.pair (i p.1) (Nat.pair (c p.1) 0)),
   fun p => Nat.pair 7 (Nat.pair (i p.1) (Nat.pair (c p.1) (u p.1))),
   fun p => Nat.pair 7 (Nat.pair (i p.1) (Nat.pair (c p.1) (v p.1)))]

private theorem cColumns {A : Type*} [Primcodable A] {i c u v : A → ℕ}
    (hi : Computable i) (hc : Computable c) (hu : Computable u) (hv : Computable v) :
    ∀ f ∈ columns i c u v, Computable f := by
  intro f hf
  simp only [columns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cLoc (Computable.const 0) (hi.comp Computable.fst) (Computable.const 0) (Computable.const 0)
  · exact cLoc (Computable.const 0) (cSub (hi.comp Computable.fst) (Computable.const 1)) (Computable.const 0) (Computable.const 0)
  · exact cLoc (Computable.const 1) (Computable.const 0) (Computable.const 0) (Computable.const 0)
  · exact cLoc (Computable.const 0) (cSlot Computable.snd 2) (Computable.const 0) (Computable.const 0)
  · exact cLoc (Computable.const 2) (hi.comp Computable.fst) (hc.comp Computable.fst) (hu.comp Computable.fst)
  · exact cLoc (Computable.const 2) (hi.comp Computable.fst) (hc.comp Computable.fst) (hv.comp Computable.fst)
  · exact cLoc (Computable.const 3) (hi.comp Computable.fst) (hc.comp Computable.fst) (hu.comp Computable.fst)
  · exact cLoc (Computable.const 3) (hi.comp Computable.fst) (hc.comp Computable.fst) (cSlot Computable.snd 4)
  · exact cLoc (Computable.const 2) (hi.comp Computable.fst) (hc.comp Computable.fst) (cSlot Computable.snd 6)
  · exact cLoc (Computable.const 4) (hi.comp Computable.fst) (hc.comp Computable.fst) (Computable.const 0)
  · exact cLoc (Computable.const 5) (hi.comp Computable.fst) (hc.comp Computable.fst) (hu.comp Computable.fst)
  · exact cLoc (Computable.const 5) (hi.comp Computable.fst) (hc.comp Computable.fst) (cSucc (hu.comp Computable.fst))
  · exact cLoc (Computable.const 6) (hi.comp Computable.fst) (hc.comp Computable.fst) (Computable.const 0)
  · exact cLoc (Computable.const 7) (hi.comp Computable.fst) (hc.comp Computable.fst) (hu.comp Computable.fst)
  · exact cLoc (Computable.const 7) (hi.comp Computable.fst) (hc.comp Computable.fst) (hv.comp Computable.fst)

private def exitWord (P : OrderCode) (b e i c u v : ℕ) (r : List ℕ) : Bool :=
  let x := r.getD 0 0
  let previous := r.getD 1 0
  let chosen := r.getD 3 0
  let fu := r.getD 4 0
  let fv := r.getD 5 0
  let gu := r.getD 6 0
  let gfu := r.getD 7 0
  let fgu := r.getD 8 0
  let side := r.getD 9 0
  let du := r.getD 10 0
  let ds := r.getD 11 0
  let z := r.getD 12 0
  let ku := r.getD 13 0
  let kv := r.getD 14 0
  let a := if i = 0 then b else previous
  let A := inClip P b x
  let B := inClip P b c
  P.accepts b && P.accepts x && P.before x a && (chosen == e) &&
    (if P.accepts c && !P.before c x && P.before c a then
      (!A u || (B fu && (gfu == u))) &&
      (!B u || (A gu && (fgu == u))) &&
      (!(A u && A v) || (P.before fu fv == P.before u v))
    else if P.accepts c && P.before c x then
      if side == 0 then B du && B ds && P.before ds du
      else B z && (!A u || (B ku && P.before ku z)) &&
        (!(A u && A v) || ((P.before ku kv == P.before u v) && (!(ku == kv) || (u == v))))
    else true)

private theorem cExit {A : Type*} [Primcodable A] (P : OrderCode)
    (ha : Computable P.accepts) (hc : Computable₂ P.before) {b e i c u v : A → ℕ}
    {r : A → List ℕ} (h_b : Computable b) (h_e : Computable e) (h_i : Computable i)
    (h_c : Computable c) (h_u : Computable u) (h_v : Computable v) (hr : Computable r) :
    Computable fun a => exitWord P (b a) (e a) (i a) (c a) (u a) (v a) (r a) := by
  unfold exitWord
  have h_x : Computable (fun a : A => (r a).getD 0 0) :=
    cSlot hr 0
  have h_previous : Computable (fun a : A => (r a).getD 1 0) :=
    cSlot hr 1
  have h_chosen : Computable (fun a : A => (r a).getD 3 0) :=
    cSlot hr 3
  have h_fu : Computable (fun a : A => (r a).getD 4 0) :=
    cSlot hr 4
  have h_fv : Computable (fun a : A => (r a).getD 5 0) :=
    cSlot hr 5
  have h_gu : Computable (fun a : A => (r a).getD 6 0) :=
    cSlot hr 6
  have h_gfu : Computable (fun a : A => (r a).getD 7 0) :=
    cSlot hr 7
  have h_fgu : Computable (fun a : A => (r a).getD 8 0) :=
    cSlot hr 8
  have h_side : Computable (fun a : A => (r a).getD 9 0) :=
    cSlot hr 9
  have h_du : Computable (fun a : A => (r a).getD 10 0) :=
    cSlot hr 10
  have h_ds : Computable (fun a : A => (r a).getD 11 0) :=
    cSlot hr 11
  have h_z : Computable (fun a : A => (r a).getD 12 0) :=
    cSlot hr 12
  have h_ku : Computable (fun a : A => (r a).getD 13 0) :=
    cSlot hr 13
  have h_kv : Computable (fun a : A => (r a).getD 14 0) :=
    cSlot hr 14
  have hPrev : Computable (fun p : A =>
      if i p = 0 then b p else (r p).getD 1 0) :=
    (cIf (cEq h_i (Computable.const 0)) h_b h_previous).of_eq (fun p => by
      simp only [beq_iff_eq])
  have hAu := cClip P ha hc h_b h_x h_u
  have hAv := cClip P ha hc h_b h_x h_v
  have hBu := cClip P ha hc h_b h_c h_u
  have hBfu := cClip P ha hc h_b h_c h_fu
  have hAgu := cClip P ha hc h_b h_x h_gu
  have hBdu := cClip P ha hc h_b h_c h_du
  have hBds := cClip P ha hc h_b h_c h_ds
  have hBz := cClip P ha hc h_b h_c h_z
  have hBku := cClip P ha hc h_b h_c h_ku
  exact cAnd (cAnd (cAnd (cAnd (ha.comp h_b) (ha.comp h_x))
    (hc.comp h_x hPrev)) (cEq h_chosen h_e))
    (cIf (cAnd (cAnd (ha.comp h_c) (cNot (hc.comp h_c h_x))) (hc.comp h_c hPrev))
      (cAnd (cAnd (cOr (cNot hAu) (cAnd hBfu (cEq h_gfu h_u)))
        (cOr (cNot hBu) (cAnd hAgu (cEq h_fgu h_u))))
        (cOr (cNot (cAnd hAu hAv)) (cEq (hc.comp h_fu h_fv) (hc.comp h_u h_v))))
      (cIf (cAnd (ha.comp h_c) (hc.comp h_c h_x))
        (cIf (cEq h_side (Computable.const 0))
          (cAnd (cAnd hBdu hBds) (hc.comp h_ds h_du))
          (cAnd (cAnd hBz (cOr (cNot hAu) (cAnd hBku (hc.comp h_ku h_z))))
            (cOr (cNot (cAnd hAu hAv))
              (cAnd (cEq (hc.comp h_ku h_kv) (hc.comp h_u h_v))
                (cOr (cNot (cEq h_ku h_kv)) (cEq h_u h_v)))))) (Computable.const true)))


private theorem cTuple {A : Type*} [Primcodable A] (P : OrderCode)
    (ha : Computable P.accepts) (hc : Computable₂ P.before) {b e i c u v : A → ℕ}
    {s : A → List ℕ} (hb : Computable b) (he : Computable e) (hi : Computable i)
    (hc' : Computable c) (hu : Computable u) (hv : Computable v) (hs : Computable s) :
    Computable fun p => (scriptTuple P (b p) (e p) (i p) (c p) (u p) (v p)).runPrefix (s p) := by
  have hr := cCols hs (columns i c u v) (cColumns hi hc' hu hv) (Computable.const (some []))
  have hex : Computable₂ (fun (p : A) r => exitWord P (b p) (e p) (i p) (c p) (u p) (v p) r) :=
    (cExit P ha hc (hb.comp Computable.fst) (he.comp Computable.fst) (hi.comp Computable.fst)
      (hc'.comp Computable.fst) (hu.comp Computable.fst) (hv.comp Computable.fst) Computable.snd).to₂
  refine (Computable.option_map hr hex).of_eq ?_
  intro p
  exact (built_run p (s p) (columns i c u v)
    (fun a r => exitWord P (b a) (e a) (i a) (c a) (u a) (v a) r) []).symm

private theorem cScript {A : Type*} [Primcodable A] (P : OrderCode)
    (ha : Computable P.accepts) (hc : Computable₂ P.before) {b e q : A → ℕ} {s : A → List ℕ}
    (hb : Computable b) (he : Computable e) (hq : Computable q) (hs : Computable s) :
    Computable fun p => (script P (b p) (e p) (q p)).runPrefix (s p) := by
  have h1 := Computable.unpair.comp hq
  have h2 := Computable.unpair.comp (c2 h1)
  have h3 := Computable.unpair.comp (c2 h2)
  exact cTuple P ha hc hb he (c1 h1) (c1 h2) (c1 h3) (c2 h3) hs

private abbrev InnerArgs := (ℕ × List ℕ) × ℕ

theorem computable_verify (P : OrderCode) (ha : Computable P.accepts) (hc : Computable₂ P.before)
    (b : ℕ) : Computable₂ (verify P b) := by
  apply Computable₂.mk
  have hInner : Computable (fun p : InnerArgs =>
      (List.range p.2).all
        (fun q => !((script P b p.1.1 q).runPrefix (p.1.2.take p.2) == some false))) := by
    apply AFHarrisonComputableLoops.computable_range_all (c2 Computable.id)
    apply Computable₂.mk
    apply cNot
    apply AFHarrisonComputableLoops.computable_found_false
    have hCut : Computable (fun p : InnerArgs × ℕ => p.1.1.2.take p.1.2) :=
      Primrec.list_take.to_comp.comp (c2 Computable.fst) (c2 (c1 Computable.fst))
    exact cScript P ha hc (Computable.const b) (c1 (c1 Computable.fst)) Computable.snd hCut
  exact AFHarrisonComputableLoops.computable_range_all (cSucc (Computable.list_length.comp Computable.snd)) hInner.to₂

#print axioms computable_verify

end AFHarrisonPlateauWitness
