import AFScaledWordCode
import RecoveredUniformFamily

/-! Exact scalar/name adapter for a fixed index of the actual recovered
family. Ordinary effective operations use the original dependent Encodable
instances, including padded ordinal validity and descending tree words. -/
namespace AFActualScalarCodec

open AFRecoveredUniformFamily AFEffectivePadding AFEffectiveScaled
open Encodable
set_option linter.style.haveILetI false

@[instance_reducible] def pointPrim (P : OrderProgram) (h : Primrec P.accepts) : Primcodable (Point P) where
  toEncodable := inferInstance
  prim := Primrec.nat_iff.mp ((Primrec.cond h (Primrec.succ : Primrec Nat.succ)
    (Primrec.const 0)).of_eq (fun n => by
      change (bif P.accepts n then n+1 else 0) = encode (parsePoint P n)
      cases hn : P.accepts n <;> simp [parsePoint, hn]
      rfl))

@[instance_reducible] def unitPrim : Primcodable Unit :=
  inferInstanceAs (Primcodable PUnit)

@[instance_reducible] def lexPrim (α : Type*) [Primcodable α] : Primcodable (Lex α) :=
  Primcodable.ofEquiv α ofLex

theorem pairwise_primrec {α : Type*} [Primcodable α] {R : α → α → Prop}
    [DecidableRel R] (h : PrimrecRel R) : PrimrecPred (fun l : List α => l.Pairwise R) := by
  refine ⟨inferInstance, ?_⟩
  let C := α × List α × Bool
  have hh : Primrec (fun p : C => p.2.1.all (fun b => decide (R p.1 b))) :=
    Primrec.list_all (Primrec.fst.comp Primrec.snd)
      (h.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const true)
    ((Primrec.and.comp hh (Primrec.snd.comp Primrec.snd)).comp Primrec.snd).to₂).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((l.all fun b => decide (R a b)) &&
      (List.recOn l true (fun x xs z => (xs.all fun y => decide (R x y)) && z))) =
      decide ((a :: l).Pairwise R)
    rw [show (List.recOn l true (fun x xs z => (xs.all fun y => decide (R x y)) && z)) =
        decide (l.Pairwise R) from ih]
    apply Bool.eq_iff_iff.mpr
    simp [List.pairwise_cons]

theorem lexProd_lt {α β : Type*} [LT α] [LT β] [DecidableEq α]
    [DecidableLT α] [DecidableLT β] [Primcodable α] [Primcodable β]
    (ha : PrimrecRel ((· < ·) : α → α → Prop))
    (hb : PrimrecRel ((· < ·) : β → β → Prop)) :
    letI := lexPrim (α × β)
    PrimrecRel ((· < ·) : (α ×ₗ β) → (α ×ₗ β) → Prop) := by
  letI := lexPrim (α × β)
  classical
  refine ⟨fun _ => Classical.propDecidable _, ?_⟩
  let T := (α ×ₗ β) × (α ×ₗ β)
  have h₁ : Primrec (fun p : T => ofLex p.1) := Primrec.of_equiv.comp Primrec.fst
  have h₂ : Primrec (fun p : T => ofLex p.2) := Primrec.of_equiv.comp Primrec.snd
  have ha₁ := Primrec.fst.comp h₁
  have ha₂ := Primrec.fst.comp h₂
  have hb₁ := Primrec.snd.comp h₁
  have hb₂ := Primrec.snd.comp h₂
  refine (Primrec.or.comp (ha.decide.comp ha₁ ha₂)
    (Primrec.and.comp (Primrec.eq.decide.comp ha₁ ha₂) (hb.decide.comp hb₁ hb₂))).of_eq ?_
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [Prod.Lex.lt_iff]

theorem exp_lt_prim : letI := lexPrim (ℕ × ℕ); letI := lexPrim (ℕ × (ℕ ×ₗ ℕ))
    PrimrecRel ((· < ·) : Exp → Exp → Prop) := by
  letI := lexPrim (ℕ × ℕ)
  exact lexProd_lt Primrec.nat_lt (lexProd_lt Primrec.nat_lt Primrec.nat_lt)

@[instance_reducible] def ordinalPrim : Primcodable Code := by
  letI := lexPrim (ℕ × ℕ)
  letI := lexPrim (ℕ × (ℕ ×ₗ ℕ))
  letI := lexPrim (Exp × ℕ)
  have h₁ : Primrec (fun x : Term => (ofLex x).1) :=
    Primrec.fst.comp Primrec.of_equiv
  have h₂ : PrimrecRel (fun x y : Term => (ofLex y).1 < (ofLex x).1) :=
    exp_lt_prim.comp (h₁.comp Primrec.snd) (h₁.comp Primrec.fst)
  exact Primcodable.subtype (pairwise_primrec h₂)


private abbrev Acc (α : Type*) := List α × Option Bool

private def advance {α : Type*} [LT α] [DecidableLT α] [DecidableEq α]
    (p : Acc α × α) : Acc α :=
  Option.casesOn p.1.2
    (List.casesOn p.1.1 ([], some false) fun b t =>
      (t, if p.2 = b then none else some (decide (p.2 < b))))
    fun _ => p.1

private theorem advance_prim {α : Type*} [LT α] [DecidableLT α] [DecidableEq α] [Primcodable α]
    (h : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec (advance (α := α)) := by
  have ha : Primrec (fun p : (Acc α × α) × (α × List α) => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun p : (Acc α × α) × (α × List α) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : (Acc α × α) × (α × List α) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hd : Primrec (fun p : (Acc α × α) × (α × List α) =>
      (p.2.2, if p.1.2 = p.2.1 then none else some (decide (p.1.2 < p.2.1)))) :=
    Primrec.pair ht (Primrec.ite (Primrec.eq.comp ha hb) (Primrec.const none)
      (Primrec.option_some.comp (h.decide.comp ha hb)))
  have hn : Primrec (fun p : Acc α × α => List.casesOn (motive := fun _ => Acc α) p.1.1 ([], some false)
      fun b t => (t, if p.2 = b then none else some (decide (p.2 < b)))) :=
    Primrec.list_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const ([], some false)) hd.to₂
  exact Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) hn
    (Primrec.fst.comp Primrec.fst).to₂

private def foldLt {α : Type*} [LT α] [DecidableLT α] [DecidableEq α] (s t : List α) : Bool :=
  let a := s.foldl (fun a b => advance (a,b)) (t,none)
  a.2.getD (!a.1.isEmpty)

private theorem settled {α : Type*} [LT α] [DecidableLT α] [DecidableEq α]
    (s t : List α) (b : Bool) :
    s.foldl (fun a n => advance (a,n)) (t,some b) = (t,some b) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ih

private theorem foldLt_exact {α : Type*} [LT α] [DecidableLT α] [DecidableEq α]
    [Std.Irrefl ((· < ·) : α → α → Prop)] (s t : List α) :
    foldLt s t = true ↔ s < t := by
  induction s generalizing t with
  | nil => cases t <;> simp [foldLt]
  | cons a s ih =>
    cases t with
    | nil =>
      change (let z := s.foldl (fun a n => advance (a,n)) ([],some false)
        z.2.getD (!z.1.isEmpty)) = true ↔ a :: s < []
      rw [settled]
      simp
    | cons b t =>
      by_cases h : a = b
      · subst b
        simpa [foldLt, advance] using ih t
      · let z := s.foldl (fun a n => advance (a,n)) (t, if a = b then none else some (decide (a < b)))
        change z.2.getD (!z.1.isEmpty) = true ↔ a :: s < b :: t
        dsimp only [z]
        rw [ite_eq_right h, settled]
        simp [List.cons_lt_cons_iff,h]

theorem listLt_prim {α : Type*} [LT α] [DecidableLT α] [DecidableEq α]
    [Std.Irrefl ((· < ·) : α → α → Prop)] [Primcodable α]
    (h : PrimrecRel ((· < ·) : α → α → Prop)) :
    PrimrecRel ((· < ·) : List α → List α → Prop) := by
  have hf : Primrec (fun p : List α × List α =>
      p.1.foldl (fun a b => advance (a,b)) (p.2,none)) :=
    Primrec.list_foldl Primrec.fst (Primrec.pair Primrec.snd (Primrec.const none))
      ((advance_prim h).comp Primrec.snd).to₂
  have hi : Primrec (fun l : List α => !l.isEmpty) :=
    (Primrec.list_casesOn Primrec.id (Primrec.const false) (Primrec.const true).to₂).of_eq
      fun l => by cases l <;> rfl
  have hg : Primrec (fun p : List α × List α => foldLt p.1 p.2) :=
    Primrec.option_getD.comp (Primrec.snd.comp hf) (hi.comp (Primrec.fst.comp hf))
  exact hg.primrecPred.of_eq (fun _ => foldLt_exact ..)

theorem ordinal_lt_prim : letI := ordinalPrim
    PrimrecRel ((· < ·) : Code → Code → Prop) := by
  letI := lexPrim (ℕ × ℕ)
  letI := lexPrim (ℕ × (ℕ ×ₗ ℕ))
  letI := lexPrim (Exp × ℕ)
  letI := ordinalPrim
  have hf : PrimrecRel ((· < ·) : Term → Term → Prop) :=
    lexProd_lt exp_lt_prim Primrec.nat_lt
  have hl : PrimrecRel ((· < ·) : AFEffectivePadding.Raw → AFEffectivePadding.Raw → Prop) := by
    exact listLt_prim hf
  have hv : PrimrecPred AFEffectivePadding.Valid := by
    have h₁ : Primrec (fun x : Term => (ofLex x).1) := Primrec.fst.comp Primrec.of_equiv
    exact pairwise_primrec (exp_lt_prim.comp (h₁.comp Primrec.snd) (h₁.comp Primrec.fst))
  have hv' := @Primrec.subtype_val AFEffectivePadding.Raw _ AFEffectivePadding.Valid _ hv
  exact hl.comp (hv'.comp Primrec.fst) (hv'.comp Primrec.snd)

theorem lexSum_lt {α β : Type*} [LT α] [LT β]
    [DecidableLT α] [DecidableLT β] [Primcodable α] [Primcodable β]
    (ha : PrimrecRel ((· < ·) : α → α → Prop))
    (hb : PrimrecRel ((· < ·) : β → β → Prop)) :
    letI := lexPrim (α ⊕ β)
    PrimrecRel ((· < ·) : (α ⊕ₗ β) → (α ⊕ₗ β) → Prop) := by
  letI := lexPrim (α ⊕ β)
  classical
  refine ⟨fun _ => Classical.propDecidable _, ?_⟩
  let T := (α ⊕ₗ β) × (α ⊕ₗ β)
  have h₁ : Primrec (fun p : T => ofLex p.1) := Primrec.of_equiv.comp Primrec.fst
  have h₂ : Primrec (fun p : T => ofLex p.2) := Primrec.of_equiv.comp Primrec.snd
  refine (Primrec.sumCasesOn h₁
    (Primrec.sumCasesOn (h₂.comp Primrec.fst)
      (ha.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.const true).to₂).to₂
    (Primrec.sumCasesOn (h₂.comp Primrec.fst)
      (Primrec.const false).to₂
      (hb.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).of_eq ?_
  rintro ⟨a,b⟩
  rcases a with a | a <;> rcases b with b | b
  · apply Bool.eq_iff_iff.mpr
    change decide (a < b) = true ↔ decide ((toLex (.inl a) : α ⊕ₗ β) < toLex (.inl b)) = true
    simp
  · apply Bool.eq_iff_iff.mpr
    change true = true ↔ decide ((toLex (.inl a) : α ⊕ₗ β) < toLex (.inr b)) = true
    simp
  · apply Bool.eq_iff_iff.mpr
    change false = true ↔ decide ((toLex (.inr a) : α ⊕ₗ β) < toLex (.inl b)) = true
    simp
  · apply Bool.eq_iff_iff.mpr
    change decide (a < b) = true ↔ decide ((toLex (.inr a) : α ⊕ₗ β) < toLex (.inr b)) = true
    simp

@[instance_reducible] def padPrim (F : Family) (e : ℕ) (hm : Primrec ((F.program e).accepts)) :
    Primcodable (Pad F e) :=
  letI := pointPrim (F.program e) hm
  letI := unitPrim
  letI := lexPrim (Unit ⊕ Input F e)
  letI := ordinalPrim
  lexPrim ((Unit ⊕ₗ Input F e) × Code)

theorem pad_lt_prim (F : Family) (e : ℕ)
    (hm : Primrec ((F.program e).accepts)) (hl : Primrec₂ ((F.program e).before)) :
    letI := padPrim F e hm
    PrimrecRel ((· < ·) : Pad F e → Pad F e → Prop) := by
  letI := pointPrim (F.program e) hm
  letI := unitPrim
  letI := lexPrim (Unit ⊕ Input F e)
  letI := ordinalPrim
  have hindex : Primrec (Point.index (P := F.program e)) := Primrec.encode
  have hpoint : PrimrecRel ((· < ·) : Input F e → Input F e → Prop) := by
    refine ⟨fun _ => inferInstance, ?_⟩
    refine (hl.comp (hindex.comp Primrec.fst) (hindex.comp Primrec.snd)).of_eq ?_
    intro q
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl
  have hu : PrimrecRel ((· < ·) : Unit → Unit → Prop) := by
    refine ⟨fun _ => inferInstance, ?_⟩
    exact (Primrec.const false).of_eq fun p => rfl
  exact lexProd_lt (lexSum_lt hu hpoint) ordinal_lt_prim

@[instance_reducible] def nodePrim (F : Family) (e : ℕ)
    (hm : Primrec ((F.program e).accepts)) (hl : Primrec₂ ((F.program e).before)) :
    Primcodable (AFTreeSupport.Node (Pad F e)) := by
  letI ip : Primcodable (Pad F e) := padPrim F e hm
  letI il : Primcodable (List (Pad F e)) := @Primcodable.list _ ip
  change Primcodable {l : List (Pad F e) // l.Pairwise (fun a b => b < a)}
  have hh : @PrimrecRel (Pad F e) (Pad F e) ip ip (fun a b => b < a) :=
    @PrimrecRel.swap _ _ ip ip _ (pad_lt_prim F e hm hl)
  exact @Primcodable.subtype _ il _ _ (@pairwise_primrec _ ip _ _ hh)

@[instance_reducible] def generatorPrim (F : Family) (e : ℕ)
    (hm : Primrec ((F.program e).accepts)) (hl : Primrec₂ ((F.program e).before)) :
    Primcodable (AFEffectiveTree.Generator (Pad F e)) := by
  letI ip : Primcodable (Pad F e) := padPrim F e hm
  letI il : Primcodable (List (Pad F e)) := @Primcodable.list _ ip
  letI ni := nodePrim F e hm hl
  have hv : @PrimrecPred (List (Pad F e)) il (fun l => l.Pairwise (fun a b => b < a)) :=
    @pairwise_primrec _ ip _ _ (@PrimrecRel.swap _ _ ip ip _ (pad_lt_prim F e hm hl))
  have hv' := @Primrec.subtype_val (List (Pad F e)) il _ _ hv
  have hlevel : Primrec (AFTreeSupport.level (α := Pad F e)) :=
    Primrec.list_length.comp hv'
  letI := Primcodable.subtype ((Primrec.nat_lt.comp (Primrec.const 0) hlevel) :
    PrimrecPred (fun v : AFTreeSupport.Node (Pad F e) => 0 < AFTreeSupport.level v))
  infer_instance

def genRecode (F : Family) (e n : ℕ) : Option ℕ :=
  (Encodable.decode (α := AFEffectiveTree.Generator (Pad F e)) n).map Encodable.encode

theorem genRecode_primrec (F : Family) (e : ℕ)
    (hm : Primrec ((F.program e).accepts)) (hl : Primrec₂ ((F.program e).before)) :
    Primrec (genRecode F e) := by
  letI := generatorPrim F e hm hl
  exact Primrec.option_map₁ Primrec.encode |>.comp Primrec.decode

theorem addCode_primrec (F : Family) (e : ℕ)
    (hm : Primrec ((F.program e).accepts)) (hl : Primrec₂ ((F.program e).before)) :
    Primrec₂ (addCode (Pad F e)) := by
  have hg : Primrec₂ (fun (_ : ℕ) n => genRecode F e n) :=
    ((genRecode_primrec F e hm hl).comp Primrec.snd).to₂
  let G := fun (_ : ℕ) n => genRecode F e n
  exact ((AFScaledWordCode.add_primrec hg).comp
    (Primrec.pair (Primrec.const 0) Primrec.id)).to₂.of_eq
    (fun n m => AFScaledWordCode.add_exact (α := Pad F e) G 0 (fun _ => rfl) n m)

theorem negCode_primrec (F : Family) (e : ℕ)
    (hm : Primrec ((F.program e).accepts)) (hl : Primrec₂ ((F.program e).before)) :
    Primrec (negCode (Pad F e)) := by
  have hg : Primrec₂ (fun (_ : ℕ) n => genRecode F e n) :=
    ((genRecode_primrec F e hm hl).comp Primrec.snd).to₂
  let G := fun (_ : ℕ) n => genRecode F e n
  exact ((AFScaledWordCode.neg_primrec hg).comp (Primrec.const 0) Primrec.id).of_eq
    (fun n => AFScaledWordCode.neg_exact (α := Pad F e) G 0 (fun _ => rfl) n)

end AFActualScalarCodec

#print axioms AFActualScalarCodec.pointPrim
#print axioms AFActualScalarCodec.pairwise_primrec
#print axioms AFActualScalarCodec.ordinalPrim

#print axioms AFActualScalarCodec.generatorPrim
#print axioms AFActualScalarCodec.genRecode_primrec
#print axioms AFActualScalarCodec.addCode_primrec
#print axioms AFActualScalarCodec.negCode_primrec
