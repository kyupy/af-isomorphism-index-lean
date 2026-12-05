import AFScaledWordCode

/-! Finite support equality on exact numerical tree coordinates. The
only parameters are the exact word decoder and prime-label sequence. -/
namespace AFScaledTreeEquality

open Encodable Denumerable AFScaledScalarCore AFScaledWordCode
open AFTreeSupport AFEffectiveTree

abbrev Frac := ℤ × ℕ
abbrev Entry := ℕ × Frac

def val (a : Frac) : ℚ := (a.1 : ℚ) / max 1 a.2

def fadd (a b : Frac) : Frac :=
  (a.1 * (max 1 b.2 : ℕ) + b.1 * (max 1 a.2 : ℕ), max 1 a.2 * max 1 b.2)

theorem fadd_primrec : Primrec₂ fadd := by
  have an : Primrec (fun p : Frac × Frac => p.1.1) := Primrec.fst.comp Primrec.fst
  have bn : Primrec (fun p : Frac × Frac => p.2.1) := Primrec.fst.comp Primrec.snd
  have ad : Primrec (fun p : Frac × Frac => max 1 p.1.2) :=
    Primrec.nat_max.comp (Primrec.const 1) (Primrec.snd.comp Primrec.fst)
  have bd : Primrec (fun p : Frac × Frac => max 1 p.2.2) :=
    Primrec.nat_max.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.pair
    (intAdd_primrec.comp (intMul_primrec.comp an (intOfNat_primrec.comp bd))
      (intMul_primrec.comp bn (intOfNat_primrec.comp ad)))
    (Primrec.nat_mul.comp ad bd)).to₂

@[simp] theorem val_fadd (a b : Frac) : val (fadd a b) = val a + val b := by
  have ha : 1 ≤ max 1 a.2 := le_max_left _ _
  have hb : 1 ≤ max 1 b.2 := le_max_left _ _
  have hc : 1 ≤ max 1 a.2 * max 1 b.2 := Nat.mul_pos ha hb
  have hpa : ((max 1 a.2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hpb : ((max 1 b.2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  simp only [val,fadd,max_eq_right hc]
  push_cast
  field_simp

def feq (a b : Frac) : Bool :=
  decide (a.1 * (max 1 b.2 : ℕ) = b.1 * (max 1 a.2 : ℕ))

theorem feq_primrec : Primrec₂ feq := by
  have an : Primrec (fun p : Frac × Frac => p.1.1) := Primrec.fst.comp Primrec.fst
  have bn : Primrec (fun p : Frac × Frac => p.2.1) := Primrec.fst.comp Primrec.snd
  have ad : Primrec (fun p : Frac × Frac => max 1 p.1.2) :=
    Primrec.nat_max.comp (Primrec.const 1) (Primrec.snd.comp Primrec.fst)
  have bd : Primrec (fun p : Frac × Frac => max 1 p.2.2) :=
    Primrec.nat_max.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.eq.decide.comp (intMul_primrec.comp an (intOfNat_primrec.comp bd))
    (intMul_primrec.comp bn (intOfNat_primrec.comp ad))).to₂

theorem feq_exact (a b : Frac) : feq a b = true ↔ val a = val b := by
  have ha : 1 ≤ max 1 a.2 := le_max_left _ _
  have hb : 1 ≤ max 1 b.2 := le_max_left _ _
  have hpa : ((max 1 a.2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hpb : ((max 1 b.2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  simp only [feq,decide_eq_true_eq,val,div_eq_div_iff hpa hpb]
  norm_cast

def foldAt (i : ℕ) (l : List Entry) : Frac :=
  l.foldr (fun a ih => if a.1 = i then fadd a.2 ih else ih) (0,1)

theorem foldAt_primrec : Primrec₂ foldAt := by
  let A := ℕ × List Entry
  let B := Entry × Frac
  have h : Primrec (fun p : A × B =>
      if p.2.1.1 = p.1.1 then fadd p.2.1.2 p.2.2 else p.2.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst))
      (fadd_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.snd (Primrec.const (0,1)) h.to₂).to₂

def compare (a b : List Entry) : Bool :=
  (a ++ b).all (fun x => feq (foldAt x.1 a) (foldAt x.1 b))

theorem compare_primrec : Primrec₂ compare := by
  let T := List Entry × List Entry
  have ha : Primrec (fun p : T × Entry => foldAt p.2.1 p.1.1) :=
    foldAt_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : T × Entry => foldAt p.2.1 p.1.2) :=
    foldAt_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_all Primrec.list_append (feq_primrec.comp ha hb).to₂).to₂

theorem val_foldAt {α : Type*} [DecidableEq α] [Encodable α]
    (v : α) (a : List (α × Frac)) :
    val (foldAt (encode v) (a.map fun x => (encode x.1,x.2))) =
      (a.map fun x => if x.1 = v then val x.2 else 0).sum := by
  induction a with
  | nil => norm_num [foldAt,val]
  | cons u a ih =>
    change val (if encode u.1 = encode v then fadd u.2
      (foldAt (encode v) (a.map fun x => (encode x.1,x.2)))
      else foldAt (encode v) (a.map fun x => (encode x.1,x.2))) =
      (if u.1 = v then val u.2 else 0) + (a.map fun x => if x.1 = v then val x.2 else 0).sum
    simp only [encode_inj]
    by_cases h : u.1 = v <;> simp [h,ih]

def eraseEntries {α : Type*} [Encodable α] (a : List (α × Frac)) : List Entry :=
  a.map fun x => (encode x.1,x.2)

theorem compare_exact {α : Type*} [Preorder α] [DecidableEq α] [DecidableLT α] [Encodable α]
    (a b : List (Node α × Frac)) :
    compare (eraseEntries a) (eraseEntries b) =
      equalEntries (a.map fun x => (x.1, val x.2)) (b.map fun x => (x.1, val x.2)) := by
  apply Bool.eq_iff_iff.mpr
  have hl (v : Node α) (l : List (Node α × Frac)) :
      val (foldAt (encode v) (eraseEntries l)) =
        coordinate (l.map fun x => (x.1, val x.2)) v := by
    rw [eraseEntries, val_foldAt]
    simp [coordinate, List.map_map, Function.comp_def]
  simp only [compare, eraseEntries, ← List.map_append, equalEntries, List.map_map,
    Function.comp_apply, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, feq_exact, decide_eq_true_eq]
  constructor
  · intro h v hv
    rw [← hl v.1 a, ← hl v.1 b]
    exact h v hv
  · intro h v hv
    change val (foldAt (encode v.1) (eraseEntries a)) =
      val (foldAt (encode v.1) (eraseEntries b))
    rw [hl,hl]
    exact h v hv

abbrev NumericTerm := ℤ × ℕ

def rawNode (n : ℕ) : List ℕ := ofNat _ n

def predWord (n : ℕ) : ℕ := encode (rawNode n).dropLast

theorem predWord_primrec : Primrec predWord := by
  have h : Primrec (List.dropLast : List ℕ → List ℕ) :=
    (Primrec.list_take.comp (Primrec.pred.comp Primrec.list_length) Primrec.id).of_eq
      (fun l => List.dropLast_eq_take.symm)
  exact Primrec.encode.comp (h.comp (Primrec.ofNat (List ℕ)))

private theorem encode_listNumerals {α : Type*} [Encodable α] (l : List α) :
    encode (l.map encode) = encode l := by
  induction l <;> simp [*]

theorem rawNode_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α] (v : Node α) :
    rawNode (encode v) = v.val.map encode := by
  change ofNat (List ℕ) (encode v.val) = v.val.map encode
  rw [← encode_listNumerals v.val, ofNat_encode]

theorem predWord_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α] (v : Node α) :
    predWord (encode v) = encode (pred v) := by
  rw [predWord, rawNode_exact, ← List.map_dropLast, encode_listNumerals]
  rfl

def termRaw (p : ℕ → ℕ) (t : NumericTerm) : List Entry :=
  let c := t.2.div2.unpair.1
  let k := t.2.div2.unpair.2
  let l := (rawNode c).length
  if t.2.bodd then
    let a := (t.1, p (2*l-1)^k)
    [(predWord c,a),(c,a)]
  else [(c,(t.1,p (2*l)^k))]

theorem termRaw_primrec {p : ℕ → ℕ} (hp : Primrec p) : Primrec (termRaw p) := by
  have ht : Primrec (fun t : NumericTerm => t.2.div2.unpair) :=
    Primrec.unpair.comp (Primrec.nat_div2.comp Primrec.snd)
  have hc := Primrec.fst.comp ht
  have hk := Primrec.snd.comp ht
  have hl := Primrec.list_length.comp ((Primrec.ofNat (List ℕ)).comp hc)
  have h2 := Primrec.nat_mul.comp (Primrec.const 2) hl
  have heven := natPow_primrec.comp (hp.comp h2) hk
  have hodd := natPow_primrec.comp (hp.comp (Primrec.nat_sub.comp h2 (Primrec.const 1))) hk
  have he : Primrec (fun t : NumericTerm => ((t.2.div2.unpair.1,(t.1,p (2*(rawNode t.2.div2.unpair.1).length)^t.2.div2.unpair.2)):Entry)) :=
    Primrec.pair hc (Primrec.pair Primrec.fst heven)
  have ho : Primrec (fun t : NumericTerm => (t.1,p (2*(rawNode t.2.div2.unpair.1).length-1)^t.2.div2.unpair.2)) :=
    Primrec.pair Primrec.fst hodd
  refine (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd)
    (Primrec.list_cons.comp (Primrec.pair (predWord_primrec.comp hc) ho)
      (Primrec.list_cons.comp (Primrec.pair hc ho) (Primrec.const [])))
    (Primrec.list_cons.comp he (Primrec.const []))).of_eq ?_
  intro t
  unfold termRaw
  cases t.2.bodd <;> rfl

def termPacket {α : Type*} [Preorder α] (p : ℕ → ℕ) (t : ℤ × Generator α) :
    List (Node α × Frac) :=
  match t with
  | (m, .inl (v,k)) => [(v,(m,p (2*level v)^k))]
  | (m, .inr (v,k)) =>
    let a := (m, p (2*level v.val - 1)^k)
    [(pred v.val,a),(v.val,a)]

theorem termRaw_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (p : ℕ → ℕ) (t : ℤ × Generator α) :
    termRaw p (t.1,encode t.2) = eraseEntries (termPacket p t) := by
  obtain ⟨m, ⟨v,k⟩ | ⟨v,k⟩⟩ := t
  · rw [show encode (Sum.inl (v,k) : Generator α) =
        Nat.bit false (Nat.pair (encode v) k) by rfl]
    simp [termRaw,termPacket,eraseEntries,rawNode_exact,level]
  · rw [show encode (Sum.inr (v,k) : Generator α) =
        Nat.bit true (Nat.pair (encode v.val) k) by rfl]
    simp [termRaw,termPacket,eraseEntries,rawNode_exact,level,predWord_exact]

theorem termPacket_exact {α : Type*} [Preorder α]
    (p : ℕ → ℕ) (hp : ∀ i, 0 < p i) (t : ℤ × Generator α) :
    (termPacket p t).map (fun x => (x.1,val x.2)) = termEntries p t := by
  have hv (m : ℤ) (i k : ℕ) : val (m, p i ^ k) = m • ((p i : ℚ)^k)⁻¹ := by
    simp only [val, max_eq_right (Nat.succ_le_of_lt (pow_pos (hp i) k)), Nat.cast_pow, zsmul_eq_mul, div_eq_mul_inv]
  obtain ⟨m, ⟨v,k⟩ | ⟨v,k⟩⟩ := t <;> simp [termPacket,termEntries,hv]

def allRaw (p : ℕ → ℕ) (t : RawWord) : List Entry := t.flatMap (termRaw p)

theorem allRaw_primrec {p : ℕ → ℕ} (hp : Primrec p) : Primrec (allRaw p) :=
  Primrec.list_flatMap Primrec.id ((termRaw_primrec hp).comp Primrec.snd).to₂

theorem allRaw_exact {α : Type*} [Preorder α] [DecidableLT α] [Encodable α]
    (p : ℕ → ℕ) (t : Word α) :
    allRaw p (eraseWord t) = eraseEntries (t.flatMap (termPacket p)) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change termRaw p (a.1,encode a.2) ++ allRaw p (eraseWord t) =
      eraseEntries (termPacket p a ++ t.flatMap (termPacket p))
    rw [termRaw_exact,ih]
    simp [eraseEntries]

def evalEq (p : ℕ → ℕ) (G : ℕ → ℕ → Option ℕ) (e n m : ℕ) : Bool :=
  compare (allRaw p (wordOrEmpty G e n)) (allRaw p (wordOrEmpty G e m))

theorem evalEq_primrec {p : ℕ → ℕ} (hp : Primrec p) {G : ℕ → ℕ → Option ℕ} (hG : Primrec₂ G) :
    Primrec (fun x : ℕ × ℕ × ℕ => evalEq p G x.1 x.2.1 x.2.2) :=
  compare_primrec.comp
    ((allRaw_primrec hp).comp ((wordOrEmpty_primrec hG).comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
    ((allRaw_primrec hp).comp ((wordOrEmpty_primrec hG).comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

theorem evalEq_exact {α : Type*} [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
    (p : ℕ → ℕ) (hp : ∀ i, 0 < p i) (G : ℕ → ℕ → Option ℕ) (e : ℕ)
    (hG : ∀ n, G e n = (Encodable.decode (α := Generator α) n).map Encodable.encode)
    (n m : ℕ) : evalEq p G e n m = equalIndices (α := α) p n m := by
  have he (w : Word α) :
      (w.flatMap (termPacket p)).map (fun x => (x.1,val x.2)) = entries p w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change (termPacket p a ++ w.flatMap (termPacket p)).map (fun x => (x.1,val x.2)) =
        termEntries p a ++ entries p w
      rw [List.map_append,termPacket_exact p hp,ih]
  rw [evalEq,wordOrEmpty_exact G e hG n,wordOrEmpty_exact G e hG m,allRaw_exact,allRaw_exact,compare_exact,he,he]
  rfl

end AFScaledTreeEquality

#print axioms AFScaledTreeEquality.compare_primrec
#print axioms AFScaledTreeEquality.compare_exact

#print axioms AFScaledTreeEquality.evalEq_primrec
#print axioms AFScaledTreeEquality.evalEq_exact
