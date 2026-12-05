import AFKBUniversalDecision

/-! An explicit natural numbering for tape-oracle partial programs and its
semantic halting oracle. The lower completeness proof uses exact
representation and a primitive-recursive query compiler. -/
namespace AFRelativeJump

open AFKBQueryComputability AFKBUniversalDecision

/-- The inductive oracle program operations behind Mathlib's RecursiveIn. -/
inductive Code where
  | zero
  | succ
  | left
  | right
  | oracle
  | pair (p q : Code)
  | comp (p q : Code)
  | prec (p q : Code)
  | rfind (p : Code)
  deriving DecidableEq, Repr

/-- Exact partial semantics, for any supplied partial oracle. -/
def eval (D : ℕ →. ℕ) : Code → ℕ →. ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => (Nat.unpair n).1
  | .right => fun n => (Nat.unpair n).2
  | .oracle => D
  | .pair p q => fun n => (Nat.pair <$> eval D p n <*> eval D q n)
  | .comp p q => fun n => eval D q n >>= eval D p
  | .prec p q => fun n =>
    let (a,k) := Nat.unpair n
    k.rec (eval D p a) fun y IH => do
      let i ← IH
      eval D q (Nat.pair a (Nat.pair y i))
  | .rfind p => fun a =>
    Nat.rfind fun n => (fun m => m = 0) <$> eval D p (Nat.pair a n)

theorem eval_recursive (D : ℕ →. ℕ) (c : Code) :
    Nat.RecursiveIn {D} (eval D c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle =>
    change Nat.RecursiveIn {D} D
    exact .oracle _ (by simp)
  | pair p q hp hq => exact .pair hp hq
  | comp p q hp hq => exact .comp hp hq
  | prec p q hp hq => exact .prec hp hq
  | rfind p hp => exact .rfind hp

/-- Exact representation: no oracle-recursive operation is added or lost. -/
theorem exists_code (D : ℕ →. ℕ) (f : ℕ →. ℕ) :
    Nat.RecursiveIn {D} f ↔ ∃ c : Code, eval D c = f := by
  constructor
  · intro hf
    induction hf with
    | zero => exact ⟨.zero,rfl⟩
    | succ => exact ⟨.succ,rfl⟩
    | left => exact ⟨.left,rfl⟩
    | right => exact ⟨.right,rfl⟩
    | oracle g hg =>
      have he : g = D := Set.mem_singleton_iff.mp hg
      subst g
      exact ⟨.oracle,rfl⟩
    | pair hp hq ihp ihq =>
      rcases ihp with ⟨p,rfl⟩
      rcases ihq with ⟨q,rfl⟩
      exact ⟨.pair p q,rfl⟩
    | comp hp hq ihp ihq =>
      rcases ihp with ⟨p,rfl⟩
      rcases ihq with ⟨q,rfl⟩
      exact ⟨.comp p q,rfl⟩
    | prec hp hq ihp ihq =>
      rcases ihp with ⟨p,rfl⟩
      rcases ihq with ⟨q,rfl⟩
      exact ⟨.prec p q,rfl⟩
    | rfind hp ihp =>
      rcases ihp with ⟨p,rfl⟩
      exact ⟨.rfind p,rfl⟩
  · rintro ⟨c,rfl⟩
    exact eval_recursive D c

def depth : Code → ℕ
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .oracle => 1
  | .pair p q => max (depth p) (depth q) + 1
  | .comp p q => max (depth p) (depth q) + 1
  | .prec p q => max (depth p) (depth q) + 1
  | .rfind p => depth p + 1

def rawIndex : Code → ℕ
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .left => Nat.pair 2 0
  | .right => Nat.pair 3 0
  | .oracle => Nat.pair 4 0
  | .pair p q => Nat.pair 5 (Nat.pair (rawIndex p) (rawIndex q))
  | .comp p q => Nat.pair 6 (Nat.pair (rawIndex p) (rawIndex q))
  | .prec p q => Nat.pair 7 (Nat.pair (rawIndex p) (rawIndex q))
  | .rfind p => Nat.pair 8 (rawIndex p)

/-- The natural name carries enough decoding fuel, eliminating any
special assumption about the size of the tags. -/
def index (c : Code) : ℕ := Nat.pair (depth c) (rawIndex c)

def decodeFuel : ℕ → ℕ → Option Code
  | 0,_ => none
  | k+1,n =>
    let (tag,payload) := Nat.unpair n
    match tag with
    | 0 => some .zero
    | 1 => some .succ
    | 2 => some .left
    | 3 => some .right
    | 4 => some .oracle
    | 5 => do
      let p ← decodeFuel k (Nat.unpair payload).1
      let q ← decodeFuel k (Nat.unpair payload).2
      some (.pair p q)
    | 6 => do
      let p ← decodeFuel k (Nat.unpair payload).1
      let q ← decodeFuel k (Nat.unpair payload).2
      some (.comp p q)
    | 7 => do
      let p ← decodeFuel k (Nat.unpair payload).1
      let q ← decodeFuel k (Nat.unpair payload).2
      some (.prec p q)
    | 8 => (decodeFuel k payload).map Code.rfind
    | _ => none

theorem decodeFuel_index (c : Code) (k : ℕ) (h : depth c ≤ k) :
    decodeFuel k (rawIndex c) = some c := by
  induction c generalizing k with
  | zero => cases k <;> simp_all [depth,decodeFuel,rawIndex,Nat.unpair_pair]
  | succ => cases k <;> simp_all [depth,decodeFuel,rawIndex,Nat.unpair_pair]
  | left => cases k <;> simp_all [depth,decodeFuel,rawIndex,Nat.unpair_pair]
  | right => cases k <;> simp_all [depth,decodeFuel,rawIndex,Nat.unpair_pair]
  | oracle => cases k <;> simp_all [depth,decodeFuel,rawIndex,Nat.unpair_pair]
  | pair p q hp hq =>
    cases k with
    | zero => simp [depth] at h
    | succ k =>
      have hm : max (depth p) (depth q) ≤ k := Nat.le_of_succ_le_succ h
      simp [decodeFuel,rawIndex,Nat.unpair_pair,hp k ((le_max_left _ _).trans hm),
        hq k ((le_max_right _ _).trans hm)]
  | comp p q hp hq =>
    cases k with
    | zero => simp [depth] at h
    | succ k =>
      have hm : max (depth p) (depth q) ≤ k := Nat.le_of_succ_le_succ h
      simp [decodeFuel,rawIndex,Nat.unpair_pair,hp k ((le_max_left _ _).trans hm),
        hq k ((le_max_right _ _).trans hm)]
  | prec p q hp hq =>
    cases k with
    | zero => simp [depth] at h
    | succ k =>
      have hm : max (depth p) (depth q) ≤ k := Nat.le_of_succ_le_succ h
      simp [decodeFuel,rawIndex,Nat.unpair_pair,hp k ((le_max_left _ _).trans hm),
        hq k ((le_max_right _ _).trans hm)]
  | rfind p hp =>
    cases k with
    | zero => simp [depth] at h
    | succ k =>
      have hm : depth p ≤ k := Nat.le_of_succ_le_succ h
      simp [decodeFuel,rawIndex,Nat.unpair_pair,hp k hm]

/-- Reject noncanonical names even if they have an overlarge fuel field. -/
def decode (n : ℕ) : Option Code :=
  (decodeFuel (Nat.unpair n).1 (Nat.unpair n).2).filter (fun c => decide (index c = n))

@[simp] theorem decode_index (c : Code) : decode (index c) = some c := by
  have h := decodeFuel_index c (depth c) le_rfl
  simp [decode,index,Nat.unpair_pair,h]

/-- Uniform semantics on natural program/input pairs, with nonprogram
names interpreted as divergence. This definition is not itself a proof
that the uniform interpreter is recursive in D. -/
def interpret (D : ℕ →. ℕ) (q : ℕ) : Part ℕ :=
  match decode (Nat.unpair q).1 with
  | some c => eval D c (Nat.unpair q).2
  | none => Part.none

@[simp] theorem interpret_code (D : ℕ →. ℕ) (c : Code) (n : ℕ) :
    interpret D (Nat.pair (index c) n) = eval D c n := by
  simp [interpret,Nat.unpair_pair]

/-- The semantic relative jump in the exact coding above. It is a
characteristic function defined classically, not an executable solver. -/
noncomputable def jump (D : ℕ → ℕ) (q : ℕ) : ℕ := by
  classical
  exact if (interpret (asOracle D) q).Dom then 1 else 0

@[simp] theorem jump_negative_iff (D : ℕ → ℕ) (q : ℕ) :
    jump D q = 0 ↔ ¬ (interpret (asOracle D) q).Dom := by
  classical
  simp [jump]

/-- The code specialization needed for every tape-relative domain is
primitive recursive. -/
theorem jump_query_primrec (D : ℕ → ℕ) (f : ℕ →. ℕ)
    (hf : Nat.RecursiveIn {asOracle D} f) :
    ∃ q : ℕ → ℕ, Primrec q ∧
      ∀ n, jump D (q n) = 0 ↔ ¬ (f n).Dom := by
  obtain ⟨c,hc⟩ := (exists_code (asOracle D) f).mp hf
  refine ⟨fun n => Nat.pair (index c) n,
    Primrec₂.natPair.comp (Primrec.const (index c)) Primrec.id,fun n => ?_⟩
  simp [hc]

theorem jump_complete (D : ℕ → ℕ) : UniversalSigmaOne D (jump D) where
  reduce f hf := by
    obtain ⟨q,hq,he⟩ := jump_query_primrec D f hf
    exact ⟨q,hq.to_comp,he⟩

theorem branch_computable_from_jump (d : AFKleeneBrouwer.Descending) :
    ComputableIn {asOracle (jump (AFKBBranchGraph.wordName d))} (AFKleeneBrouwer.branch d) :=
  branch_computable_from_universal d _ (jump_complete (AFKBBranchGraph.wordName d))

#guard decode (index (.oracle)) == some .oracle
#guard decode (index (.rfind (.comp .oracle (.pair .left .right)))) ==
  some (.rfind (.comp .oracle (.pair .left .right)))

end AFRelativeJump

#print axioms AFRelativeJump.exists_code
#print axioms AFRelativeJump.decode_index
#print axioms AFRelativeJump.jump_query_primrec
#print axioms AFRelativeJump.jump_complete
#print axioms AFRelativeJump.branch_computable_from_jump
