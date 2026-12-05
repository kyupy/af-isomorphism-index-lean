import AFEffectiveOracleEval
import AFNumericSkolem

/-! Effectivity survives arithmetic prenex normalization and the concrete
one-oracle Skolem test substitution. -/

namespace AFEffectiveSkolem

open AFEffectiveOracleEval AFNumericSkolem

structure Decides {A : Type} [Primcodable A] (P : Oracle → A → Prop) where
  check : Oracle → A → Bool
  eval : Eval check
  correct : ∀ D a, check D a = true ↔ P D a

namespace Decides

variable {A B : Type} [Primcodable A] [Primcodable B]

def pure {P : Oracle → A → Prop} {c : A → Bool} (hc : Primrec c)
    (h : ∀ D a, c a = true ↔ P D a) : Decides P :=
  ⟨fun _ a => c a, Eval.pure hc, h⟩

def ofEval {f : Oracle → A → Bool} (r : Eval f) :
    Decides (fun D a => f D a = true) := ⟨f, r, fun _ _ => Iff.rfl⟩

def pre {P : Oracle → B → Prop} (r : Decides P) {p : A → B} (hp : Primrec p) :
    Decides (fun D a => P D (p a)) :=
  ⟨fun D a => r.check D (p a), r.eval.pre hp, fun D a => r.correct D (p a)⟩

def neg {P : Oracle → A → Prop} (r : Decides P) : Decides (fun D a => ¬ P D a) where
  check D a := !r.check D a
  eval := r.eval.map Primrec.not
  correct := by
    intro D a
    rw [← r.correct D a]
    cases r.check D a <;> decide

def conj {P Q : Oracle → A → Prop} (r : Decides P) (s : Decides Q) :
    Decides (fun D a => P D a ∧ Q D a) where
  check D a := r.check D a && s.check D a
  eval := (r.eval.pair s.eval).map Primrec.and
  correct := by
    intro D a
    rw [Bool.and_eq_true]
    exact and_congr (r.correct D a) (s.correct D a)

def disj {P Q : Oracle → A → Prop} (r : Decides P) (s : Decides Q) :
    Decides (fun D a => P D a ∨ Q D a) where
  check D a := r.check D a || s.check D a
  eval := (r.eval.pair s.eval).map Primrec.or
  correct := by
    intro D a
    rw [Bool.or_eq_true]
    exact or_congr (r.correct D a) (s.correct D a)

def reindex {P : Oracle → A → Prop} (r : Decides P) {p : A → Nat → Nat} (hp : Primrec₂ p) :
    Decides (fun D a => P (fun j => D (p a j)) a) :=
  ⟨fun D a => r.check (fun j => D (p a j)) a, r.eval.reindex hp, fun _ a => r.correct _ a⟩

def congr {P Q : Oracle → A → Prop} (r : Decides P) (h : ∀ D a, P D a ↔ Q D a) :
    Decides Q :=
  ⟨r.check, r.eval, fun D a => (r.correct D a).trans (h D a)⟩

end Decides

/-- An effective formula may still have numerical quantifiers. This asks
only for the concrete atom operations to have finite-prefix evaluators. -/
def Effective : NumberFormula → Prop
  | .atom P => Nonempty (Decides P)
  | .not p => Effective p
  | .and p q => Effective p ∧ Effective q
  | .or p q => Effective p ∧ Effective q
  | .all p => Effective p
  | .ex p => Effective p

private theorem argTake_prim (n : Nat) :
    Primrec (fun es : List Nat × List Nat => (es.1, es.2.take n)) :=
  Primrec.fst.pair (Primrec.list_take.comp (Primrec.const n) Primrec.snd)

private theorem argDrop_prim (n : Nat) :
    Primrec (fun es : List Nat × List Nat => (es.1, es.2.drop n)) :=
  Primrec.fst.pair (Primrec.list_drop.comp (Primrec.const n) Primrec.snd)

private theorem headD_prim : Primrec (fun l : List Nat => l.headD 0) :=
  ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)).of_eq
    (fun l => by cases l <;> rfl)

private theorem paramPush_prim :
    Primrec (fun es : List Nat × List Nat => (es.2.headD 0 :: es.1, es.2.tail)) :=
  (Primrec.list_cons.comp (headD_prim.comp Primrec.snd) Primrec.fst).pair
    (Primrec.list_tail.comp Primrec.snd)

theorem prenex_effective (p : NumberFormula) (h : Effective p) :
    Nonempty (Decides (fun D (es : List Nat × List Nat) => p.prenex.matrix D es.1 es.2)) := by
  induction p with
  | atom P =>
    obtain ⟨r⟩ := h
    exact ⟨r.pre Primrec.fst⟩
  | not p ih =>
    obtain ⟨r⟩ := ih h
    exact ⟨r.neg⟩
  | and p q ihp ihq =>
    obtain ⟨r⟩ := ihp h.1
    obtain ⟨s⟩ := ihq h.2
    exact ⟨(r.pre (argTake_prim p.prenex.quantifiers.length)).conj
      (s.pre (argDrop_prim p.prenex.quantifiers.length))⟩
  | or p q ihp ihq =>
    obtain ⟨r⟩ := ihp h.1
    obtain ⟨s⟩ := ihq h.2
    exact ⟨(r.pre (argTake_prim p.prenex.quantifiers.length)).disj
      (s.pre (argDrop_prim p.prenex.quantifiers.length))⟩
  | all p ih =>
    obtain ⟨r⟩ := ih h
    exact ⟨r.pre paramPush_prim⟩
  | ex p ih =>
    obtain ⟨r⟩ := ih h
    exact ⟨r.pre paramPush_prim⟩

theorem pack_prim : Primrec pack := by
  have hf : Primrec₂ (fun (_ : List Nat) (p : Nat × Nat) => Nat.pair p.1 p.2) :=
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hf).of_eq ?_
  intro xs
  change xs.foldr Nat.pair 0 = pack xs
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons, ih]; rfl

theorem unpack_prim (n : Nat) : Primrec (unpack n) := by
  induction n with
  | zero => exact Primrec.const []
  | succ n ih =>
    exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.unpair)
      (ih.comp (Primrec.snd.comp Primrec.unpair))

theorem witnessIndex_prim : Primrec₂ witnessIndex :=
  Primrec₂.natPair.comp Primrec.fst
    (Primrec₂.natPair.comp (Primrec.list_length.comp Primrec.snd) (pack_prim.comp Primrec.snd))

abbrev Assignment := Nat × List Nat × List Nat

def cursor (a : Assignment) : Nat := a.1
def history (a : Assignment) : List Nat := a.2.1
def remaining (a : Assignment) : List Nat := a.2.2
def nextUniversal (a : Assignment) : Nat := a.2.2.headD 0

def advanceAll (a : Assignment) : Assignment :=
  (a.1.succ, a.2.1 ++ [nextUniversal a], a.2.2.tail)

def advanceEx (a : Assignment) : Assignment := (a.1.succ, a.2.1, a.2.2)

def initialAssignment (qs : List Quantifier) (q : Nat) : Assignment :=
  (0, [], unpack (universalCount qs) q)

def assignment (qs : List Quantifier) (W : Oracle) (a : Assignment) : List Nat :=
  realize qs (fun j h => strategyOf W (a.1 + j) (a.2.1 ++ h)) a.2.2

private theorem advanceAll_prim : Primrec advanceAll := by
  have hu : Primrec nextUniversal := headD_prim.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.succ.comp Primrec.fst).pair
    ((Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) hu).pair
      (Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)))

private theorem advanceEx_prim : Primrec advanceEx :=
  (Primrec.succ.comp Primrec.fst).pair Primrec.snd

private theorem assignment_all (qs : List Quantifier) (W : Oracle) (a : Assignment) :
    assignment (.all :: qs) W a = nextUniversal a :: assignment qs W (advanceAll a) := by
  unfold assignment
  change nextUniversal a :: realize qs _ a.2.2.tail =
    nextUniversal a :: realize qs _ a.2.2.tail
  congr 2
  funext j h
  change strategyOf W (a.1 + j.succ) (a.2.1 ++ (nextUniversal a :: h)) =
    strategyOf W (a.1.succ + j) ((a.2.1 ++ [nextUniversal a]) ++ h)
  rw [Nat.add_succ, Nat.succ_add, List.append_assoc]
  rfl

private theorem assignment_ex (qs : List Quantifier) (W : Oracle) (a : Assignment) :
    assignment (.ex :: qs) W a = strategyOf W a.1 a.2.1 ::
      assignment qs W (advanceEx a) := by
  unfold assignment
  change strategyOf W (a.1 + 0) (a.2.1 ++ []) :: realize qs _ a.2.2 =
    strategyOf W a.1 a.2.1 :: realize qs _ a.2.2
  simp only [Nat.add_zero, List.append_nil]
  congr 2
  funext j h
  change strategyOf W (a.1 + j.succ) (a.2.1 ++ h) =
    strategyOf W (a.1.succ + j) (a.2.1 ++ h)
  rw [Nat.add_succ, Nat.succ_add]

def assignmentEval (qs : List Quantifier) : Eval (assignment qs) := by
  induction qs with
  | nil => exact Eval.pure (Primrec.const [])
  | cons quant qs ih =>
    have hc : Primrec (fun p : Nat × List Nat => p.1 :: p.2) := Primrec.list_cons
    cases quant with
    | all =>
      have hu : Primrec nextUniversal := headD_prim.comp (Primrec.snd.comp Primrec.snd)
      exact ((Eval.pure hu).pair (ih.pre advanceAll_prim) |>.map hc).congr
        (fun W a => (assignment_all qs W a).symm)
    | ex =>
      have hn : Primrec (fun a : Assignment => witnessIndex a.1 a.2.1) :=
        witnessIndex_prim.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
      exact (((Eval.read.pre hn).pair (ih.pre advanceEx_prim)).map hc).congr
        (fun W a => (assignment_ex qs W a).symm)

private theorem assignment_arg (qs : List Quantifier) (W : Oracle) (q : Nat) :
    assignment qs W (initialAssignment qs q) =
      realize qs (strategyOf W) (unpack (universalCount qs) q) := by
  unfold assignment initialAssignment
  simp only [Nat.zero_add, List.nil_append]

/-- The actual numerical Skolem test of an effective formula is itself
decided by a finite-query evaluator. Input is the pair of numeric indices
`(free-description-number, universal-test-number)`. -/
theorem skolem_test_effective (p : NumberFormula) (h : Effective p) :
    Nonempty (Decides (fun D (i : Nat × Nat) => p.test [i.1] D i.2)) := by
  obtain ⟨m⟩ := prenex_effective p h
  let qs := p.prenex.quantifiers
  have hA : Primrec (fun i : Nat × Nat => initialAssignment qs i.2) :=
    (Primrec.const 0).pair ((Primrec.const []).pair ((unpack_prim _).comp Primrec.snd))
  let a := ((assignmentEval qs).pre hA).reindex
    ((Primrec₂.natPair.comp (Primrec.const 1) Primrec.snd).to₂)
  let r := m.reindex ((Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd).to₂)
  have hM : Primrec (fun c : List Nat × (Nat × Nat) => ([c.2.1], c.1)) :=
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])).pair Primrec.fst
  refine ⟨⟨_, a.bind (r.eval.pre hM), ?_⟩⟩
  intro D i
  change m.check (track D 0) ([i.1], assignment qs (track D 1) (initialAssignment qs i.2)) = true ↔
    p.test [i.1] D i.2
  rw [assignment_arg]
  exact m.correct _ _

end AFEffectiveSkolem
