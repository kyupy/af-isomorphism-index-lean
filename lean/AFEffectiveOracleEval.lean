import AFAnalyticPrefix
import Mathlib.Computability.Partrec

/-!
# Uniform finite-prefix interpretation of oracle computations

These evaluators use primitive-recursive operations on numeric and coded
finite data. They may ask adaptive questions of an oracle. Missing answers
yield no result; soundness and sufficient finite coverage are explicit.
-/

namespace AFEffectiveOracleEval

abbrev Oracle := Nat → Nat
abbrev PartialOracle := Nat → Option Nat

def Agrees (D : Oracle) (O : PartialOracle) : Prop :=
  ∀ i v, O i = some v → D i = v

def Covers (D : Oracle) (O : PartialOracle) (n : Nat) : Prop :=
  ∀ i, i < n → O i = some (D i)

structure Eval {A B : Type} [Primcodable A] [Primcodable B]
    (f : Oracle → A → B) where
  run : PartialOracle → A → Option B
  primitive : ∀ {X : Type} [Primcodable X] (access : X → Nat → Option Nat),
    Primrec₂ access → (arg : X → A) → Primrec arg →
      Primrec (fun x => run (access x) (arg x))
  sound : ∀ D O a, Agrees D O → ∀ b, run O a = some b → f D a = b
  complete : ∀ D a, ∃ n, ∀ O, Covers D O n → run O a = some (f D a)

namespace Eval

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

def pure {f : A → B} (h : Primrec f) : Eval (fun _ a => f a) where
  run := fun _ a => some (f a)
  primitive := fun _ _ _ ha => Primrec.option_some.comp (h.comp ha)
  sound := fun _ _ _ _ _ h => Option.some.inj h
  complete := fun _ _ => ⟨0, fun _ _ => rfl⟩

def read : Eval (fun D : Oracle => D) where
  run O := O
  primitive := fun _ h _ ha => h.comp Primrec.id ha
  sound := fun _ _ i h v hv => h i v hv
  complete := fun _ i => ⟨i.succ, fun _ h => h i (Nat.lt_succ_self _)⟩

def pre {f : Oracle → B → C} (r : Eval f) {g : A → B} (h : Primrec g) :
    Eval (fun D a => f D (g a)) where
  run := fun O a => r.run O (g a)
  primitive := fun O hO _ ha => r.primitive O hO _ (h.comp ha)
  sound := fun D O a h => r.sound D O (g a) h
  complete := fun D a => r.complete D (g a)

def map {f : Oracle → A → B} (r : Eval f) {g : B → C} (h : Primrec g) :
    Eval (fun D a => g (f D a)) where
  run := fun O a => (r.run O a).map g
  primitive := fun O hO a ha => (Primrec.option_map₁ h).comp (r.primitive O hO a ha)
  sound := by
    intro D O a hAgree c hc
    cases hb : r.run O a with
    | none => simp [hb] at hc
    | some b =>
      have he := r.sound D O a hAgree b hb
      simpa only [hb, Option.map_some, Option.some.injEq, he] using hc
  complete := by
    intro D a
    obtain ⟨n, hn⟩ := r.complete D a
    exact ⟨n, fun O h => by simp only [hn O h, Option.map_some]⟩

/-- The next computation sees both the previous value and the initial argument. -/
def bind {f : Oracle → A → B} (r : Eval f) {g : Oracle → B × A → C} (s : Eval g) :
    Eval (fun D a => g D (f D a, a)) where
  run O a := (r.run O a).bind fun b => s.run O (b, a)
  primitive := by
    intro X _ O hO a ha
    refine Primrec.option_bind (r.primitive O hO a ha) ?_
    change Primrec (fun x : X × B => s.run (O x.1) (x.2, a x.1))
    have hAccess : Primrec₂ (fun (x : X × B) i => O x.1 i) :=
      hO.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact s.primitive _ hAccess _ (Primrec.snd.pair (ha.comp Primrec.fst))
  sound := by
    intro D O a hAgree c hc
    cases hb : r.run O a with
    | none => simp [hb] at hc
    | some b =>
      have he := r.sound D O a hAgree b hb
      have hs : s.run O (b, a) = some c := by simpa only [hb, Option.bind] using hc
      simpa only [he] using s.sound D O (b, a) hAgree c hs
  complete := by
    intro D a
    obtain ⟨n, hn⟩ := r.complete D a
    obtain ⟨m, hm⟩ := s.complete D (f D a, a)
    refine ⟨max n m, fun O h => ?_⟩
    have hN := hn O (fun i hi => h i (hi.trans_le (le_max_left _ _)))
    have hM := hm O (fun i hi => h i (hi.trans_le (le_max_right _ _)))
    simp only [hN, Option.bind, hM]

def pair {f : Oracle → A → B} {g : Oracle → A → C} (r : Eval f) (s : Eval g) :
    Eval (fun D a => (f D a, g D a)) :=
  r.bind ((s.pre Primrec.snd).bind (pure
    ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)))

def congr {f g : Oracle → A → B} (r : Eval f) (h : ∀ D a, f D a = g D a) : Eval g := by
  have e : f = g := funext fun D => funext (h D)
  exact e ▸ r

private theorem exists_cover (f : Nat → Nat) (n : Nat) : ∃ b, ∀ i, i < n → f i < b := by
  induction n with
  | zero => exact ⟨0, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (f n).succ, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (hb i h).trans_le (le_max_left _ _)
    · exact Nat.lt_of_succ_le (le_max_right _ _)

/-- Query addresses can depend primitive-recursively on the finite input. -/
def reindex {f : Oracle → A → B} (r : Eval f) {p : A → Nat → Nat} (hp : Primrec₂ p) :
    Eval (fun D a => f (fun i => D (p a i)) a) where
  run O a := r.run (fun i => O (p a i)) a
  primitive := by
    intro X _ O hO a ha
    refine r.primitive _ ?_ a ha
    exact hO.comp Primrec.fst (hp.comp (ha.comp Primrec.fst) Primrec.snd)
  sound := by
    intro D O a h b hb
    exact r.sound (fun i => D (p a i)) (fun i => O (p a i)) a
      (fun i v hi => h (p a i) v hi) b hb
  complete := by
    intro D a
    obtain ⟨n, hn⟩ := r.complete (fun i => D (p a i)) a
    obtain ⟨m, hm⟩ := exists_cover (p a) n
    exact ⟨m, fun O h => hn _ (fun i hi => h (p a i) (hm i hi))⟩

end Eval

def reject {check : Oracle → Nat → Bool} (e : Eval check)
    (_budget : Nat) (s : List Nat) (q : Nat) : Bool :=
  ((e.run (s[·]?) q).map (!·)).getD false

private theorem initial_lookup (D : Oracle) (n i : Nat) :
    (AFAnalyticPrefix.initial D n)[i]? = if i < n then some (D i) else none := by
  by_cases h : i < n
  · simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_range h,
      Option.map_some, ite_eq_left h]
  · have hl : (List.range n).length ≤ i := by
      simpa only [List.length_range] using Nat.le_of_not_gt h
    simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_eq_none_iff.mpr hl,
      Option.map_none, ite_eq_right h]

theorem branch_iff_eval {check : Oracle → Nat → Bool} (e : Eval check) (D : Oracle) :
    AFAnalyticPrefix.Branch (reject e) D ↔ ∀ q, check D q = true := by
  apply AFAnalyticPrefix.branch_iff_total
  · intro k q _ h
    have hAgree : Agrees D ((AFAnalyticPrefix.initial D k)[·]?) := by
      intro i v hv
      change (AFAnalyticPrefix.initial D k)[i]? = some v at hv
      rw [initial_lookup] at hv
      split at hv <;> simp_all
    cases hb : e.run ((AFAnalyticPrefix.initial D k)[·]?) q with
    | none => simp [reject, hb] at h
    | some b =>
      have he := e.sound D _ q hAgree b hb
      simpa [reject, hb, he] using h
  · intro q hq
    obtain ⟨b, hb⟩ := e.complete D q
    let k := max q.succ b
    refine ⟨k, Nat.lt_of_succ_le (le_max_left _ _), ?_⟩
    have hCov : Covers D ((AFAnalyticPrefix.initial D k)[·]?) b := by
      intro i hi
      change (AFAnalyticPrefix.initial D k)[i]? = some (D i)
      rw [initial_lookup, ite_eq_left (hi.trans_le (le_max_right _ _))]
    simp only [reject, hb _ hCov, hq, Option.map_some, Bool.not_false, Option.getD_some]

private theorem reject_prim {check : Oracle → Nat → Bool} (e : Eval check) :
    Primrec₂ (fun s q => reject e 0 s q) := by
  have hAccess : Primrec₂ (fun (x : List Nat × Nat) i => x.1[i]?) :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hr := e.primitive _ hAccess _ (Primrec.snd : Primrec (fun x : List Nat × Nat => x.2))
  exact Primrec.option_getD.comp ((Primrec.option_map₁ Primrec.not).comp hr) (Primrec.const false)

private theorem accept_at_prim {check : Oracle → Nat → Bool} (e : Eval check) :
    Primrec₂ (fun (s : List Nat) (k : Nat) => (List.range k).all
      fun q => !reject e k (s.take k) q) := by
  change Primrec (fun x : List Nat × Nat => (List.range x.2).all
    fun q => !reject e x.2 (x.1.take x.2) q)
  refine Primrec.list_all (Primrec.list_range.comp Primrec.snd) ?_
  change Primrec (fun y : (List Nat × Nat) × Nat =>
    !reject e y.1.2 (y.1.1.take y.1.2) y.2)
  have ht : Primrec (fun y : (List Nat × Nat) × Nat => y.1.1.take y.1.2) :=
    Primrec.list_take.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)
  exact Primrec.not.comp ((reject_prim e).comp ht Primrec.snd)

theorem tree_prim {check : Oracle → Nat → Bool} (e : Eval check) :
    Primrec (AFAnalyticPrefix.accept (reject e)) := by
  unfold AFAnalyticPrefix.accept
  exact Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
    (accept_at_prim e)

theorem tree_computable {check : Oracle → Nat → Bool} (e : Eval check) :
    Computable (AFAnalyticPrefix.accept (reject e)) := (tree_prim e).to_comp

end AFEffectiveOracleEval
