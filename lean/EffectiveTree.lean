import TreeSupport
import Mathlib.Logic.Equiv.List
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Computable prime-labeled tree words

The executable layer uses only integers, rationals, and finite lists. Its
semantic target is the already-defined additive subgroup of rational finitely
supported functions on the descending tree. Labels are parameters, so every
algorithm is uniform in a computable choice of the two interleaved prime families.
-/

namespace AFEffectiveTree

open AFTreeSupport

variable {α : Type*} [Preorder α]

def descending [DecidableLT α] (l : List α) : Bool :=
  decide (l.Pairwise (fun a b ↦ b < a))

theorem descending_correct [DecidableLT α] (l : List α) :
    descending l = true ↔ l.Pairwise (fun a b ↦ b < a) := by simp [descending]

instance [DecidableLT α] [Encodable α] : Encodable (Node α) :=
  inferInstanceAs (Encodable {l : List α // l.Pairwise (fun a b ↦ b < a)})

instance [DecidableEq α] : DecidableEq (Node α) :=
  inferInstanceAs (DecidableEq {l : List α // l.Pairwise (fun a b ↦ b < a)})

abbrev Nonroot (α : Type*) [Preorder α] := {v : Node α // 0 < level v}
abbrev Generator (α : Type*) [Preorder α] := (Node α × ℕ) ⊕ (Nonroot α × ℕ)
abbrev Word (α : Type*) [Preorder α] := List (ℤ × Generator α)

def root : Node α := ⟨[], .nil⟩

/-- Total computable enumeration, even if the input order is empty. -/
def enumerateGenerator [DecidableLT α] [Encodable α] (n : ℕ) : Generator α :=
  (Encodable.decode n).getD (Sum.inl (root, 0))

def enumerateWord [DecidableLT α] [Encodable α] (n : ℕ) : Word α :=
  (Encodable.decode n).getD []

theorem enumerateGenerator_surjective [DecidableLT α] [Encodable α] :
    Function.Surjective (enumerateGenerator (α := α)) :=
  fun v ↦ ⟨Encodable.encode v, by simp [enumerateGenerator]⟩

theorem enumerateWord_surjective [DecidableLT α] [Encodable α] :
    Function.Surjective (enumerateWord (α := α)) :=
  fun w ↦ ⟨Encodable.encode w, by simp [enumerateWord]⟩

/-- Integer multiples of each generator contribute one or two rational entries.
Duplicate coordinates, including duplicates across different terms, are allowed. -/
def termEntries (p : ℕ → ℕ) (t : ℤ × Generator α) : List (Node α × ℚ) :=
  match t with
  | (m, .inl (v, k)) =>
    let q : ℚ := ((p (2 * level v) : ℚ) ^ k)⁻¹
    [(v, m • q)]
  | (m, .inr (v, k)) =>
    let q : ℚ := ((p (2 * level v.val - 1) : ℚ) ^ k)⁻¹
    [(pred v.val, m • q), (v.val, m • q)]

def entries (p : ℕ → ℕ) (w : Word α) : List (Node α × ℚ) :=
  w.flatMap (termEntries p)

def coordinate [DecidableEq α] (l : List (Node α × ℚ)) (v : Node α) : ℚ :=
  (l.map fun z ↦ if z.1 = v then z.2 else 0).sum

private theorem coordinate_append [DecidableEq α] (l r : List (Node α × ℚ)) (v : Node α) :
    coordinate (l ++ r) v = coordinate l v + coordinate r v := by
  simp [coordinate, List.sum_append]

private theorem coordinate_zero_of_absent [DecidableEq α] (l : List (Node α × ℚ)) (v : Node α)
    (h : v ∉ l.map Prod.fst) : coordinate l v = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h' : v ≠ a.1 ∧ v ∉ l.map Prod.fst := by simpa using h
    change (if a.1 = v then a.2 else 0) + coordinate l v = 0
    simp [h'.1.symm, ih h'.2]

/-- Only the coordinates listed in the two words can affect their equality. -/
def equalEntries [DecidableEq α] (l r : List (Node α × ℚ)) : Bool :=
  ((l ++ r).map Prod.fst).all (fun v ↦ decide (coordinate l v = coordinate r v))

def equalWords [DecidableEq α] (p : ℕ → ℕ) (x y : Word α) : Bool :=
  equalEntries (entries p x) (entries p y)

theorem equalEntries_correct [DecidableEq α] (l r : List (Node α × ℚ)) :
    equalEntries l r = true ↔ ∀ v, coordinate l v = coordinate r v := by
  simp only [equalEntries, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : v ∈ (l ++ r).map Prod.fst
  · exact h v hv
  · have h' : v ∉ l.map Prod.fst ∧ v ∉ r.map Prod.fst := by simpa using hv
    rw [coordinate_zero_of_absent _ _ h'.1, coordinate_zero_of_absent _ _ h'.2]

noncomputable def generatorValue (p : ℕ → ℕ) (g : Generator α) : Coords α :=
  match g with
  | .inl (v,k) => vertex p v k
  | .inr (v,k) => edge p v.val k

theorem generatorValue_mem (p : ℕ → ℕ) (g : Generator α) :
    generatorValue p g ∈ generators p := by
  cases g with
  | inl a => exact .inl ⟨a, rfl⟩
  | inr a => exact .inr ⟨a, rfl⟩

theorem enumerated_generator_range [DecidableLT α] [Encodable α] (p : ℕ → ℕ) :
    Set.range (fun n ↦ generatorValue p (enumerateGenerator (α := α) n)) = generators p := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    exact generatorValue_mem _ _
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · obtain ⟨n, hn⟩ := enumerateGenerator_surjective (.inl t)
      exact ⟨n, congrArg (generatorValue p) hn⟩
    · obtain ⟨n, hn⟩ := enumerateGenerator_surjective (.inr t)
      exact ⟨n, congrArg (generatorValue p) hn⟩

noncomputable def eval (p : ℕ → ℕ) (w : Word α) : Coords α :=
  (w.map fun t ↦ t.1 • generatorValue p t.2).sum

private theorem zsmul_apply (m : ℤ) (x : Coords α) (v : Node α) :
    (m • x) v = m • x v := rfl

private theorem coordinate_termEntries [DecidableEq α] (p : ℕ → ℕ)
    (t : ℤ × Generator α) (v : Node α) :
    coordinate (termEntries p t) v = (t.1 • generatorValue p t.2) v := by
  rcases t with ⟨m, ⟨w, k⟩ | ⟨w, k⟩⟩
  · rw [zsmul_apply]
    simp only [termEntries, coordinate, generatorValue, vertex, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finsupp.single_apply]
    split <;> simp_all
  · rw [zsmul_apply]
    simp only [termEntries, coordinate, generatorValue, edge, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply, Finsupp.single_apply, zsmul_eq_mul, mul_add]
    split <;> split <;> simp_all

theorem coordinate_eval [DecidableEq α] (p : ℕ → ℕ) (w : Word α) (v : Node α) :
    coordinate (entries p w) v = eval p w v := by
  induction w with
  | nil => simp [entries, coordinate, eval]
  | cons t w ih =>
    change coordinate (termEntries p t ++ entries p w) v =
      (t.1 • generatorValue p t.2 + eval p w) v
    rw [coordinate_append, Finsupp.add_apply, coordinate_termEntries, ih]

/-- Equality of generator words is decided by the finite rational comparison. -/
theorem equalWords_correct [DecidableEq α] (p : ℕ → ℕ) (x y : Word α) :
    equalWords p x y = true ↔ eval p x = eval p y := by
  simp only [equalWords, equalEntries_correct, coordinate_eval]
  exact ⟨fun h ↦ Finsupp.ext h, fun h v ↦ congrFun (congrArg DFunLike.coe h) v⟩


/-- Given entirely finite data and decidable equality, the relation at natural
indices is the kernel of evaluation of the corresponding words. -/
def equalIndices [DecidableLT α] [DecidableEq α] [Encodable α] (p : ℕ → ℕ) (n m : ℕ) : Bool :=
  equalWords p (enumerateWord (α := α) n) (enumerateWord (α := α) m)

theorem equalIndices_correct [DecidableLT α] [DecidableEq α] [Encodable α]
    (p : ℕ → ℕ) (n m : ℕ) :
    equalIndices (α := α) p n m = true ↔
      eval p (enumerateWord (α := α) n) = eval p (enumerateWord (α := α) m) :=
  equalWords_correct _ _ _

/-- Addition is concatenation; negation changes only the integer coefficients. -/
def negate (w : Word α) : Word α := w.map (fun t ↦ (-t.1, t.2))

@[simp] theorem eval_nil (p : ℕ → ℕ) : eval (α := α) p [] = 0 := rfl

@[simp] theorem eval_append (p : ℕ → ℕ) (x y : Word α) :
    eval p (x ++ y) = eval p x + eval p y := by simp [eval, List.sum_append]

@[simp] theorem eval_negate (p : ℕ → ℕ) (x : Word α) : eval p (negate x) = -eval p x := by
  induction x with
  | nil => simp [negate]
  | cons t x ih =>
    change (-t.1) • generatorValue p t.2 + eval p (negate x) =
      -(t.1 • generatorValue p t.2 + eval p x)
    simp [ih, add_comm]

theorem eval_range (p : ℕ → ℕ) (z : Coords α) :
    (∃ w : Word α, eval p w = z) ↔ z ∈ treeGroup p := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact (treeGroup p).zero_mem
    | cons t w ih =>
      change t.1 • generatorValue p t.2 + eval p w ∈ treeGroup p
      exact (treeGroup p).add_mem
        ((treeGroup p).zsmul_mem (AddSubgroup.subset_closure (generatorValue_mem p t.2)) _) ih
  · intro hz
    refine AddSubgroup.closure_induction (p := fun z _ ↦ ∃ w : Word α, eval p w = z)
      ?_ ?_ ?_ ?_ hz
    · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨[(1, .inl t)], by simp [eval, generatorValue]⟩
      · exact ⟨[(1, .inr t)], by simp [eval, generatorValue]⟩
    · exact ⟨[], rfl⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x ++ y, eval_append _ _ _⟩
    · rintro _ _ ⟨x, rfl⟩
      exact ⟨negate x, eval_negate _ _⟩

noncomputable def indexValue [DecidableLT α] [Encodable α] (p : ℕ → ℕ) (n : ℕ) :
    treeGroup (α := α) p :=
  ⟨eval p (enumerateWord n), (eval_range _ _).mp ⟨_, rfl⟩⟩

theorem indexValue_surjective [DecidableLT α] [Encodable α] (p : ℕ → ℕ) :
    Function.Surjective (indexValue (α := α) p) := by
  intro z
  obtain ⟨w, hw⟩ := (eval_range p z.val).mpr z.property
  obtain ⟨n, hn⟩ := enumerateWord_surjective w
  exact ⟨n, Subtype.ext ((congrArg (eval p) hn).trans hw)⟩

theorem index_kernel_decision [DecidableLT α] [DecidableEq α] [Encodable α]
    (p : ℕ → ℕ) (n m : ℕ) :
    equalIndices (α := α) p n m = true ↔
      indexValue (α := α) p n = indexValue (α := α) p m :=
  (equalIndices_correct _ _ _).trans
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- Algorithms for the named zero, addition and inverse on natural word indices. -/
def indexZero (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] : ℕ :=
  Encodable.encode ([] : Word α)

def indexAdd (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] (n m : ℕ) : ℕ :=
  Encodable.encode (enumerateWord (α := α) n ++ enumerateWord (α := α) m)

def indexNegate (α : Type*) [Preorder α] [DecidableLT α] [Encodable α] (n : ℕ) : ℕ :=
  Encodable.encode (negate (enumerateWord (α := α) n))

private theorem enumerateWord_encode [DecidableLT α] [Encodable α] (w : Word α) :
    enumerateWord (Encodable.encode w) = w := by simp [enumerateWord]

theorem indexZero_correct [DecidableLT α] [Encodable α] (p : ℕ → ℕ) :
    indexValue p (indexZero α) = (0 : treeGroup (α := α) p) := by
  apply Subtype.ext
  change eval p (enumerateWord (indexZero α)) = 0
  rw [indexZero, enumerateWord_encode, eval_nil]

theorem indexAdd_correct [DecidableLT α] [Encodable α] (p : ℕ → ℕ) (n m : ℕ) :
    indexValue (α := α) p (indexAdd α n m) = indexValue p n + indexValue p m := by
  apply Subtype.ext
  change eval p (enumerateWord (indexAdd α n m)) =
    eval p (enumerateWord (α := α) n) + eval p (enumerateWord (α := α) m)
  rw [indexAdd, enumerateWord_encode, eval_append]

theorem indexNegate_correct [DecidableLT α] [Encodable α] (p : ℕ → ℕ) (n : ℕ) :
    indexValue (α := α) p (indexNegate α n) = -indexValue p n := by
  apply Subtype.ext
  change eval p (enumerateWord (indexNegate α n)) = -eval p (enumerateWord (α := α) n)
  rw [indexNegate, enumerateWord_encode, eval_negate]

/-- An explicit primitive-recursive sequence of distinct primes. The growth is
large; the rest of the algorithm accepts any computable choice of labels. -/
def primeLabels : ℕ → ℕ
  | 0 => 2
  | n + 1 => (Nat.factorial (primeLabels n) + 1).minFac

private theorem euclid_fresh (n : ℕ) :
    n < (Nat.factorial n + 1).minFac ∧ Nat.Prime ((Nat.factorial n + 1).minFac) := by
  have hp : Nat.Prime ((Nat.factorial n + 1).minFac) :=
    Nat.minFac_prime (by have := Nat.factorial_pos n; omega)
  refine ⟨Nat.lt_of_not_ge (fun h ↦ ?_), hp⟩
  have hd := Nat.dvd_factorial hp.pos h
  have hd1 : (Nat.factorial n + 1).minFac ∣ 1 :=
    (Nat.dvd_add_iff_right hd).mpr (Nat.minFac_dvd (Nat.factorial n + 1))
  exact hp.not_dvd_one hd1

theorem primeLabels_isPrime (n : ℕ) : Nat.Prime (primeLabels n) := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact (euclid_fresh (primeLabels n)).2

theorem primeLabels_strictMono : StrictMono primeLabels :=
  strictMono_nat_of_lt_succ (fun n ↦ (euclid_fresh (primeLabels n)).1)

theorem vertex_edge_primeLabels_ne (v e : ℕ) (he : 0 < e) :
    primeLabels (2 * v) ≠ primeLabels (2 * e - 1) := by
  intro h
  have := primeLabels_strictMono.injective h
  omega

-- Check repeated-coordinate cancellation, including both ends of an edge.
def testPoint : Node ℕ := ⟨[3], by decide⟩
def testEdge : Generator ℕ := .inr (⟨testPoint, by decide⟩, 1)
def testVertex (v : Node ℕ) : Generator ℕ := .inl (v, 0)

#guard descending [4, 3, 0]
#guard !(descending [4, 3, 3])
#guard equalWords primeLabels [(3, testEdge)] [(1, testVertex root), (1, testVertex testPoint)]
#guard !(equalWords primeLabels [(3, testEdge)] [(1, testVertex testPoint)])
#guard equalWords primeLabels [(3, testEdge), (-3, testEdge)] []
#guard equalIndices (α := ℕ) primeLabels (Encodable.encode ([(3, testEdge)] : Word ℕ))
  (Encodable.encode ([(1, testVertex root), (1, testVertex testPoint)] : Word ℕ))

#print axioms descending_correct
#print axioms enumerateGenerator_surjective
#print axioms enumerateWord_surjective
#print axioms enumerated_generator_range
#print axioms equalWords_correct
#print axioms eval_range
#print axioms indexValue_surjective
#print axioms index_kernel_decision
#print axioms indexZero_correct
#print axioms indexAdd_correct
#print axioms indexNegate_correct
#print axioms primeLabels_isPrime
#print axioms primeLabels_strictMono
#print axioms vertex_edge_primeLabels_ne

end AFEffectiveTree
