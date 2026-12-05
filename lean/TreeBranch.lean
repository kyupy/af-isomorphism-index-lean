import TreeHeight

/-! The purely group-theoretic criterion for an infinite branch.
The initial element must be nonzero: the zero sequence would otherwise
satisfy every divisibility condition. -/
namespace AFPrimeObstruction
noncomputable section

def Height {A : Type*} [AddCommGroup A] (p : ℕ) (x : A) : Prop :=
  ∀ n : ℕ, ∃ y : A, (p^n) • y = x

theorem height_subtype {A : Type*} [AddCommGroup A] {G : AddSubgroup A}
    {p : ℕ} {x : G} : Height p x ↔ InfiniteHeight G p (x : A) := by
  constructor
  · intro h n
    obtain ⟨y, hy⟩ := h n
    exact ⟨y, y.property, congrArg Subtype.val hy⟩
  · intro h n
    obtain ⟨y, hy, he⟩ := h n
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- Intrinsic countable divisibility pattern, with nontrivial start. -/
def HasChain (P : PrimeTags) (A : Type*) [AddCommGroup A] : Prop :=
  ∃ g : ℕ → A, g 0 ≠ 0 ∧
    (∀ n, Height (P.tag (2*n)) (g n)) ∧
    ∀ n, Height (P.tag (2*n+1)) (g n + g (n+1))

theorem Height.map {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : ℕ} {x : A}
    (h : Height p x) (f : A →+ B) : Height p (f x) := by
  intro n
  obtain ⟨y, he⟩ := h n
  exact ⟨f y, by simpa using congrArg f he⟩

theorem HasChain.map {A B : Type*} [AddCommGroup A] [AddCommGroup B] {P : PrimeTags}
    (h : HasChain P A) (f : A →+ B) (hf : Function.Injective f) : HasChain P B := by
  obtain ⟨g, h0, hv, he⟩ := h
  refine ⟨fun n => f (g n), fun hz => h0 (hf (hz.trans f.map_zero.symm)),
    fun n => (hv n).map f, fun n => ?_⟩
  simpa using (he n).map f

variable {V : Type*} (T : Grading V) (P : PrimeTags)

def Grading.HasPath (T : Grading V) : Prop :=
  ∃ b : ℕ → V, (∀ n, T.depth (b n) = n) ∧ ∀ n, T.parent (b (n+1)) = b n

private theorem rescale {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (q^k) • unitFrac q k = 1 := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  simp [nsmul_eq_mul, unitFrac, hq']

theorem vertex_height (v : V) :
    InfiniteHeight (treeGroup T P) (P.tag (2*T.depth v)) (Finsupp.single v 1) := by
  intro k
  exact ⟨_, AddSubgroup.subset_closure (Atom.vertex (T := T) (P := P) v k),
    by rw [Finsupp.smul_single, rescale (P.prime _)]⟩

theorem edge_height (v : V) (hp : 0 < T.depth v) :
    InfiniteHeight (treeGroup T P) (P.tag (2*T.depth v-1))
      (Finsupp.single (T.parent v) 1 + Finsupp.single v 1) := by
  intro k
  exact ⟨_, AddSubgroup.subset_closure (Atom.edge (T := T) (P := P) v hp k),
    by simp only [nsmul_add, Finsupp.smul_single, rescale (P.prime _)]⟩

/-- Traversing a path gives an intrinsic group-theoretic chain. -/
theorem chain_of_path (h : T.HasPath) : HasChain P (treeGroup T P) := by
  obtain ⟨b, hd, hpar⟩ := h
  have hmem (n : ℕ) : Finsupp.single (b n) (1 : ℚ) ∈ treeGroup T P := by
    obtain ⟨y, hy, he⟩ := vertex_height T P (b n) 0
    simpa using he ▸ (treeGroup T P).nsmul_mem hy ((P.tag (2*T.depth (b n)))^0)
  let g (n : ℕ) : treeGroup T P := ⟨_, hmem n⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro he
    have hv : Finsupp.single (b 0) (1 : ℚ) = 0 := congrArg Subtype.val he
    exact one_ne_zero (Finsupp.single_eq_zero.mp hv)
  · intro n
    apply height_subtype.mpr
    simpa [hd] using vertex_height T P (b n)
  · intro n
    apply height_subtype.mpr
    have hp : 0 < T.depth (b (n+1)) := by rw [hd]; omega
    have htag : 2*T.depth (b (n+1))-1 = 2*n+1 := by rw [hd]; omega
    change InfiniteHeight (treeGroup T P) (P.tag (2*n+1))
      (Finsupp.single (b n) 1 + Finsupp.single (b (n+1)) 1)
    simpa only [htag, hpar] using edge_height T P (b (n+1)) hp

/-- Conversely nonzero mass always propagates to a child at the next level. -/
theorem path_of_chain (h : HasChain P (treeGroup T P)) : T.HasPath := by
  classical
  obtain ⟨g, h0, hv, he⟩ := h
  let x (n : ℕ) : V →₀ ℚ := g n
  have hl (n : ℕ) {v : V} (hnz : x n v ≠ 0) : T.depth v = n :=
    even_support T P (height_subtype.mp (hv n)) hnz
  have start : x 0 ≠ 0 := fun hz => h0 (Subtype.ext hz)
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp start
  let S (n : ℕ) := {v : V // x n v ≠ 0}
  have next (n : ℕ) (s : S n) : ∃ t : S (n+1), T.parent t.val = s.val := by
    have hd : T.depth s.val = n := hl n s.property
    have hskip : x (n+1) s.val = 0 := by
      by_contra hne
      have := hl (n+1) hne
      omega
    have hnz : (x n + x (n+1)) s.val ≠ 0 := by simp [hskip, s.property]
    obtain ⟨t, hch, ht⟩ := odd_child T P (height_subtype.mp (he n)) hd hnz
    have hd1 := T.depth_parent t hch.1
    rw [hch.2, hd] at hd1
    have hskip' : x n t = 0 := by
      by_contra hne
      have := hl n hne
      omega
    have ht' : (x n + x (n+1)) t ≠ 0 := ht
    exact ⟨⟨t, by simpa [hskip'] using ht'⟩, hch.2⟩
  let seq : (n : ℕ) → S n := Nat.rec ⟨a, ha⟩ (fun n s => (next n s).choose)
  exact ⟨fun n => (seq n).val, fun n => hl n (seq n).property,
    fun n => (next n (seq n)).choose_spec⟩

theorem branch_iff_chain : T.HasPath ↔ HasChain P (treeGroup T P) :=
  ⟨chain_of_path T P, path_of_chain T P⟩

/-- A group from a system with a path cannot even inject additively into
a group from a pathless system; abstract group isomorphism is thereby excluded. -/
theorem no_injection_into_pathless {W : Type*} (U : Grading W) (hT : T.HasPath)
    (hU : ¬U.HasPath) (f : treeGroup T P →+ treeGroup U P) : ¬Function.Injective f :=
  fun hf => hU (path_of_chain U P ((chain_of_path T P hT).map f hf))

end
end AFPrimeObstruction
