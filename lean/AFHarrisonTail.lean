import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.Lex
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Encodable

/-! Ordinal-tail absorption under the exact addition-closure hypothesis
used for the Harrison leading cell. -/
namespace AFHarrisonTail

open scoped Ordinal

/-- Addition closure below `κ` makes every shorter left tail absorbable. -/
theorem absorb_add {κ γ : Ordinal} (hγ : γ < κ)
    (hκ : ∀ ⦃a b : Ordinal⦄, a < κ → b < κ → a + b < κ) :
    γ + κ = κ := by
  apply le_antisymm
  · exact (Ordinal.add_le_iff hγ.pos.ne').2 (fun _ hb => hκ hγ hb)
  · calc
      κ = 0 + κ := (zero_add κ).symm
      _ ≤ γ + κ := add_le_add_left (show (0 : Ordinal) ≤ γ from bot_le) κ

/-- The next leading cell can absorb an explicit lexicographically preceding ordinal tail. -/
theorem absorb_orderIso {κ γ : Ordinal} (hγ : γ < κ)
    (hκ : ∀ ⦃a b : Ordinal⦄, a < κ → b < κ → a + b < κ) :
    Nonempty ((γ.ToType ⊕ₗ κ.ToType) ≃o κ.ToType) := by
  have htype : typeLT (γ.ToType ⊕ₗ κ.ToType) = typeLT κ.ToType := by
    simpa only [Ordinal.type_lt_sum_lex, Ordinal.type_toType] using absorb_add hγ hκ
  obtain ⟨e⟩ := Ordinal.type_eq.mp htype
  exact ⟨OrderIso.ofRelIsoLT e⟩

universe u

/-- The ordinal-free index η+1+η+1+... after moving each short tail. -/
abbrev SepIndex (η : Type u) := ℕ ×ₗ (η ⊕ₗ Unit)

section SeparatorIndex
variable {η : Type u} [LinearOrder η]

private theorem inner_has_lower [NoMinOrder η] [Nonempty η] (b : η ⊕ₗ Unit) :
    ∃ a : η ⊕ₗ Unit, a < b := by
  rcases b with b | b
  · obtain ⟨a, ha⟩ := exists_lt b
    exact ⟨toLex (Sum.inl a), Sum.Lex.inl_lt_inl_iff.mpr ha⟩
  · obtain ⟨a⟩ := ‹Nonempty η›
    exact ⟨toLex (Sum.inl a), Sum.Lex.inl_lt_inr _ _⟩

instance [NoMinOrder η] [Nonempty η] : NoMinOrder (SepIndex η) := by
  constructor
  rintro ⟨n,b⟩
  obtain ⟨a, ha⟩ := inner_has_lower b
  exact ⟨toLex (n,a), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, ha⟩)⟩

instance : NoMaxOrder (SepIndex η) := by
  constructor
  rintro ⟨n,b⟩
  exact ⟨toLex (n+1,toLex (Sum.inr ())), Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self n))⟩

instance [NoMinOrder η] [NoMaxOrder η] [DenselyOrdered η] [Nonempty η] :
    DenselyOrdered (SepIndex η) := by
  constructor
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  rcases Prod.Lex.toLex_lt_toLex.mp h with hnm | ⟨rfl, hab⟩
  · obtain ⟨c, hc⟩ := inner_has_lower b
    exact ⟨toLex (m,c), Prod.Lex.toLex_lt_toLex.mpr (Or.inl hnm),
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hc⟩)⟩
  · rcases a with a | a <;> rcases b with b | b
    · obtain ⟨c, hac, hcb⟩ := exists_between (Sum.Lex.inl_lt_inl_iff.mp hab)
      exact ⟨toLex (n,toLex (Sum.inl c)),
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr hac⟩),
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr hcb⟩)⟩
    · obtain ⟨c, hac⟩ := exists_gt a
      exact ⟨toLex (n,toLex (Sum.inl c)),
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr hac⟩),
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩)⟩
    · exact (Sum.Lex.not_inr_lt_inl hab).elim
    · cases a
      cases b
      exact (lt_irrefl _ hab).elim

/-- Cantor's theorem identifies the countable dense separator index with the original dense order. -/
theorem sepIndex_orderIso [Countable η] [NoMinOrder η] [NoMaxOrder η]
    [DenselyOrdered η] [Nonempty η] : Nonempty (SepIndex η ≃o η) := by
  let _ : Nonempty (SepIndex η) := ⟨toLex (0, toLex (Sum.inr ()))⟩
  let _ : Countable (SepIndex η) := (inferInstance : Countable (ℕ × (η ⊕ Unit)))
  exact Order.iso_of_countable_dense (SepIndex η) η

end SeparatorIndex

section Regroup
variable {K L G : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder G]

private abbrev Before (K L G : Type u) := ℕ ×ₗ (K ⊕ₗ (L ⊕ₗ G))
private abbrev After (K L G : Type u) := K ⊕ₗ (ℕ ×ₗ (L ⊕ₗ (G ⊕ₗ K)))

private def shift : Before K L G → After K L G
  | (0, .inl k) => toLex (Sum.inl k)
  | (n+1, .inl k) => toLex (Sum.inr (toLex (n, toLex (Sum.inr (toLex (Sum.inr k))))))
  | (n, .inr (.inl l)) => toLex (Sum.inr (toLex (n, toLex (Sum.inl l))))
  | (n, .inr (.inr g)) => toLex (Sum.inr (toLex (n, toLex (Sum.inr (toLex (Sum.inl g))))))

omit [LinearOrder K] [LinearOrder L] [LinearOrder G] in
private theorem shift_surjective : Function.Surjective (shift : Before K L G → After K L G) := by
  rintro (k | ⟨n, l | g | k⟩)
  · exact ⟨toLex (0, toLex (Sum.inl k)), rfl⟩
  · exact ⟨toLex (n, toLex (Sum.inr (toLex (Sum.inl l)))), by cases n <;> rfl⟩
  · exact ⟨toLex (n, toLex (Sum.inr (toLex (Sum.inr g)))), by cases n <;> rfl⟩
  · exact ⟨toLex (n+1, toLex (Sum.inl k)), rfl⟩

private def srcK (n : ℕ) (k : K) : Before K L G :=
  toLex (n, toLex (Sum.inl k))

private def srcL (n : ℕ) (l : L) : Before K L G :=
  toLex (n, toLex (Sum.inr (toLex (Sum.inl l))))

private def srcG (n : ℕ) (g : G) : Before K L G :=
  toLex (n, toLex (Sum.inr (toLex (Sum.inr g))))

omit [LinearOrder K] [LinearOrder L] [LinearOrder G] in
private theorem sourceCases (x : Before K L G) :
    (∃ n k, x = srcK n k) ∨ (∃ n l, x = srcL n l) ∨ (∃ n g, x = srcG n g) := by
  rcases x with ⟨n,k | l | g⟩
  · exact Or.inl ⟨n,k,rfl⟩
  · exact Or.inr (Or.inl ⟨n,l,rfl⟩)
  · exact Or.inr (Or.inr ⟨n,g,rfl⟩)

omit [LinearOrder K] [LinearOrder L] [LinearOrder G] in
private theorem shift_srcK_zero (k : K) :
    shift (srcK (L := L) (G := G) 0 k) = toLex (Sum.inl k) := rfl

omit [LinearOrder K] [LinearOrder L] [LinearOrder G] in
private theorem shift_srcK_succ (n : ℕ) (k : K) :
    shift (srcK (L := L) (G := G) (n+1) k) =
      toLex (Sum.inr (toLex (n, toLex (Sum.inr (toLex (Sum.inr k)))))) := rfl

omit [LinearOrder K] [LinearOrder L] [LinearOrder G] in
private theorem shift_srcL (n : ℕ) (l : L) :
    shift (srcL (K := K) (G := G) n l) = toLex (Sum.inr (toLex (n, toLex (Sum.inl l)))) := by
  cases n <;> rfl

omit [LinearOrder K] [LinearOrder L] [LinearOrder G] in
private theorem shift_srcG (n : ℕ) (g : G) :
    shift (srcG (K := K) (L := L) n g) =
      toLex (Sum.inr (toLex (n, toLex (Sum.inr (toLex (Sum.inl g)))))) := by
  cases n <;> rfl

private theorem shift_strictMono : StrictMono (shift : Before K L G → After K L G) := by
  intro x y h
  rcases sourceCases x with ⟨n,k,rfl⟩ | ⟨n,l,rfl⟩ | ⟨n,g,rfl⟩
  all_goals rcases sourceCases y with ⟨m,k',rfl⟩ | ⟨m,l',rfl⟩ | ⟨m,g',rfl⟩
  all_goals cases n <;> cases m
  all_goals simp only [shift_srcK_zero, shift_srcK_succ, shift_srcL, shift_srcG]
  all_goals simp [srcK, srcL, srcG, Prod.Lex.toLex_lt_toLex] at h ⊢
  all_goals omega

/-- In an ω-sequence of three-cell blocks, keep the first leading cell and
regroup each final `G` cell with the following leading `K` cell. -/
noncomputable def shift_tail :
    (ℕ ×ₗ (K ⊕ₗ (L ⊕ₗ G))) ≃o (K ⊕ₗ (ℕ ×ₗ (L ⊕ₗ (G ⊕ₗ K)))) :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono shift shift_strictMono) shift_surjective

end Regroup

/-- The lexicographic cell model of an ordinal block followed by dense many
copies of that same ordinal. -/
abbrev HarrisonCells (κ : Ordinal.{u}) (η : Type u) :=
  (PUnit.{1} ⊕ₗ η) ×ₗ κ.ToType

/-- Harrison-tail absorption: `((κ·(1+η)+γ)·ω)` has the same order type
as `κ·(1+η)`, interpreted as lexicographic sums of order types. -/
theorem harrison_tail_orderIso {κ γ : Ordinal.{u}} {η : Type u}
    [LinearOrder η] [Countable η] [NoMinOrder η] [NoMaxOrder η]
    [DenselyOrdered η] [Nonempty η] (hγ : γ < κ)
    (hκ : ∀ ⦃a b : Ordinal.{u}⦄, a < κ → b < κ → a + b < κ) :
    Nonempty ((ℕ ×ₗ (HarrisonCells κ η ⊕ₗ γ.ToType)) ≃o HarrisonCells κ η) := by
  obtain ⟨e⟩ := absorb_orderIso hγ hκ
  obtain ⟨i⟩ := sepIndex_orderIso (η := η)
  let K := κ.ToType
  let G := γ.ToType
  let L := η ×ₗ K
  let d : HarrisonCells κ η ≃o (PUnit ×ₗ K) ⊕ₗ L :=
    Prod.Lex.sumLexProdLexDistrib PUnit η K
  let u : (PUnit ×ₗ K) ≃o K := Prod.Lex.uniqueProd PUnit K
  let pre : (HarrisonCells κ η ⊕ₗ G) ≃o (K ⊕ₗ L ⊕ₗ G) :=
    (OrderIso.sumLexCongr (d.trans (OrderIso.sumLexCongr u (.refl L))) (.refl G)).trans
      (OrderIso.sumLexAssoc K L G)
  let v : (Unit ×ₗ K) ≃o K := Prod.Lex.uniqueProd Unit K
  let cells : (L ⊕ₗ (G ⊕ₗ K)) ≃o ((η ⊕ₗ Unit) ×ₗ K) :=
    (OrderIso.sumLexCongr (.refl L) (e.trans v.symm)).trans
      (Prod.Lex.sumLexProdLexDistrib η Unit K).symm
  let regrouped : (ℕ ×ₗ (L ⊕ₗ (G ⊕ₗ K))) ≃o L :=
    (Prod.Lex.prodLexCongr (.refl ℕ) cells).trans
      ((Prod.Lex.prodLexAssoc ℕ (η ⊕ₗ Unit) K).symm.trans
        (Prod.Lex.prodLexCongr i (.refl K)))
  exact ⟨(Prod.Lex.prodLexCongr (.refl ℕ) pre).trans
    (shift_tail.trans ((OrderIso.sumLexCongr u.symm regrouped).trans d.symm))⟩

/-- The rational specialization uses exactly the usual Harrison cell order. -/
theorem rat_harrison_tail_orderIso {κ γ : Ordinal.{0}} (hγ : γ < κ)
    (hκ : ∀ ⦃a b : Ordinal.{0}⦄, a < κ → b < κ → a + b < κ) :
    Nonempty ((ℕ ×ₗ (HarrisonCells κ ℚ ⊕ₗ γ.ToType)) ≃o HarrisonCells κ ℚ) :=
  harrison_tail_orderIso hγ hκ

end AFHarrisonTail

#print axioms AFHarrisonTail.absorb_add
#print axioms AFHarrisonTail.absorb_orderIso

#print axioms AFHarrisonTail.sepIndex_orderIso

#print axioms AFHarrisonTail.shift_tail

#print axioms AFHarrisonTail.harrison_tail_orderIso
#print axioms AFHarrisonTail.rat_harrison_tail_orderIso
