import EffectivePadding
import RecoveredAmbientNames

/-! Uniform natural names for the computed AF completion of a genuinely
supplied family of Boolean order programs. Correctness is proof-only.
The tree-to-order construction and TM-index extraction are external. -/
namespace AFRecoveredUniformFamily

open AFDenseStageCode AFRecoveredAmbientNames AFExecutablePresentation
open scoped Matrix.Norms.L2Operator

structure OrderProgram where
  accepts : ℕ → Bool
  before : ℕ → ℕ → Bool

variable (P : OrderProgram)

structure Point where
  index : ℕ
  valid : P.accepts index = true
  deriving DecidableEq

structure Correct : Prop where
  irrefl (a : Point P) : P.before a.index a.index ≠ true
  trans (a b c : Point P) : P.before a.index b.index = true →
    P.before b.index c.index = true → P.before a.index c.index = true
  trichotomous (a b : Point P) :
    P.before a.index b.index = true ∨ a = b ∨ P.before b.index a.index = true

def parsePoint (a : ℕ) : Option (Point P) :=
  if h : P.accepts a = true then some ⟨a,h⟩ else none

theorem parsePoint_at (a : Point P) : parsePoint P a.index = some a := by
  cases a
  simp [parsePoint, *]

instance : Encodable (Point P) :=
  ⟨Point.index, parsePoint P, parsePoint_at P⟩

private def LT' (a b : Point P) : Prop := P.before a.index b.index = true
private def LE' (a b : Point P) : Prop := a = b ∨ LT' P a b

private theorem asym (h : Correct P) {a b : Point P} (hab : LT' P a b)
    (hba : LT' P b a) : False :=
  h.irrefl a (h.trans a b a hab hba)

instance [h : Fact (Correct P)] : LinearOrder (Point P) where
  le := LE' P
  lt := LT' P
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (h.out.trans a b c hab hbc)
  le_antisymm a b hab hba := by
    rcases hab with he | hab
    · exact he
    rcases hba with he | hba
    · exact he.symm
    exact (asym P h.out hab hba).elim
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (he | hba)
      · subst b
        exact h.out.irrefl a hab
      · exact asym P h.out hab hba
    · rintro ⟨(he | hab), hn⟩
      · exact (hn (Or.inl he.symm)).elim
      · exact hab
  le_total a b := by
    rcases h.out.trichotomous a b with hab | he | hba
    · exact Or.inl (Or.inr hab)
    · exact Or.inl (Or.inl he)
    · exact Or.inr (Or.inr hba)
  toDecidableLE a b := inferInstanceAs (Decidable (a = b ∨ P.before a.index b.index = true))
  toDecidableLT a b := inferInstanceAs (Decidable (P.before a.index b.index = true))
  toDecidableEq := inferInstance

structure Family where
  program : ℕ → OrderProgram
  correct : ∀ e, Correct (program e)

variable (F : Family)
instance (e : ℕ) : Fact (Correct (F.program e)) := ⟨F.correct e⟩

abbrev Input (e : ℕ) := Point (F.program e)
abbrev Pad (e : ℕ) := AFEffectivePadding.Padded (Input F e)
abbrev labels : ℕ → ℕ := AFEffectiveTree.primeLabels
abbrev Algebra (e : ℕ) := AFScheduledMatrix.ComputedAF (Pad F e) labels
abbrev Name (e : ℕ) := Symbol (Pad F e) labels

def stage (e n : ℕ) : AFStageExtension.StageCode :=
  AFBasisAvailability.computedStage (Pad F e) labels n
def transition (e n : ℕ) : Packet := packet (Pad F e) labels n
def parse (e n : ℕ) : Option (Name F e) := parseSymbol (Pad F e) labels n
def encode (e : ℕ) (x : Name F e) : ℕ := symbolCode (Pad F e) labels x

def compare (e a b : ℕ) : Option Bool :=
  (parse F e a).bind fun x ↦ (parse F e b).map fun y ↦ symbolEq (Pad F e) labels x y

noncomputable def decodeValue (e n : ℕ) : Option (Algebra F e) :=
  (parse F e n).map (denote (Pad F e) labels)

theorem decode_roundtrip (e : ℕ) (x : Name F e) :
    decodeValue F e (encode F e x) = some (denote (Pad F e) labels x) :=
  AFRecoveredAmbientNames.decode_roundtrip (Pad F e) labels x

theorem all_names_dense (e : ℕ) :
    Dense {z : Algebra F e | ∃ n, decodeValue F e n = some z} := by
  have h : Set.range (denote (Pad F e) labels) ⊆
      {z : Algebra F e | ∃ n, decodeValue F e n = some z} := by
    rintro z ⟨x,rfl⟩
    exact ⟨encode F e x, decode_roundtrip F e x⟩
  exact (show Dense (Set.range (denote (Pad F e) labels)) from
    denote_dense (Pad F e) labels).mono h

theorem compare_exact (e a b : ℕ) :
    compare F e a b = some true ↔
      ∃ z, decodeValue F e a = some z ∧ decodeValue F e b = some z := by
  cases ha : parse F e a <;> cases hb : parse F e b
  · simp [compare, decodeValue, ha, hb]
  · simp [compare, decodeValue, ha, hb]
  · simp [compare, decodeValue, ha, hb]
  · rename_i x y
    simp only [compare, decodeValue, ha, hb, Option.bind_some, Option.map_some,
      Option.some.injEq, ← denote_eq_iff]
    exact ⟨fun h ↦ ⟨_,h,rfl⟩, fun ⟨_,hx,hy⟩ ↦ hx.trans hy.symm⟩

end AFRecoveredUniformFamily

#print axioms AFRecoveredUniformFamily.decode_roundtrip
#print axioms AFRecoveredUniformFamily.all_names_dense
#print axioms AFRecoveredUniformFamily.compare_exact
