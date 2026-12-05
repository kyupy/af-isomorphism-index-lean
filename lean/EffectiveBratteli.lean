import BratteliStages
import EffectiveScaled
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Complete finite search for a tracial Bratteli triangle

The input comprises dimensions, rational rank-one weights, a fixed second
leg, and a specified composite. We seek an injective, unital first leg
whose multiplicity matrix has those rational pullback weights and commutes
with the second leg. No abstract lift, existence of a chain, or back-and-forth
realization is used by the search.
-/

namespace AFEffectiveBratteli

open Matrix

/-- Enumerate vectors with all entries drawn from an explicit finite alphabet. -/
def vectors {A : Type*} (alphabet : List A) : (n : ℕ) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n + 1 => alphabet.flatMap (fun x ↦ (vectors alphabet n).map (Fin.cons x))

theorem mem_vectors {A : Type*} (alphabet : List A) {n : ℕ} (v : Fin n → A)
    (h : ∀ i, v i ∈ alphabet) : v ∈ vectors alphabet n := by
  induction n with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact i.elim0
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨v 0, h 0, List.mem_map.mpr ⟨Fin.tail v, ih _ (fun i ↦ h i.succ), ?_⟩⟩
    exact Fin.cons_self_tail v

abbrev Mult (rows cols : ℕ) := Matrix (Fin rows) (Fin cols) ℕ

def matrices (bound rows cols : ℕ) : List (Mult rows cols) :=
  (vectors (vectors (List.finRange bound) cols) rows).map
    (fun v ↦ Matrix.of (fun j i ↦ (v j i).val))

theorem mem_matrices {bound rows cols : ℕ} (m : Mult rows cols)
    (h : ∀ j i, m j i < bound) : m ∈ matrices bound rows cols := by
  refine List.mem_map.mpr ⟨fun j i ↦ ⟨m j i, h j i⟩, ?_, rfl⟩
  exact mem_vectors _ _ (fun _ ↦ mem_vectors _ _ (fun _ ↦ List.mem_finRange _))

structure Problem (r s t : ℕ) where
  sourceDims : Fin r → ℕ
  middleDims : Fin s → ℕ
  sourceWeights : Fin r → ℚ
  middleWeights : Fin s → ℚ
  later : Mult t s
  composite : Mult t r

variable {r s t : ℕ}

/-- A natural-number matrix is positive as a map on the standard positive
cones. The final condition additionally rules out vanishing source columns. -/
def Valid (p : Problem r s t) (m : Mult s r) : Prop :=
  AFBratteli.UnitalDims p.sourceDims p.middleDims m ∧
    AFBratteli.pullWeights m p.middleWeights = p.sourceWeights ∧
    p.later * m = p.composite ∧
    ∀ i, ∃ j, 0 < m j i

instance (p : Problem r s t) (m : Mult s r) : Decidable (Valid p m) := by
  unfold Valid AFBratteli.UnitalDims
  infer_instance

def good (p : Problem r s t) (m : Mult s r) : Bool := decide (Valid p m)

theorem good_iff (p : Problem r s t) (m : Mult s r) :
    good p m = true ↔ Valid p m := by simp [good]

/-- Since any actual matrix must send the source dimension vector to the
middle dimensions, no single entry can exceed its own row's middle size. -/
theorem coefficient_bound {p : Problem r s t} {m : Mult s r}
    (hp : ∀ i, 0 < p.sourceDims i)
    (h : AFBratteli.UnitalDims p.sourceDims p.middleDims m) (j : Fin s) (i : Fin r) :
    m j i ≤ p.middleDims j := by
  have e := congrFun h j
  change (∑ i, m j i * p.sourceDims i) = p.middleDims j at e
  rw [← e]
  calc
    m j i ≤ m j i * p.sourceDims i := Nat.le_mul_of_pos_right _ (hp i)
    _ ≤ ∑ k, m j k * p.sourceDims k :=
      Finset.single_le_sum (f := fun k ↦ m j k * p.sourceDims k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Global enumeration bound, one larger than the largest possible entry.
The sum gives a convenient computable upper bound uniform also in empty ranks. -/
def bound (p : Problem r s t) : ℕ := (∑ j, p.middleDims j) + 1

theorem valid_mem_matrices {p : Problem r s t} {m : Mult s r}
    (hp : ∀ i, 0 < p.sourceDims i) (h : Valid p m) :
    m ∈ matrices (bound p) s r := by
  apply mem_matrices
  intro j i
  have hj : p.middleDims j ≤ ∑ k, p.middleDims k :=
    Finset.single_le_sum (f := p.middleDims) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  exact Nat.lt_succ_of_le ((coefficient_bound hp h.1 j i).trans hj)

/-- Complete finite search for the first leg, when source dimensions are positive. -/
def search (p : Problem r s t) : Option (Mult s r) :=
  (matrices (bound p) s r).find? (good p)

theorem search_sound {p : Problem r s t} {m : Mult s r} (h : search p = some m) :
    Valid p m :=
  (good_iff _ _).mp (List.find?_some h)

theorem search_none_iff {p : Problem r s t} (hp : ∀ i, 0 < p.sourceDims i) :
    search p = none ↔ ¬∃ m, Valid p m := by
  rw [search, List.find?_eq_none]
  exact ⟨fun h ⟨m, hm⟩ ↦ h m (valid_mem_matrices hp hm) ((good_iff _ _).mpr hm),
    fun h m _ hm ↦ h ⟨m, (good_iff _ _).mp hm⟩⟩

theorem search_exists_iff {p : Problem r s t} (hp : ∀ i, 0 < p.sourceDims i) :
    (∃ m, search p = some m) ↔ ∃ m, Valid p m := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, search_sound hm⟩, fun h ↦ ?_⟩
  cases hs : search p with
  | none => exact ((search_none_iff hp).mp hs h).elim
  | some m => exact ⟨m, rfl⟩

/-- Invalid input and a valid input with no factorization are different results. -/
def checkedSearch (p : Problem r s t) : Option (Option (Mult s r)) :=
  if ∀ i, 0 < p.sourceDims i then some (search p) else none

theorem checked_invalid_iff (p : Problem r s t) :
    checkedSearch p = none ↔ ¬ (∀ i, 0 < p.sourceDims i) := by
  by_cases h : ∀ i, 0 < p.sourceDims i <;> simp [checkedSearch, h]

theorem checked_unsat_iff (p : Problem r s t) :
    checkedSearch p = some none ↔ (∀ i, 0 < p.sourceDims i) ∧ ¬∃ m, Valid p m := by
  by_cases h : ∀ i, 0 < p.sourceDims i
  · rw [checkedSearch, ite_eq_left h, Option.some.injEq]
    exact (search_none_iff h).trans ⟨And.intro h, And.right⟩
  · simp [checkedSearch, h]

/-- A successful certificate directly supplies the existing abstract lift
interface without searching over complex matrices. -/
noncomputable def liftFound {p : Problem r s t} {m : Mult s r}
    (h : search p = some m) : AFBratteli.Stage p.sourceDims →⋆ₐ[ℂ] AFBratteli.Stage p.middleDims :=
  AFBratteli.lift (search_sound h).1

theorem liftFound_injective {p : Problem r s t} {m : Mult s r}
    (h : search p = some m) : Function.Injective (liftFound h) :=
  AFBratteli.lift_injective (search_sound h).1 (search_sound h).2.2.2


/-- The same finite bound is complete with any extra decidable equation. -/
def searchWith (p : Problem r s t) (extra : Mult s r → Bool) : Option (Mult s r) :=
  (matrices (bound p) s r).find? (fun m ↦ good p m && extra m)

theorem searchWith_sound {p : Problem r s t} {extra : Mult s r → Bool} {m : Mult s r}
    (h : searchWith p extra = some m) : Valid p m ∧ extra m = true := by
  have e : (good p m && extra m) = true := List.find?_some (p := fun m ↦ good p m && extra m) h
  simp only [Bool.and_eq_true] at e
  exact ⟨(good_iff _ _).mp e.1, e.2⟩

theorem searchWith_none_iff {p : Problem r s t} (extra : Mult s r → Bool)
    (hp : ∀ i, 0 < p.sourceDims i) :
    searchWith p extra = none ↔ ¬∃ m, Valid p m ∧ extra m = true := by
  rw [searchWith, List.find?_eq_none]
  simp only [Bool.and_eq_true, good_iff]
  exact ⟨fun h ⟨m, hm, he⟩ ↦ h m (valid_mem_matrices hp hm) ⟨hm, he⟩,
    fun h m _ hm ↦ h ⟨m, hm⟩⟩

section Ambient
open AFEffectiveScaled
variable (α : Type*) [Preorder α] [DecidableLT α] [Encodable α]

def scaleCode (c : ℕ) : ℕ → ℕ
  | 0 => zeroCode α
  | n + 1 => addCode α (scaleCode c n) c

theorem scaleCode_correct (p : ℕ → ℕ) (c n : ℕ) :
    value α p (scaleCode α c n) = n • value α p c := by
  induction n with
  | zero => rw [scaleCode, zero_correct, zero_nsmul]
  | succ n ih => rw [scaleCode, add_correct, ih, succ_nsmul]

/-- Finite linear combinations in the executable scaled group presentation. -/
def sumCodes : {u : ℕ} → (Fin u → ℕ) → (Fin u → ℕ) → ℕ
  | 0, _, _ => zeroCode α
  | _ + 1, cs, ns => addCode α (scaleCode α (cs 0) (ns 0)) (sumCodes (Fin.tail cs) (Fin.tail ns))

theorem sumCodes_correct (p : ℕ → ℕ) {u : ℕ} (cs ns : Fin u → ℕ) :
    value α p (sumCodes α cs ns) = ∑ j, ns j • value α p (cs j) := by
  induction u with
  | zero => simp [sumCodes, zero_correct]
  | succ u ih =>
    rw [sumCodes, add_correct, scaleCode_correct, ih, Fin.sum_univ_succ]
    rfl

variable [DecidableEq α]

/-- Check equality of every source basis class, not just of their traces. -/
def ambientGood (p : ℕ → ℕ) (cs : Fin r → ℕ) (ds : Fin s → ℕ) (m : Mult s r) : Bool :=
  decide (∀ i, eqCode α p (sumCodes α ds (fun j ↦ m j i)) (cs i) = true)

theorem ambientGood_iff (p : ℕ → ℕ) (cs : Fin r → ℕ) (ds : Fin s → ℕ) (m : Mult s r) :
    ambientGood α p cs ds m = true ↔
      ∀ i, (∑ j, m j i • value α p (ds j)) = value α p (cs i) := by
  rw [ambientGood, decide_eq_true_eq]
  simp only [eq_correct, sumCodes_correct]

def searchAmbient (q : Problem r s t) (p : ℕ → ℕ) (cs : Fin r → ℕ) (ds : Fin s → ℕ) :
    Option (Mult s r) :=
  searchWith q (ambientGood α p cs ds)

theorem searchAmbient_sound {q : Problem r s t} {p : ℕ → ℕ} {cs : Fin r → ℕ} {ds : Fin s → ℕ}
    {m : Mult s r} (h : searchAmbient α q p cs ds = some m) :
    Valid q m ∧ ∀ i, (∑ j, m j i • value α p (ds j)) = value α p (cs i) :=
  (searchWith_sound h).imp_right (ambientGood_iff α p cs ds m).mp

theorem searchAmbient_none_iff {q : Problem r s t} (hq : ∀ i, 0 < q.sourceDims i)
    (p : ℕ → ℕ) (cs : Fin r → ℕ) (ds : Fin s → ℕ) :
    searchAmbient α q p cs ds = none ↔
      ¬∃ m, Valid q m ∧ ∀ i, (∑ j, m j i • value α p (ds j)) = value α p (cs i) := by
  rw [searchAmbient, searchWith_none_iff _ hq]
  simp only [ambientGood_iff]

theorem searchAmbient_exists_iff {q : Problem r s t} (hq : ∀ i, 0 < q.sourceDims i)
    (p : ℕ → ℕ) (cs : Fin r → ℕ) (ds : Fin s → ℕ) :
    (∃ m, searchAmbient α q p cs ds = some m) ↔
      ∃ m, Valid q m ∧ ∀ i, (∑ j, m j i • value α p (ds j)) = value α p (cs i) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, searchAmbient_sound α hm⟩, fun h ↦ ?_⟩
  cases hs : searchAmbient α q p cs ds with
  | none => exact ((searchAmbient_none_iff α hq p cs ds).mp hs h).elim
  | some m => exact ⟨m, rfl⟩

end Ambient

private def exampleTriangle : Problem 1 1 1 where
  sourceDims := fun _ ↦ 1
  middleDims := fun _ ↦ 3
  sourceWeights := fun _ ↦ 1
  middleWeights := fun _ ↦ 1/3
  later := fun _ _ ↦ 2
  composite := fun _ _ ↦ 6

open AFEffectiveScaled
private def thirdCode : ℕ := Encodable.encode (((1,1), AFEffectiveTree.indexZero ℕ) : Raw)
private def infinitesimalCode : ℕ :=
  Encodable.encode (((0,0),
    Encodable.encode ([(1, .inl (AFEffectiveTree.root, 0))] : AFEffectiveTree.Word ℕ)) : Raw)
private def labelSeq := AFEffectiveTree.primeLabels

#guard (search exampleTriangle).map (fun m ↦ m 0 0) == some 3
#guard (search {exampleTriangle with composite := fun _ _ ↦ 5}).isNone
#guard (search {exampleTriangle with middleWeights := fun _ ↦ 1/2}).isNone
#guard (checkedSearch {exampleTriangle with sourceDims := fun _ ↦ 0}).isNone
#guard (searchAmbient ℕ exampleTriangle labelSeq (fun _ ↦ unitCode ℕ)
  (fun _ ↦ thirdCode)).isSome
#guard (searchAmbient ℕ exampleTriangle labelSeq
  (fun _ ↦ addCode ℕ (unitCode ℕ) infinitesimalCode) (fun _ ↦ thirdCode)).isNone

#print axioms mem_vectors
#print axioms coefficient_bound
#print axioms search_sound
#print axioms search_none_iff
#print axioms search_exists_iff
#print axioms checked_invalid_iff
#print axioms checked_unsat_iff
#print axioms liftFound_injective
#print axioms searchWith_sound
#print axioms searchWith_none_iff
#print axioms sumCodes_correct
#print axioms ambientGood_iff
#print axioms searchAmbient_sound
#print axioms searchAmbient_none_iff
#print axioms searchAmbient_exists_iff

end AFEffectiveBratteli
