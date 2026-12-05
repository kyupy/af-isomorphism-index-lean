import AFNormGridSearch
import Mathlib.Computability.Partrec

/-! Finite packet reduction for the exact supported finite-stage norm
query. All blocks use one grid denominator, so only their maximum
upper grid index needs to be computed. -/
namespace AFNormStagePacket

open AFEffectiveMatrixNorm AFEffectiveStageNorm AFDenseStageCode AFNormGridSearch

abbrev Block := ℕ × ℕ × ℕ × ℕ -- dimension, coarse, numerator, denominator
abbrev Packet := ℕ × List Block -- precision followed by finite packets

/-- The semantic requirements on the finite numerical summary of one
matrix block. No assertion is made about how the moments were obtained. -/
structure Models {n : ℕ} (A : Code n) (p : ℕ) (b : Block) : Prop where
  dimension_eq : b.1 = n
  coarse_eq : b.2.1 = coarse A
  denominator_pos : 0 < b.2.2.2
  moment_eq : (b.2.2.1 : ℚ) / b.2.2.2 = moment A (momentOrder A p)

def blockIndex (p : ℕ) (b : Block) : ℕ := (endpointData (p,b)).2.1

theorem blockIndex_primrec : Primrec₂ blockIndex :=
  (Primrec.fst.comp (Primrec.snd.comp endpointData_primrec)).to₂

theorem model_bracket {n : ℕ} {A : Code n} {p : ℕ} {b : Block} (h : Models A p b) :
    bracket A p = (grid p (blockIndex p b - 2), grid p (blockIndex p b)) := by
  rcases b with ⟨s,c,u,d⟩
  rcases h with ⟨hs,hc,hd,hm⟩
  dsimp only at hs hc hd hm
  subst s
  subst c
  exact (bracket_from_packet A p u d hd hm).symm

def listMax (xs : List ℕ) : ℕ := xs.foldr max 0

private theorem listMax_primrec : Primrec listMax :=
  Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.nat_max.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private theorem le_listMax {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left .. 
    · exact (ih h).trans (le_max_right ..)

private theorem listMax_mem_or_zero (xs : List ℕ) : listMax xs ∈ xs ∨ listMax xs = 0 := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons a as ih =>
    change max a (listMax as) ∈ a :: as ∨ max a (listMax as) = 0
    rcases le_total a (listMax as) with h | h
    · rw [max_eq_right h]
      exact ih.imp (List.mem_cons_of_mem a) id
    · rw [max_eq_left h]
      exact Or.inl (List.mem_cons_self)

def stageIndex (x : Packet) : ℕ := listMax (x.2.map (blockIndex x.1))

def stageData (x : Packet) : ℕ × ℕ × ℕ :=
  let y := stageIndex x
  (y-2,y,resolution x.1)

theorem stageData_primrec : Primrec stageData := by
  have hi : Primrec stageIndex :=
    listMax_primrec.comp (Primrec.list_map Primrec.snd
      (blockIndex_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  exact Primrec.pair (Primrec.nat_sub.comp hi (Primrec.const 2))
    (Primrec.pair hi (resolution_primrec.comp Primrec.fst))

private theorem grid_monotone (p : ℕ) : Monotone (grid p) := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem grid_zero (p : ℕ) : grid p 0 = 0 := by simp [grid]

/-- Exact whole-stage numerical output, assuming the provided packet
describes every actual finite block (empty stages included). -/
theorem stageBracket_from_packet {r : ℕ} {d : Fin r → ℕ} (x : Dense d) (p : ℕ)
    (pack : Fin r → Block) (hp : ∀ j, Models (x j) p (pack j)) :
    asRationals (stageData (p,List.ofFn pack)) = stageBracket x p := by
  let M := stageIndex (p,List.ofFn pack)
  have hLe (j : Fin r) : blockIndex p (pack j) ≤ M :=
    le_listMax (List.mem_map.mpr ⟨pack j,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩)
  have hMax : (∃ j : Fin r, blockIndex p (pack j) = M) ∨ M = 0 := by
    rcases listMax_mem_or_zero ((List.ofFn pack).map (blockIndex p)) with hm | hz
    · rcases List.mem_map.mp hm with ⟨b,hb,he⟩
      rcases List.mem_ofFn.mp hb with ⟨j,rfl⟩
      exact Or.inl ⟨j,he⟩
    · exact Or.inr hz
  have hl₁ : grid p (M-2) ≤ maxEnd x p Prod.fst := by
    rcases hMax with ⟨j,hj⟩ | hz
    · rw [← hj, ← show (bracket (x j) p).1 = grid p (blockIndex p (pack j)-2) by
          rw [model_bracket (hp j)]]
      exact endpoint_le_maxEnd x p Prod.fst j
    · rw [hz, Nat.zero_sub, grid_zero]
      exact zero_le_maxEnd x p Prod.fst
  have hl₂ : grid p M ≤ maxEnd x p Prod.snd := by
    rcases hMax with ⟨j,hj⟩ | hz
    · rw [← hj, ← show (bracket (x j) p).2 = grid p (blockIndex p (pack j)) by
          rw [model_bracket (hp j)]]
      exact endpoint_le_maxEnd x p Prod.snd j
    · rw [hz,grid_zero]
      exact zero_le_maxEnd x p Prod.snd
  have hr₁ : maxEnd x p Prod.fst ≤ grid p (M-2) := by
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · rw [← grid_zero p]
      exact grid_monotone p (Nat.zero_le _)
    · rcases Finset.mem_image.mp h with ⟨j,_,rfl⟩
      rw [model_bracket (hp j)]
      exact grid_monotone p (Nat.sub_le_sub_right (hLe j) 2)
  have hr₂ : maxEnd x p Prod.snd ≤ grid p M := by
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · rw [← grid_zero p]
      exact grid_monotone p (Nat.zero_le _)
    · rcases Finset.mem_image.mp h with ⟨j,_,rfl⟩
      rw [model_bracket (hp j)]
      exact grid_monotone p (hLe j)
  exact Prod.ext (le_antisymm hl₁ hr₁) (le_antisymm hl₂ hr₂)

/-- Exact program-facing reduction: once a numeric summary maker and
canonical rational encoder are given as ordinary computable functions,
no search or further mathematical promise remains in the finite-stage
bracket handler. Malformed input names can yield none in the maker. -/
def query (make : ℕ → Option Packet) (reencode : ℕ × ℕ × ℕ → ℕ) (a : ℕ) : Option ℕ :=
  (make a).map (reencode ∘ stageData)

theorem query_computable (make : ℕ → Option Packet) (reencode : ℕ × ℕ × ℕ → ℕ)
    (hm : Computable make) (hr : Computable reencode) : Computable (query make reencode) :=
  (Computable.option_casesOn hm (Computable.const none)
    ((Primrec.option_some.to_comp.comp (hr.comp stageData_primrec.to_comp)).comp Computable.snd).to₂).of_eq
      fun a => by unfold query; cases make a <;> rfl

theorem query_exact {r : ℕ} {d : Fin r → ℕ} (x : Dense d) (p : ℕ)
    (pack : Fin r → Block) (hp : ∀ j, Models (x j) p (pack j))
    (make : ℕ → Option Packet) (reencode : ℕ × ℕ × ℕ → ℕ) (a : ℕ)
    (hm : make a = some (p,List.ofFn pack))
    (hr : ∀ z, reencode z = Encodable.encode (asRationals z)) :
    query make reencode a = some (Encodable.encode (stageBracket x p)) := by
  rw [query,hm]
  change some (reencode _) = _
  rw [hr,stageBracket_from_packet x p pack hp]

end AFNormStagePacket

#print axioms AFNormStagePacket.stageData_primrec
#print axioms AFNormStagePacket.stageBracket_from_packet
#print axioms AFNormStagePacket.query_computable
#print axioms AFNormStagePacket.query_exact
