import AFSchedulerLayout
import AFActualNumericTransport

/-! Equality of the finite numerical layout with the exact scheduler's
block/copy/entry ordering. -/

namespace AFSchedulerLayout

open AFNumericTransport AFActualNumericTransport AFExecutablePresentation
open AFDenseStageCode Matrix

theorem map_range_eq_ofFn {T : Type*} (n : ℕ) (f : ℕ → T) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n <;> simp [h, List.getElem_range]

@[simp] theorem atNat_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    atNat (List.ofFn f) i = f i := by simp [atNat, i.isLt]

theorem prefixWidth_ofFn {r : ℕ} (a v : Fin r → ℕ) (i : Fin r) :
    prefixWidth (List.ofFn a,List.ofFn v) i.val =
      ∑ k : Fin i.val, v (Fin.castLE i.isLt.le k) * a (Fin.castLE i.isLt.le k) := by
  rw [prefixWidth, map_range_eq_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  let z := Fin.castLE i.isLt.le k
  change atNat (List.ofFn v) z.val * atNat (List.ofFn a) z.val = v z * a z
  rw [atNat_ofFn, atNat_ofFn]

variable {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ} {m : Matrix (Fin s) (Fin r) ℕ}

def ofIndex {j : Fin s} (u : AFBratteli.CopyIndex a m j) : Origin :=
  (u.1.1.val,u.1.2.val,u.2.val)

theorem numbering_value (h : AFBratteli.UnitalDims a b m) (j : Fin s)
    (q : AFBratteli.CopyIndex a m j) :
    (numbering h j q).val = position (List.ofFn a,List.ofFn (m j)) (ofIndex q) := by
  obtain ⟨⟨i,c⟩,u⟩ := q
  change (finSigmaFinEquiv (n := fun k => m j k * a k)
    ⟨i,finProdFinEquiv (c,u)⟩).val =
    prefixWidth (List.ofFn a,List.ofFn (m j)) i.val +
      (u.val + atNat (List.ofFn a) i.val * c.val)
  rw [finSigmaFinEquiv_apply, prefixWidth_ofFn, atNat_ofFn]
  rfl

theorem ofIndex_mem (j : Fin s) (q : AFBratteli.CopyIndex a m j) :
    ofIndex q ∈ candidates (List.ofFn a,List.ofFn (m j)) := by
  obtain ⟨⟨i,c⟩,u⟩ := q
  rw [ofIndex, mem_candidates]
  simpa only [List.length_ofFn, atNat_ofFn] using ⟨i.isLt,c.isLt,u.isLt⟩

theorem ofIndex_surj (j : Fin s) {x : Origin}
    (hx : x ∈ candidates (List.ofFn a,List.ofFn (m j))) :
    ∃ q : AFBratteli.CopyIndex a m j, ofIndex q = x := by
  obtain ⟨i,c,u⟩ := x
  rw [mem_candidates, List.length_ofFn] at hx
  obtain ⟨hi,hc,hu⟩ := hx
  let k : Fin r := ⟨i,hi⟩
  change c < atNat (List.ofFn (m j)) k.val at hc
  change u < atNat (List.ofFn a) k.val at hu
  rw [atNat_ofFn] at hc hu
  exact ⟨⟨⟨k,⟨c,hc⟩⟩,⟨u,hu⟩⟩, rfl⟩

private theorem head_of_unique {T : Type*} {l : List T} {a : T} (h : a ∈ l)
    (uniq : ∀ b ∈ l, b = a) : l.head? = some a := by
  cases l with
  | nil => simp at h
  | cons b tail => exact congrArg some (uniq b (List.mem_cons_self ..))

/-- Bounded filtered search finds exactly the inverse of the genuine
executable matrix numbering for every valid target coordinate. -/
theorem originAt_numbering (h : AFBratteli.UnitalDims a b m) (j : Fin s) (u : Fin (b j)) :
    originAt (List.ofFn a,List.ofFn (m j)) u.val =
      some (ofIndex ((numbering h j).symm u)) := by
  let q := (numbering h j).symm u
  apply head_of_unique
  · apply List.mem_filter.mpr
    refine ⟨ofIndex_mem j q, ?_⟩
    apply decide_eq_true
    rw [← numbering_value h, Equiv.apply_symm_apply]
  · intro x hx
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hx
    obtain ⟨z,rfl⟩ := ofIndex_surj j hm
    have hp : position (List.ofFn a,List.ofFn (m j)) (ofIndex z) = u.val :=
      of_decide_eq_true hv
    have hz : numbering h j z = u :=
      Fin.ext ((numbering_value h j z).trans hp)
    have he : z = q := (numbering h j).injective
      (hz.trans ((numbering h j).apply_symm_apply u).symm)
    exact congrArg ofIndex he

theorem slotOf_ofIndex (j : Fin s) (u v : AFBratteli.CopyIndex a m j) :
    slotOf (some (ofIndex u)) (some (ofIndex v)) = slot u v := by
  have he :
      ((ofIndex u).1,(ofIndex u).2.1) = ((ofIndex v).1,(ofIndex v).2.1) ↔ u.1 = v.1 := by
    obtain ⟨⟨i,c⟩,x⟩ := u
    obtain ⟨⟨k,d⟩,y⟩ := v
    constructor
    · intro h
      have hi : i = k := Fin.ext (congrArg Prod.fst h)
      subst k
      have hd : c = d := Fin.ext (congrArg Prod.snd h)
      subst d
      rfl
    · intro h
      exact congrArg (fun q : AFBratteli.Copies m j => (q.1.val,q.2.val)) h
  change (if ((ofIndex u).1,(ofIndex u).2.1) = ((ofIndex v).1,(ofIndex v).2.1)
    then some ((ofIndex u).1,(ofIndex u).2.2,(ofIndex v).2.2) else none) = slot u v
  by_cases h : u.1 = v.1
  · rw [ite_eq_left (he.mpr h), slot, ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (he.mp h')), slot, ite_eq_right h]

theorem rowLayout_match (h : AFBratteli.UnitalDims a b m) (j : Fin s) :
    rowLayout (List.ofFn a,List.ofFn (m j)) (b j) =
      List.ofFn (fun u => List.ofFn fun v => slot ((numbering h j).symm u)
        ((numbering h j).symm v)) := by
  have ho : originList (List.ofFn a,List.ofFn (m j)) (b j) =
      List.ofFn (fun u => some (ofIndex ((numbering h j).symm u))) := by
    rw [originList, map_range_eq_ofFn]
    exact congrArg List.ofFn (funext (originAt_numbering h j))
  simp only [rowLayout, ho, List.map_ofFn]
  apply congrArg List.ofFn
  funext u
  simp only [Function.comp_apply]
  apply congrArg List.ofFn
  exact funext (fun v => slotOf_ofIndex j _ _)

theorem packetLayout_match (h : AFBratteli.UnitalDims a b m) :
    packetLayout (List.ofFn a) (List.ofFn b) (List.ofFn (fun j => List.ofFn (m j))) =
      actualPlan h := by
  rw [packetLayout, List.length_ofFn, map_range_eq_ofFn]
  unfold actualPlan
  apply congrArg List.ofFn
  funext j
  have hj : ((List.ofFn (fun j => List.ofFn (m j)))[j.val]?).getD [] =
      List.ofFn (m j) := by simp [j.isLt]
  rw [hj, atNat_ofFn]
  exact rowLayout_match h j

/-- Extract the actual transport layout from the exact serialized public
scheduler packet, without inspecting rank names or rational weights. -/
theorem computed_packetLayout (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α]
    [Encodable α] (p : ℕ → ℕ) (n : ℕ) :
    packetLayout ((packet α p n).source.map BlockData.dim)
      ((packet α p n).target.map BlockData.dim) (packet α p n).rows =
      actualPlan (unit_dimensions α p n) := by
  simp only [packet, List.map_ofFn]
  change packetLayout (List.ofFn (dimension α p n)) (List.ofFn (dimension α p (n+1)))
    (List.ofFn (fun j => List.ofFn (incidence α p n j))) = actualPlan (unit_dimensions α p n)
  exact packetLayout_match (unit_dimensions α p n)

#print axioms numbering_value
#print axioms originAt_numbering
#print axioms computed_packetLayout

end AFSchedulerLayout
