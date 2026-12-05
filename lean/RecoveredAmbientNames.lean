import DenseStageCode
import ScheduledAFCompletion

/-! Compare the computable block
enumeration with the existing analytic charts, then decode dense names
into the canonical completion. -/
namespace AFRecoveredAmbientNames

open AFDenseStageCode AFExecutablePresentation
open AFAlgebraicLimit AFAlgebraicLimit.IsometricSequence
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

section Permutation
variable {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ} {m : Matrix (Fin s) (Fin r) ℕ}

abbrev BlockPerm (a : Fin r → ℕ) := ∀ i, Fin (a i) ≃ Fin (a i)

def permute (e : BlockPerm a) : AFBratteli.Stage a ≃⋆ₐ[ℂ] AFBratteli.Stage a :=
  StarAlgEquiv.ofAlgEquiv
    (AlgEquiv.piCongrRight fun i ↦ (Matrix.reindexStarAlgEquiv ℂ ℂ (e i)).toAlgEquiv)
    (fun x ↦ funext fun i ↦ map_star (Matrix.reindexStarAlgEquiv ℂ ℂ (e i)) (x i))

@[simp] theorem permute_apply (e : BlockPerm a) (x : AFBratteli.Stage a) (i : Fin r)
    (u v : Fin (a i)) : permute e x i u v = x i ((e i).symm u) ((e i).symm v) := rfl

def liftedPerm (e : BlockPerm a) (j : Fin s) :
    AFBratteli.CopyIndex a m j ≃ AFBratteli.CopyIndex a m j :=
  Equiv.sigmaCongrRight fun k ↦ e k.1

def analyticNumber (h : AFBratteli.UnitalDims a b m) (j : Fin s) :
    AFBratteli.CopyIndex a m j ≃ Fin (b j) :=
  Fintype.equivOfCardEq ((AFBratteli.copy_card a m j).trans
    ((congrFun h j).trans (Fintype.card_fin _).symm))

def nextPerm (h : AFBratteli.UnitalDims a b m) (e : BlockPerm a) : BlockPerm b :=
  fun j ↦ ((numbering h j).symm.trans (liftedPerm (m := m) e j)).trans (analyticNumber h j)

theorem code_analytic_square (h : AFBratteli.UnitalDims a b m) (e : BlockPerm a) (x : Dense a) :
    permute (nextPerm h e) (interpret (transport h x)) = AFBratteli.lift h (permute e (interpret x)) := by
  have hcopy (j : Fin s) (k l : AFBratteli.CopyIndex a m j) :
      AFBratteli.copyHom a m j (interpret x)
        ((liftedPerm (m := m) e j).symm k) ((liftedPerm (m := m) e j).symm l) =
          AFBratteli.copyHom a m j (permute e (interpret x)) k l := by
    obtain ⟨i,z⟩ := k
    obtain ⟨k,w⟩ := l
    by_cases hik : i = k
    · subst k
      simp [AFBratteli.copyHom, liftedPerm, Matrix.blockDiagonal'_apply_eq]
    · simp [AFBratteli.copyHom, liftedPerm, Matrix.blockDiagonal'_apply_ne _ _ _ hik]
  funext j u v
  rw [permute_apply, transport_interpret]
  simpa [nextPerm, analyticNumber, AFBratteli.lift, Matrix.reindex_apply] using
    hcopy j ((analyticNumber h j).symm u) ((analyticNumber h j).symm v)

theorem trace_permute (e : BlockPerm a) (x : AFBratteli.Stage a) (i : Fin r) :
    (permute e x i).trace = (x i).trace := by
  simp only [Matrix.trace, Matrix.diag, permute_apply]
  exact Equiv.sum_comp (e i).symm (fun j ↦ x i j j)
end Permutation

section Presentation
variable (α : Type) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
variable (p : ℕ → ℕ)

abbrev Seq := AFScheduledMatrix.isometricSequence (AFScheduledMatrix.computedChain α p)

def ordering : (n : ℕ) → BlockPerm (dimension α p n)
  | 0 => fun _ ↦ Equiv.refl _
  | n+1 => nextPerm (unit_dimensions α p n) (ordering n)

def denote (x : Symbol α p) : AFScheduledMatrix.ComputedAF α p :=
  (Seq α p).completedLeg x.1 (permute (ordering α p x.1) (interpret x.2))

theorem denote_step (n : ℕ) (x : Dense (dimension α p n)) :
    denote α p ⟨n+1, computedTransport α p n x⟩ = denote α p ⟨n,x⟩ := by
  change (Seq α p).completedLeg (n+1)
    (permute (nextPerm (unit_dimensions α p n) (ordering α p n))
      (interpret (transport (unit_dimensions α p n) x))) = _
  rw [code_analytic_square]
  have hmap : (Seq α p).map (Nat.le_succ n) =
      AFScheduledMatrix.step (AFScheduledMatrix.computedChain α p) n := by
    change AFScheduledMatrix.go _ (Nat.le_succ n) = _
    rw [AFScheduledMatrix.go_succ _ (le_refl n), AFScheduledMatrix.go_refl, StarAlgHom.comp_id]
  let x' : AFScheduledMatrix.Stages (AFScheduledMatrix.computedChain α p) n :=
    permute (ordering α p n) (interpret x)
  change (Seq α p).completedLeg (n+1)
    (AFScheduledMatrix.step (AFScheduledMatrix.computedChain α p) n x') =
      (Seq α p).completedLeg n x'
  rw [← hmap]
  exact (Seq α p).completedLeg_coherent (Nat.le_succ n) x' 

theorem denote_move {i j : ℕ} (h : i ≤ j) (x : Dense (dimension α p i)) :
    denote α p ⟨j, computedMove α p h x⟩ = denote α p ⟨i,x⟩ := by
  induction j, h using Nat.le_induction with
  | base => rw [computedMove_refl]
  | succ j hj ih =>
    rw [computedMove_succ α p hj, denote_step, ih]

theorem denote_eq_iff (x y : Symbol α p) :
    denote α p x = denote α p y ↔ symbolEq α p x y = true := by
  rw [symbolEq, denseEq_correct]
  have hx := denote_move α p (Nat.le_max_left x.1 y.1) x.2
  have hy := denote_move α p (Nat.le_max_right x.1 y.1) y.2
  rw [← hx, ← hy]
  exact ((Seq α p).completedLeg_isometry _).injective.eq_iff.trans
    (permute (ordering α p _)).injective.eq_iff

theorem denote_norm (x : Symbol α p) : ‖denote α p x‖ = ‖interpret x.2‖ := by
  let E := permute (ordering α p x.1)
  let L := (Seq α p).completedLeg x.1
  have h : Isometry E := NonUnitalStarAlgHom.isometry E E.injective
  exact (((Seq α p).completedLeg_isometry x.1).norm_map_of_map_zero (map_zero L) _).trans
    (h.norm_map_of_map_zero (map_zero E) _)

theorem scalar_dense : DenseRange scalar := by
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
    Complex.equivRealProdCLM.symm.continuous

theorem interpret_dense {r : ℕ} (d : Fin r → ℕ) : DenseRange (interpret (a := d)) :=
  DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ scalar_dense

/-- The actual completion is generated densely by the computable names. -/
theorem denote_dense : DenseRange (denote α p) := by
  have hs : (⋃ i, Set.range ((Seq α p).completedLeg i)) ⊆ closure (Set.range (denote α p)) := by
    intro y hy
    obtain ⟨i,x,rfl⟩ := Set.mem_iUnion.mp hy
    have h := interpret_dense (dimension α p i)
    let E := permute (ordering α p i)
    let L := (Seq α p).completedLeg i
    have econt : Continuous E := (NonUnitalStarAlgHom.isometry E E.injective).continuous
    have hc : Continuous (L ∘ E) := ((Seq α p).completedLeg_isometry i).continuous.comp econt
    have hm : (L ∘ E) '' Set.range (interpret (a := dimension α p i)) ⊆ Set.range (denote α p) := by
      rintro _ ⟨u, ⟨w,rfl⟩, rfl⟩
      exact ⟨⟨i,w⟩,rfl⟩
    change L x ∈ closure (Set.range (denote α p))
    rw [← E.apply_symm_apply x]
    apply closure_mono hm
    exact image_closure_subset_closure_image hc ⟨E.symm x, h (E.symm x), rfl⟩
  intro y
  have h := closure_mono hs ((Seq α p).completedLegs_dense y)
  simpa only [closure_closure] using h

/-- Partial decoder on raw natural symbols; invalid names remain invalid. -/
def decode (n : ℕ) : Option (AFScheduledMatrix.ComputedAF α p) :=
  (parseSymbol α p n).map (denote α p)

theorem decode_roundtrip (x : Symbol α p) :
    decode α p (symbolCode α p x) = some (denote α p x) := by
  simp only [decode, parse_symbol, Option.map_some]

end Presentation
end

#print axioms code_analytic_square
#print axioms denote_eq_iff
#print axioms denote_dense
#print axioms decode_roundtrip

end AFRecoveredAmbientNames
