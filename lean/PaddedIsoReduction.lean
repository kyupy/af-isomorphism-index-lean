import MarkedRay
import StrictTraceKernel
import LexBlocks

/-! From a fixed-target linear-order construction to a fixed-target scaled
ordered group reduction. The Harrison-order source theorem remains explicit. -/
namespace AFPrimeObstruction
namespace PaddedIsoReduction
noncomputable section

open AFTreeSupport AFTraceKernel AFPadding
open scoped Ordinal

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

private theorem nodeMap_refl (x : Node X) :
    nodeMap (OrderIso.refl X).toOrderEmbedding x = x := by
  apply Subtype.ext
  change x.val.map id = x.val
  exact List.map_id _

private theorem relabel_refl (x : Coords X) :
    relabel (OrderIso.refl X).toOrderEmbedding x = x := by
  change Finsupp.mapDomain (nodeMap (OrderIso.refl X).toOrderEmbedding) x = x
  rw [Finsupp.mapDomain_congr (g := id) (fun y _ => nodeMap_refl y), Finsupp.mapDomain_id]

/-- An order isomorphism induces an additive isomorphism on the actual
Downey–Montalbán prime-tagged subgroup, preserving all denominator powers. -/
def treeGroupOfOrderIso (p : ℕ → ℕ) (e : X ≃o Y) :
    AFTreeSupport.treeGroup (α := X) p ≃+ AFTreeSupport.treeGroup (α := Y) p :=
  AddEquiv.ofBijective (relabelTreeGroup e.toOrderEmbedding p) (by
    refine ⟨relabelTreeGroup_injective _ p, fun y => ?_⟩
    refine ⟨relabelTreeGroup e.symm.toOrderEmbedding p y, Subtype.ext ?_⟩
    change relabel e.toOrderEmbedding (relabel e.symm.toOrderEmbedding y.val) = y.val
    rw [relabel_comp]
    have he : e.symm.toOrderEmbedding.trans e.toOrderEmbedding = (OrderIso.refl Y).toOrderEmbedding :=
      RelEmbedding.ext (fun y => e.apply_symm_apply y)
    rw [he]
    exact relabel_refl y.val)

/-- A well-founded and an ill-founded order have nonisomorphic strict scaled
rank groups, since a scaled isomorphism is a genuine isomorphism of kernels. -/
theorem scaledIso_separates (P : PrimeTags)
    (hx : WellFounded ((· < ·) : X → X → Prop))
    (hy : ¬WellFounded ((· < ·) : Y → Y → Prop)) :
    ¬ Nonempty (ScaledIso (AFTreeSupport.treeGroup (α := X) P.tag)
      (AFTreeSupport.treeGroup (α := Y) P.tag)) := by
  rintro ⟨e⟩
  exact descending_no_injection Y P hy hx e.symm.recoverKernel.toAddMonoidHom
    e.symm.recoverKernel.injective

/-- Adjoin a first block, then replace every point by a cell of size omega^γ. -/
abbrev PaddedOrder (X : Type*) (γ : Ordinal.{0}) := Blocks (PUnit.{1} ⊕ₗ X) γ

/-- Padding respects order isomorphism. -/
def paddedCongr (γ : Ordinal.{0}) (e : X ≃o Y) : PaddedOrder X γ ≃o PaddedOrder Y γ :=
  Prod.Lex.prodLexCongr (OrderIso.sumLexCongr (OrderIso.refl _) e) (OrderIso.refl _)

private theorem adjoinFirst_wellFounded
    (hX : WellFounded ((· < ·) : X → X → Prop)) :
    WellFounded ((· < ·) : (PUnit.{1} ⊕ₗ X) → (PUnit.{1} ⊕ₗ X) → Prop) := by
  exact Sum.lex_wf wellFounded_lt hX

theorem padded_wellFounded (γ : Ordinal.{0})
    (hX : WellFounded ((· < ·) : X → X → Prop)) :
    WellFounded ((· < ·) : PaddedOrder X γ → PaddedOrder X γ → Prop) :=
  (adjoinFirst_wellFounded hX).prod_lex wellFounded_lt

/-- Fix one point in the cell; its copies give a strict embedding of the
original order, so ill-founded inputs remain ill-founded. -/
theorem wellFounded_of_padded (γ : Ordinal.{0})
    (h : WellFounded ((· < ·) : PaddedOrder X γ → PaddedOrder X γ → Prop)) :
    WellFounded ((· < ·) : X → X → Prop) := by
  let c : Cell γ := Ordinal.ToType.mk ⟨0, Ordinal.opow_pos γ Ordinal.omega0_pos⟩
  let f (x : X) : PaddedOrder X γ := toLex (toLex (Sum.inr x : PUnit.{1} ⊕ X), c)
  apply (h.onFun (f := f)).mono
  intro x y hxy
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Sum.Lex.inr_lt_inr_iff.mpr hxy))

/-- At the ordinal exponent used in the full-theory construction. -/
abbrev FixedPadding (X : Type*) :=
  PaddedOrder X (Ordinal.omega0.{0} * (Ordinal.omega0.{0} * Ordinal.omega0.{0}))

abbrev PaddedKernel (P : PrimeTags) (X : Type*) [LinearOrder X] :=
  ↥(AFTreeSupport.treeGroup (α := FixedPadding X) P.tag)

/-- Pure reduction: a known ill-founded reference order and an order-iso
classification for positive inputs are enough. The negative direction does
not assume a reflection of individual order points by abstract group maps. -/
theorem fixedTarget_scaledIso_iff (P : PrimeTags)
    (positive : Prop)
    (targetIllFounded : ¬WellFounded ((· < ·) : Y → Y → Prop))
    (negative : ¬positive → WellFounded ((· < ·) : X → X → Prop))
    (positiveIso : positive → Nonempty (X ≃o Y)) :
    Nonempty (ScaledIso (PaddedKernel P X) (PaddedKernel P Y)) ↔ positive := by
  constructor
  · intro h
    by_contra hn
    exact scaledIso_separates P (padded_wellFounded _ (negative hn))
      (fun hf => targetIllFounded (wellFounded_of_padded _ hf)) h
  · intro hp
    obtain ⟨e⟩ := positiveIso hp
    exact ⟨ScaledIso.fromKernel (treeGroupOfOrderIso P.tag (paddedCongr _ e))⟩

/-- More general conditional transfer: it suffices to have the fixed-target
kernel theorem itself on the padded inputs, with no order iso hypotheses.
The converse uses kernel extraction, not the weaker marked endomorphism. -/
theorem fixedTarget_of_kernelClassification (P : PrimeTags) (positive : Prop)
    (h : Nonempty (PaddedKernel P X ≃+ PaddedKernel P Y) ↔ positive) :
    Nonempty (ScaledIso (PaddedKernel P X) (PaddedKernel P Y)) ↔ positive :=
  scaled_iso_iff.trans h


/-- A branch is a single real whose every finite prefix belongs to the tree.
The family may be restricted to precisely the indexed computable trees. -/
def HasBranch (T : Set (List ℕ)) : Prop :=
  ∃ x : ℕ → ℕ, ∀ n, ((List.range n).map x) ∈ T

/-- Exact conditional form of the tree-to-fixed-target reduction.
The order coding, its well-foundedness test, and the common order
isomorphism type of all positive instances are the only external premises.
No uniformity or complexity theorem for producing the coding is claimed here. -/
theorem treeFamily_scaledIso_iff_branch {E : Type*}
    (trees : E → Set (List ℕ)) (L : E → Type*) [∀ e, LinearOrder (L e)]
    (P : PrimeTags) (ref : E) (href : HasBranch (trees ref))
    (codingWF : ∀ e, WellFounded ((· < ·) : L e → L e → Prop) ↔ ¬HasBranch (trees e))
    (codingIso : ∀ e, HasBranch (trees e) → Nonempty (L e ≃o L ref)) (e : E) :
    Nonempty (ScaledIso (PaddedKernel P (L e)) (PaddedKernel P (L ref))) ↔ HasBranch (trees e) :=
  fixedTarget_scaledIso_iff P (HasBranch (trees e))
    (fun h => (codingWF ref).mp h href) (codingWF e).mpr (codingIso e)

end
end PaddedIsoReduction
end AFPrimeObstruction
#print axioms AFPrimeObstruction.PaddedIsoReduction.treeGroupOfOrderIso
#print axioms AFPrimeObstruction.PaddedIsoReduction.scaledIso_separates
#print axioms AFPrimeObstruction.PaddedIsoReduction.paddedCongr
#print axioms AFPrimeObstruction.PaddedIsoReduction.padded_wellFounded
#print axioms AFPrimeObstruction.PaddedIsoReduction.wellFounded_of_padded
#print axioms AFPrimeObstruction.PaddedIsoReduction.fixedTarget_scaledIso_iff
#print axioms AFPrimeObstruction.PaddedIsoReduction.fixedTarget_of_kernelClassification
#print axioms AFPrimeObstruction.PaddedIsoReduction.treeFamily_scaledIso_iff_branch
