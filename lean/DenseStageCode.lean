import ExecutablePresentation
import Mathlib.Logic.Encodable.Pi

/-! Executable finite-stage operations on Gaussian-rational matrices. The
complex semantics use the existing block-copy star map in a computable index
order. This file does not construct an analytic completion or use K₀. -/
namespace AFDenseStageCode

open Matrix
abbrev QI := ℚ × ℚ

def scalar (z : QI) : ℂ := ⟨z.1, z.2⟩

@[simp] theorem scalar_zero : scalar 0 = 0 := rfl

theorem scalar_injective : Function.Injective scalar := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change (a : ℝ) = (c : ℝ) at hr
  change (b : ℝ) = (d : ℝ) at hi
  exact Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

/-- Addition comes from the componentwise additive group on the pair. -/
def scalarAdd : QI →+ ℂ where
  toFun := scalar
  map_zero' := scalar_zero
  map_add' x y := by apply Complex.ext <;> simp [scalar]

theorem scalar_sum {T : Type*} (s : Finset T) (x : T → QI) :
    scalar (∑ i ∈ s, x i) = ∑ i ∈ s, scalar (x i) :=
  map_sum scalarAdd _ _

def qmul (x y : QI) : QI := (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)
def qstar (x : QI) : QI := (x.1,-x.2)
def qscale (q : ℚ) (x : QI) : QI := (q*x.1,q*x.2)

theorem scalar_mul (x y : QI) : scalar (qmul x y) = scalar x * scalar y := by
  apply Complex.ext <;> simp [qmul, scalar, Complex.mul_re, Complex.mul_im]

theorem scalar_star (x : QI) : scalar (qstar x) = star (scalar x) := by
  apply Complex.ext <;> simp [qstar, scalar]

theorem scalar_scale (q : ℚ) (x : QI) : scalar (qscale q x) = (q : ℂ) * scalar x := by
  apply Complex.ext <;> simp [qscale, scalar, Complex.mul_re, Complex.mul_im]

section Stage
variable {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ} {m : Matrix (Fin s) (Fin r) ℕ}

abbrev Dense (d : Fin r → ℕ) := (i : Fin r) → Matrix (Fin (d i)) (Fin (d i)) QI

instance (d : Fin r → ℕ) : Encodable (Dense d) := by
  change Encodable ((i : Fin r) → Fin (d i) → Fin (d i) → QI)
  exact Encodable.finPi _ _

def interpret (x : Dense a) : AFBratteli.Stage a := fun i ↦ (x i).map scalar

theorem interpret_injective : Function.Injective (interpret (a := a)) := by
  intro x y h
  funext i u v
  exact scalar_injective (congrFun (congrFun (congrFun h i) u) v)

def denseAdd (x y : Dense a) : Dense a := x+y

def denseMul (x y : Dense a) : Dense a := fun i ↦
  Matrix.of fun u v ↦ ∑ k, qmul (x i u k) (y i k v)

def denseStar (x : Dense a) : Dense a := fun i ↦
  Matrix.of fun u v ↦ qstar (x i v u)

theorem interpret_add (x y : Dense a) :
    interpret (denseAdd x y) = interpret x + interpret y := by
  funext i u v
  exact map_add scalarAdd _ _

theorem interpret_mul (x y : Dense a) :
    interpret (denseMul x y) = interpret x * interpret y := by
  funext i u v
  simp only [interpret, denseMul, Matrix.map_apply, Matrix.of_apply, Pi.mul_apply,
    Matrix.mul_apply, scalar_sum, scalar_mul]

theorem interpret_star (x : Dense a) : interpret (denseStar x) = star (interpret x) := by
  funext i u v
  exact scalar_star _

/-- Compute true finite consecutive target numbering, in block/copy/entry order.
Unlike the noncanonical equivalence in AFBratteli.lift, this is executable. -/
def numbering (h : AFBratteli.UnitalDims a b m) (j : Fin s) :
    AFBratteli.CopyIndex a m j ≃ Fin (b j) :=
  (Equiv.sigmaAssoc (fun i (_ : Fin (m j i)) ↦ Fin (a i))).trans
    ((Equiv.sigmaCongrRight (fun _ ↦ (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv)).trans
      ((@finSigmaFinEquiv r (fun i ↦ m j i * a i)).trans
        (finCongr (by simpa only [Matrix.mulVec, dotProduct] using congrFun h j))))

/-- Coefficients are copied, never approximated; off-copy entries are zero. -/
def transport (h : AFBratteli.UnitalDims a b m) (x : Dense a) : Dense b := fun j ↦
  Matrix.reindex (numbering h j) (numbering h j)
    (Matrix.blockDiagonal' (fun k : AFBratteli.Copies m j ↦ x k.1))

/-- Only a code-side adapter: existing complex block-copy map in our numbering. -/
theorem transport_interpret (h : AFBratteli.UnitalDims a b m) (x : Dense a) (j : Fin s) :
    interpret (transport h x) j =
      Matrix.reindexStarAlgEquiv ℂ ℂ (numbering h j) (AFBratteli.copyHom a m j (interpret x)) := by
  ext u v
  simp only [interpret, transport, Matrix.coe_reindexStarAlgEquiv, Matrix.reindex_apply,
    Matrix.map_apply, AFBratteli.copyHom, StarAlgHom.coe_mk]
  exact congrFun₂ (Matrix.blockDiagonal'_map
    (fun k : AFBratteli.Copies m j ↦ x k.1) scalar scalar_zero)
    ((numbering h j).symm u) ((numbering h j).symm v)

/-- The semantic comparison with the existing analytic chart: their indices
may differ by a permutation, so unqualified equality would be incorrect. -/
noncomputable def fromLiftOrder (h : AFBratteli.UnitalDims a b m) (j : Fin s) :
    Fin (b j) ≃ Fin (b j) :=
  (Fintype.equivOfCardEq ((AFBratteli.copy_card a m j).trans
    ((congrFun h j).trans (Fintype.card_fin _).symm))).symm.trans (numbering h j)

theorem transport_agrees_lift (h : AFBratteli.UnitalDims a b m) (x : Dense a) (j : Fin s) :
    interpret (transport h x) j =
      Matrix.reindexStarAlgEquiv ℂ ℂ (fromLiftOrder h j) (AFBratteli.lift h (interpret x) j) := by
  rw [transport_interpret]
  ext u v
  simp [AFBratteli.lift, fromLiftOrder, Matrix.reindex_apply]

theorem transport_injective (h : AFBratteli.UnitalDims a b m)
    (covers : ∀ i, ∃ j, 0 < m j i) : Function.Injective (transport h) := by
  intro x y hxy
  apply interpret_injective
  apply AFBratteli.lift_injective h covers
  funext j
  apply (Matrix.reindexStarAlgEquiv ℂ ℂ (fromLiftOrder h j)).injective
  exact (transport_agrees_lift h x j).symm.trans
    ((congrArg (fun z ↦ interpret z j) hxy).trans (transport_agrees_lift h y j))

/-- Executable equality of two matrices in one stage, with exact complex semantics. -/
def denseEq (x y : Dense a) : Bool := decide (x = y)

theorem denseEq_correct (x y : Dense a) : denseEq x y = true ↔ interpret x = interpret y := by
  rw [denseEq, decide_eq_true_eq]
  exact interpret_injective.eq_iff.symm

/-- Read the exact Gaussian-rational value of the trace on the dense code. -/
def denseTrace (w : Fin r → ℚ) (x : Dense a) : QI :=
  ∑ i, qscale (w i) (x i).trace

theorem denseTrace_interpret (w : Fin r → ℚ) (x : Dense a) :
    scalar (denseTrace w x) = AFBratteli.weightedTrace (fun i ↦ (w i : ℂ)) (interpret x) := by
  simp only [denseTrace, scalar_sum, scalar_scale, AFBratteli.weightedTrace,
    dotProduct, Matrix.trace, Matrix.diag, interpret, Matrix.map_apply]

theorem transport_trace_block (h : AFBratteli.UnitalDims a b m) (x : Dense a) (j : Fin s) :
    (interpret (transport h x) j).trace = ∑ i, (m j i : ℂ) * (interpret x i).trace := by
  rw [transport_agrees_lift]
  simp only [Matrix.coe_reindexStarAlgEquiv, Matrix.trace, Matrix.diag, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [Equiv.sum_comp (fromLiftOrder h j).symm (fun i ↦ AFBratteli.lift h (interpret x) j i i)]
  exact AFBratteli.trace_lift h (interpret x) j

theorem transport_trace (h : AFBratteli.UnitalDims a b m) (w : Fin s → ℚ) (x : Dense a) :
    denseTrace w (transport h x) = denseTrace (AFBratteli.pullWeights m w) x := by
  apply scalar_injective
  rw [denseTrace_interpret, denseTrace_interpret]
  have ht : (fun j ↦ (interpret (transport h x) j).trace) =
      m.map (Nat.castRingHom ℂ) *ᵥ (fun i ↦ (interpret x i).trace) := by
    funext j
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Nat.coe_castRingHom]
      using transport_trace_block h x j
  have hw : (fun i ↦ ((AFBratteli.pullWeights m w i : ℚ) : ℂ)) =
      AFBratteli.pullWeights m (fun i ↦ (w i : ℂ)) := by
    funext i
    simp [AFBratteli.pullWeights, Matrix.vecMul, dotProduct]
  simp only [AFBratteli.weightedTrace, ht]
  rw [hw, AFBratteli.pullWeights, Matrix.dotProduct_mulVec]
end Stage

open AFExecutablePresentation
section Computed
variable (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
variable (p : ℕ → ℕ)

/-- Executable, compatible dense-matrix step for the actual scheduled stages. -/
def computedTransport (n : ℕ) (x : Dense (dimension α p n)) :
    Dense (dimension α p (n+1)) :=
  transport (unit_dimensions α p n) x

theorem computedTrace_step (n : ℕ) (x : Dense (dimension α p n)) :
    denseTrace (weight α p (n+1)) (computedTransport α p n x) =
      denseTrace (weight α p n) x := by
  unfold computedTransport
  rw [transport_trace, weight_pullback]
/-- Transport to any common finite stage by the actual chosen consecutive
code maps, not by an unrelated numbering of a product multiplicity. -/
def computedMove {i j : ℕ} (h : i ≤ j) (x : Dense (dimension α p i)) :
    Dense (dimension α p j) :=
  Nat.leRecOn h (motive := fun k ↦ Dense (dimension α p k))
    (fun {k} y ↦ computedTransport α p k y) x

theorem computedMove_refl (i : ℕ) (x : Dense (dimension α p i)) :
    computedMove α p (le_refl i) x = x :=
  Nat.leRecOn_self (motive := fun k ↦ Dense (dimension α p k))
    (next := fun {k} ↦ computedTransport α p k) x

theorem computedMove_succ {i j : ℕ} (h : i ≤ j) (x : Dense (dimension α p i)) :
    computedMove α p (Nat.le_succ_of_le h) x =
      computedTransport α p j (computedMove α p h x) :=
  Nat.leRecOn_succ (motive := fun k ↦ Dense (dimension α p k))
    (next := fun {k} ↦ computedTransport α p k) h x

theorem computedMove_trans {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (x : Dense (dimension α p i)) :
    computedMove α p (h.trans g) x = computedMove α p g (computedMove α p h x) :=
  Nat.leRecOn_trans (motive := fun k ↦ Dense (dimension α p k))
    (next := fun {k} ↦ computedTransport α p k) h g x

theorem computedTrace_move {i j : ℕ} (h : i ≤ j) (x : Dense (dimension α p i)) :
    denseTrace (weight α p j) (computedMove α p h x) = denseTrace (weight α p i) x := by
  induction j, h using Nat.le_induction with
  | base => rw [computedMove_refl]
  | succ j hj ih => rw [computedMove_succ α p hj, computedTrace_step, ih]

theorem computedMove_injective {i j : ℕ} (h : i ≤ j) :
    Function.Injective (computedMove α p h) := by
  induction j, h using Nat.le_induction with
  | base => intro x y hxy; simpa only [computedMove_refl] using hxy
  | succ j hj ih =>
    intro x y hxy
    rw [computedMove_succ α p hj, computedMove_succ α p hj] at hxy
    exact ih (transport_injective (unit_dimensions α p j) (column_covered α p j) hxy)

/-- Dense symbols are ordinary encodable finite data at a natural stage. -/
abbrev Symbol := Σ n : ℕ, Dense (dimension α p n)

def symbolCode (x : Symbol α p) : ℕ := Encodable.encode x

def parseSymbol (n : ℕ) : Option (Symbol α p) := Encodable.decode n

theorem parse_symbol (x : Symbol α p) : parseSymbol α p (symbolCode α p x) = some x :=
  Encodable.encodek x

/-- Compare two dense symbols by moving both to their first shared stage. -/
def symbolEq (x y : Symbol α p) : Bool :=
  denseEq (computedMove α p (Nat.le_max_left x.1 y.1) x.2)
    (computedMove α p (Nat.le_max_right x.1 y.1) y.2)

theorem symbolEq_iff (x y : Symbol α p) :
    symbolEq α p x y = true ↔ ∃ (k : ℕ) (h : x.1 ≤ k) (g : y.1 ≤ k),
      interpret (computedMove α p h x.2) = interpret (computedMove α p g y.2) := by
  rw [symbolEq, denseEq_correct]
  refine ⟨fun he ↦ ⟨_, _, _, he⟩, ?_⟩
  rintro ⟨k, h, g, he⟩
  let hk := max_le h g
  apply congrArg interpret
  apply computedMove_injective α p hk
  rw [← computedMove_trans, ← computedMove_trans]
  exact interpret_injective he

end Computed

private def testA : Fin 2 → ℕ := ![1,2]
private abbrev testB : Fin 1 → ℕ := fun _ ↦ 5
private def testM : Matrix (Fin 1) (Fin 2) ℕ := !![1,2]
private def testX : Dense testA := fun i u v ↦ (i.val+1,2*(u.val+1)+v.val)
private theorem testDim : AFBratteli.UnitalDims testA testB testM := by unfold AFBratteli.UnitalDims; decide
-- Repeated 2x2 blocks carry diagonal and off-diagonal entries; across copies zero.
#guard transport testDim testX 0 1 2 == (2,3)
#guard transport testDim testX 0 3 4 == (2,3)
#guard transport testDim testX 0 2 3 == (0,0)
#guard denseTrace ![(1/5 : ℚ)] (transport testDim testX) == (9/5,16/5)

#print axioms denseAdd
#print axioms denseMul
#print axioms denseStar
#print axioms denseEq_correct
#print axioms interpret_add
#print axioms interpret_mul
#print axioms interpret_star
#print axioms numbering
#print axioms transport_interpret
#print axioms transport_agrees_lift
#print axioms transport_injective
#print axioms denseTrace_interpret
#print axioms transport_trace
#print axioms computedTransport
#print axioms computedTrace_step
#print axioms computedMove
#print axioms computedMove_succ
#print axioms computedMove_trans
#print axioms computedTrace_move
#print axioms computedMove_injective
#print axioms symbolCode
#print axioms parse_symbol
#print axioms symbolEq_iff

end AFDenseStageCode
