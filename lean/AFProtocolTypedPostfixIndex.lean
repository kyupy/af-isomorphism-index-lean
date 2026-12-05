import AFTermPostfixLower
import AFTreePostfixAdapter

namespace AFProtocolNormUpper
open Filter Topology

theorem foldedDense_of_generators {X : Type*} [TopologicalSpace X] (gen : ℕ → X)
    (ops : ℕ → X → X → X) (h : DenseRange gen) : DenseRange (foldTerm gen ops) := by
  apply Dense.mono _ h
  rintro _ ⟨i,rfl⟩
  exact ⟨Nat.pair 0 i,foldTerm_var gen ops i⟩

/-- A total natural seed that covers every non-malformed name gives a dense
generator sequence as soon as the decoded raw carrier has dense image. -/
theorem generatorDense_of_namedImage {X : Type*} [TopologicalSpace X]
    (values : ℕ → Option X) (fallback : X) (seed : ℕ → ℕ)
    (dense : Dense {x | ∃ n, values n = some x})
    (cover : ∀ n x, values n = some x → ∃ i, seed i = n) :
    DenseRange (fun i => (values (seed i)).getD fallback) := by
  apply Dense.mono _ dense
  rintro _ ⟨n,hn⟩
  obtain ⟨i,hi⟩ := cover n _ hn
  exact ⟨i,by simp [hi,hn]⟩

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.foldedDense_of_generators
#print axioms AFProtocolNormUpper.generatorDense_of_namedImage
namespace AFProtocolNormUpper
open AFProgramIndex AFTermPostfixLower Encodable

def typedOp : ℕ → Term → Term → Term
  | 0, _, _ => .zero
  | 1, _, _ => .one
  | 2, a, b => .add a b
  | 3, a, b => .mul a b
  | 4, a, _ => .adjoint a
  | 5, a, b => .add a (.scale (-1,0) b)
  | 6, a, _ => .scale (0,1) a
  | k+7, a, _ => .scale ((decode (α := QI) k).getD (0,0)) a

theorem typedOp_postfix {canon : ℕ → ℕ}
    (hc : ∀ k, canon k = encode ((decode (α := QI) k).getD (0,0))) (r : ℕ) (a b : Term) :
    (typedOp r a b).postfix = postNode canon r a.postfix b.postfix := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => simp [typedOp, Term.postfix, postNode, instruction, List.append_assoc]
  | 6 => rfl
  | k+7 =>
    have h (j : ℕ) (hj : j < 7) : k + 7 ≠ j := by omega
    simp [typedOp,postNode,Term.postfix,instruction,hc,h 1 (by decide),
      h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide)]

theorem typedTree_postfix (canon : ℕ → ℕ) (seed : ℕ → ℕ → ℕ)
    (hc : ∀ k, canon k = encode ((decode (α := QI) k).getD (0,0))) (e t : ℕ) :
    preparePostfix canon seed (input e t) =
      input e (foldTerm (fun i => Term.name (seed e i)) typedOp t).numeral := by
  exact translate_through_typed_ast Term.name typedOp Term.postfix canon seed
    (fun _ => rfl) (typedOp_postfix hc) e t

variable {A : Type} [CStarAlgebra A]

private theorem scalar_exact (q : ℚ × ℚ) :
    (⟨(q.1 : ℝ),(q.2 : ℝ)⟩ : ℂ) = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem typedOp_value (v : ℕ → Option A) (r : ℕ) {a b : Term} {x y : A}
    (ha : HasValue v a x) (hb : HasValue v b y) :
    HasValue v (typedOp r a b) (algOp A r x y) := by
  match r with
  | 0 => exact .zero
  | 1 => exact .one
  | 2 => exact .add ha hb
  | 3 => exact .mul ha hb
  | 4 => exact .adjoint ha
  | 5 =>
    have hh := HasValue.add ha (HasValue.scale (q := (-1,0)) hb)
    have hq : (⟨(((-1,0) : QI).1 : ℝ), (((-1,0) : QI).2 : ℝ)⟩ : ℂ) = -1 := by
      rw [scalar_exact]
      simp
    change HasValue v (.add a (.scale (-1,0) b))
      (x + (⟨(((-1,0) : QI).1 : ℝ), (((-1,0) : QI).2 : ℝ)⟩ : ℂ) • y) at hh
    rw [hq, neg_one_smul] at hh
    simpa only [typedOp,algOp,sub_eq_add_neg] using hh
  | 6 =>
    have hh := HasValue.scale (q := (0,1)) ha
    have hq : (⟨(((0,1) : QI).1 : ℝ), (((0,1) : QI).2 : ℝ)⟩ : ℂ) = Complex.I := by
      rw [scalar_exact]
      simp
    change HasValue v (.scale (0,1) a)
      ((⟨(((0,1) : QI).1 : ℝ), (((0,1) : QI).2 : ℝ)⟩ : ℂ) • x) at hh
    rw [hq] at hh
    exact hh
  | k+7 =>
    have hh := HasValue.scale (q := (decode (α := QI) k).getD (0,0)) ha
    simpa only [typedOp, algOp, scalar_exact, gaussian] using hh

theorem typedTree_value (v : ℕ → Option A) (seed : ℕ → ℕ) (g : ℕ → A)
    (hs : ∀ i, v (seed i) = some (g i)) (n : ℕ) :
    HasValue v (foldTerm (fun i => Term.name (seed i)) typedOp n)
      (foldTerm g (algOp A) n) := by
  rw [foldTerm.eq_1 (fun i => Term.name (seed i)) typedOp n,
    foldTerm.eq_1 g (algOp A) n]
  by_cases h : n.unpair.1 = 0
  · simp only [dite_eq_left h]
    exact .name (hs _)
  · simp only [dite_eq_right h]
    exact typedOp_value v _
      (typedTree_value v seed g hs n.unpair.2.unpair.1)
      (typedTree_value v seed g hs n.unpair.2.unpair.2)
termination_by n
decreasing_by
  all_goals
    have h' := Nat.unpair_add_le n
    have h1 := Nat.unpair_left_le n.unpair.2
    have h2 := Nat.unpair_right_le n.unpair.2
    omega

open Nat.Partrec in
theorem ordinary_tree_lowerer (raw : Nat.Partrec.Code) (d : AFTermPostfixLower.Dispatch)
    (hraw : ∀ n, raw.eval n = AFTermPostfixLower.lower d n)
    {canon : ℕ → ℕ} (hc : Primrec canon)
    (hc' : ∀ k, canon k = encode ((decode (α := QI) k).getD (0,0)))
    {seed : ℕ → ℕ → ℕ} (hs : Computable₂ seed) (A : ℕ → Type) [∀ e, CStarAlgebra (A e)]
    (v : ∀ e, ℕ → Option (A e)) (g : ∀ e, ℕ → A e)
    (hseed : ∀ e i, v e (seed e i) = some (g e i))
    (handlers : ∀ e, ValidHandlers d e (v e)) :
    ∃ lower : Nat.Partrec.Code, ∀ e t, ∃ n,
      lower.eval (input e t) = Part.some n ∧
        v e n = some (foldTerm (g e) (algOp (A e)) t) := by
  obtain ⟨lower,hl⟩ := syntax_lower_code raw hc hs
  refine ⟨lower,?_⟩
  intro e t
  have hL : lower.eval (input e t) =
      raw.eval (preparePostfix canon seed (input e t)) :=
    (hl e t).trans (congrArg (fun a => raw.eval a)
      (preparePostfix_exact canon seed e t).symm)
  rw [hL,typedTree_postfix canon seed hc' e t,hraw]
  exact lower_sound (handlers e) (typedTree_value (v e) (seed e) (g e) (hseed e) t)

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.typedTree_postfix
#print axioms AFProtocolNormUpper.typedTree_value
#print axioms AFProtocolNormUpper.ordinary_tree_lowerer

namespace AFProtocolNormUpper
open AFProgramIndex AFTermPostfixLower Encodable

/-- Close the syntax interface before applying the ordinary-code norm index.
Only correct machine replies and the actual generator semantics are required. -/
theorem fixedTarget_from_postfix (raw dispatch : Nat.Partrec.Code) (d : Dispatch)
    (hraw : ∀ n, raw.eval n = lower d n)
    {canon : ℕ → ℕ} (hc : Primrec canon)
    (hc' : ∀ k, canon k = encode ((decode (α := QI) k).getD (0,0)))
    {seed : ℕ → ℕ → ℕ} (hs : Computable₂ seed) (A : ℕ → Type) [∀ e, CStarAlgebra (A e)]
    (v : ∀ e, ℕ → Option (A e)) (g : ∀ e, ℕ → A e)
    (hseed : ∀ e i, v e (seed e i) = some (g e i))
    (dense : ∀ e, DenseRange (g e))
    (handlers : ∀ e, ValidHandlers d e (v e))
    (norm : ∀ (e a p : ℕ) (z : A e), v e a = some z →
      ∃ b : ℚ × ℚ, dispatch.eval (input e (mkQuery 5 a p)) =
        Part.some (replyCode (some (encode b))) ∧
        (b.1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ eps p)
    (target : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e,
      Nonempty (A e ≃⋆ₐ[ℂ] A target) ↔
        ∃ Z : ℕ → ℕ, ∀ n, testAt (f e) (f target) Z n = true := by
  obtain ⟨lowerCode,hL⟩ := ordinary_tree_lowerer raw d hraw hc hc' hs A v g hseed handlers
  choose name hname hv using hL
  exact uniformlyValidFixedTarget dispatch lowerCode A g
    (fun e => foldedDense_of_generators _ _ (dense e)) name hname
    (fun e t p => norm e _ p _ (hv e t)) target

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.fixedTarget_from_postfix
