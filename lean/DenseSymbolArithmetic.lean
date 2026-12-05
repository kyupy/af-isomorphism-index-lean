import RecoveredAmbientNames

/-! Exact raw natural-name operations for the computed AF completion.
The code operations are executable relative to the supplied order operations;
correctness is in the existing actual completed C*-algebra. -/

namespace AFDenseSymbolArithmetic

open AFDenseStageCode AFExecutablePresentation AFRecoveredAmbientNames
open AFAlgebraicLimit AFAlgebraicLimit.IsometricSequence
open scoped Matrix.Norms.L2Operator

section Stage
variable {r : ℕ} {d : Fin r → ℕ}

def denseScale (q : QI) (x : Dense d) : Dense d :=
  fun i => Matrix.of fun u v => qmul q (x i u v)

theorem interpret_scale (q : QI) (x : Dense d) :
    interpret (denseScale q x) = scalar q • interpret x := by
  funext i u v
  exact scalar_mul _ _

def denseOne (d : Fin r → ℕ) : Dense d :=
  fun _ => Matrix.of fun u v => if u = v then (1, 0) else 0

theorem interpret_one :
    interpret (denseOne d) = 1 := by
  funext i u v
  change scalar (if u = v then (1, 0) else 0) = (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) u v
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl, Matrix.one_apply_eq]
    apply Complex.ext <;> simp [scalar]
  · rw [ite_eq_right h, Matrix.one_apply_ne h, scalar_zero]

theorem interpret_zero : interpret (0 : Dense d) = 0 := by
  funext i u v
  exact scalar_zero
end Stage

variable (α : Type) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
  (p : ℕ → ℕ)

/-- Stage synchronization is effective and only uses the existing consecutive
link maps. The argument order is not changed for noncommutative operations. -/
def align (op : ∀ n, Dense (dimension α p n) → Dense (dimension α p n) →
    Dense (dimension α p n)) (x y : Symbol α p) : Symbol α p :=
  ⟨max x.1 y.1, op _ (computedMove α p (Nat.le_max_left x.1 y.1) x.2)
    (computedMove α p (Nat.le_max_right x.1 y.1) y.2)⟩

def addSymbol : Symbol α p → Symbol α p → Symbol α p :=
  align α p (fun _ => denseAdd)

def mulSymbol : Symbol α p → Symbol α p → Symbol α p :=
  align α p (fun _ => denseMul)

def starSymbol (x : Symbol α p) : Symbol α p := ⟨x.1, denseStar x.2⟩

def scaleSymbol (q : QI) (x : Symbol α p) : Symbol α p := ⟨x.1, denseScale q x.2⟩

def zeroSymbol : Symbol α p := ⟨0, 0⟩

def oneSymbol : Symbol α p := ⟨0, denseOne (dimension α p 0)⟩

theorem denote_align
    (op : ∀ n, Dense (dimension α p n) → Dense (dimension α p n) →
      Dense (dimension α p n))
    (f : AFScheduledMatrix.ComputedAF α p → AFScheduledMatrix.ComputedAF α p →
      AFScheduledMatrix.ComputedAF α p)
    (h : ∀ n x y, denote α p ⟨n, op n x y⟩ = f (denote α p ⟨n,x⟩) (denote α p ⟨n,y⟩))
    (x y : Symbol α p) :
    denote α p (align α p op x y) = f (denote α p x) (denote α p y) := by
  rw [align, h, denote_move, denote_move]

/-- The exact semantic map for a single executable matrix chart. -/
noncomputable def stageHom (n : ℕ) :
    AFBratteli.Stage (dimension α p n) →⋆ₐ[ℂ] AFScheduledMatrix.ComputedAF α p := by
  let j : AFBratteli.Stage (dimension α p n) →⋆ₐ[ℂ] AFScheduledMatrix.ComputedAF α p :=
    (Seq α p).completedLeg n
  exact j.comp (permute (ordering α p n)).toStarAlgHom

theorem denote_add (x y : Symbol α p) :
    denote α p (addSymbol α p x y) = denote α p x + denote α p y := by
  apply denote_align
  intro n u v
  change stageHom α p n (interpret (denseAdd u v)) =
    stageHom α p n (interpret u) + stageHom α p n (interpret v)
  rw [interpret_add, map_add]

theorem denote_mul (x y : Symbol α p) :
    denote α p (mulSymbol α p x y) = denote α p x * denote α p y := by
  apply denote_align
  intro n u v
  change stageHom α p n (interpret (denseMul u v)) =
    stageHom α p n (interpret u) * stageHom α p n (interpret v)
  rw [interpret_mul, map_mul]

theorem denote_star (x : Symbol α p) :
    denote α p (starSymbol α p x) = star (denote α p x) := by
  change stageHom α p x.1 (interpret (denseStar x.2)) =
    star (stageHom α p x.1 (interpret x.2))
  rw [interpret_star, map_star]

theorem denote_scale (q : QI) (x : Symbol α p) :
    denote α p (scaleSymbol α p q x) = scalar q • denote α p x := by
  change stageHom α p x.1 (interpret (denseScale q x.2)) =
    scalar q • stageHom α p x.1 (interpret x.2)
  rw [interpret_scale, map_smul]

theorem denote_zero :
    denote α p (zeroSymbol α p) = 0 := by
  change stageHom α p 0 (interpret (0 : Dense (dimension α p 0))) = 0
  rw [interpret_zero, map_zero]

theorem denote_one :
    denote α p (oneSymbol α p) = 1 := by
  change stageHom α p 0 (interpret (denseOne (dimension α p 0))) = 1
  rw [interpret_one, map_one]

/-- A malformed input stays malformed; good names give an exact output code. -/
def rawUnary (op : Symbol α p → Symbol α p) (a : ℕ) : Option ℕ :=
  (parseSymbol α p a).map (symbolCode α p ∘ op)

def rawBinary (op : Symbol α p → Symbol α p → Symbol α p) (a b : ℕ) : Option ℕ :=
  (parseSymbol α p a).bind fun x =>
    (parseSymbol α p b).map fun y => symbolCode α p (op x y)

noncomputable abbrev importName := decode α p

theorem rawUnary_decode
    (op : Symbol α p → Symbol α p) (f : AFScheduledMatrix.ComputedAF α p →
      AFScheduledMatrix.ComputedAF α p) (h : ∀ x, denote α p (op x) = f (denote α p x))
    (a : ℕ) :
    (rawUnary α p op a).bind (importName α p) = (importName α p a).map f := by
  cases ha : parseSymbol α p a with
  | none => simp [rawUnary, decode, ha]
  | some x => simp only [rawUnary, ha, Option.map_some, Function.comp_apply, Option.bind_some,
      decode_roundtrip, decode, h]

theorem rawBinary_decode
    (op : Symbol α p → Symbol α p → Symbol α p)
    (f : AFScheduledMatrix.ComputedAF α p → AFScheduledMatrix.ComputedAF α p →
      AFScheduledMatrix.ComputedAF α p)
    (h : ∀ x y, denote α p (op x y) = f (denote α p x) (denote α p y))
    (a b : ℕ) :
    (rawBinary α p op a b).bind (importName α p) =
      (importName α p a).bind (fun x => (importName α p b).map (f x)) := by
  cases ha : parseSymbol α p a <;> cases hb : parseSymbol α p b
  all_goals simp only [rawBinary, ha, hb, Option.bind_none, Option.bind_some, Option.map_none,
    Option.map_some, decode_roundtrip, decode, h]

def rawAdd := rawBinary α p (addSymbol α p)
def rawMul := rawBinary α p (mulSymbol α p)
def rawStar := rawUnary α p (starSymbol α p)
def rawScale (q : QI) := rawUnary α p (scaleSymbol α p q)
def rawZero := symbolCode α p (zeroSymbol α p)
def rawOne := symbolCode α p (oneSymbol α p)

theorem rawAdd_decode (a b : ℕ) :
    (rawAdd α p a b).bind (importName α p) =
      (importName α p a).bind (fun x => (importName α p b).map (x + ·)) :=
  rawBinary_decode α p _ _ (denote_add α p) a b

theorem rawMul_decode (a b : ℕ) :
    (rawMul α p a b).bind (importName α p) =
      (importName α p a).bind (fun x => (importName α p b).map (x * ·)) :=
  rawBinary_decode α p _ _ (denote_mul α p) a b

theorem rawStar_decode (a : ℕ) :
    (rawStar α p a).bind (importName α p) = (importName α p a).map star :=
  rawUnary_decode α p _ _ (denote_star α p) a

theorem rawScale_decode (q : QI) (a : ℕ) :
    (rawScale α p q a).bind (importName α p) = (importName α p a).map (scalar q • ·) :=
  rawUnary_decode α p _ _ (denote_scale α p q) a

theorem rawZero_decode : importName α p (rawZero α p) = some 0 :=
  (decode_roundtrip α p (zeroSymbol α p)).trans (congrArg some (denote_zero α p))

theorem rawOne_decode : importName α p (rawOne α p) = some 1 :=
  (decode_roundtrip α p (oneSymbol α p)).trans (congrArg some (denote_one α p))

#print axioms rawAdd_decode
#print axioms rawMul_decode
#print axioms rawStar_decode
#print axioms rawScale_decode
#print axioms rawZero_decode
#print axioms rawOne_decode

end AFDenseSymbolArithmetic
