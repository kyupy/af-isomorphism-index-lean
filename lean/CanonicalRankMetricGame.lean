import FiniteStageResponseKernel
import FiniteStageExtraction

/-!
# A canonical ordered rank-limit strategy yields the metric game

The dynamics are stated on finite tuples in the canonical rank quotients.
Only a separate rank-independent anchored realization interface refers to
actual finite-dimensional star-algebras. This makes the unformalized AF
realization step explicit instead of postulating a metric response system.
-/

open scoped BigOperators

namespace AFContinuousGame
namespace CanonicalRankGame

open AFPrimeObstruction.FiniteStageExtraction

variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
  [∀ i, DecidableEq (I i)] [∀ j, DecidableEq (J j)]
  (RA : RankSystem I) (RB : RankSystem J)

/-- A group position names a rank-one class on each side for each block of
the same finite matrix algebra. The group is the actual canonical quotient. -/
structure Profile where
  Block : Type
  [fintype : Fintype Block]
  [decidableEq : DecidableEq Block]
  dim : Block → ℕ
  a : Block → RankLimit RA
  b : Block → RankLimit RB

attribute [instance] Profile.fintype Profile.decidableEq

/-- The group consistency required for a finite-dimensional common model.
Here `LimitCone` is exactly the canonical cone of the rank direct limit.
The additive maps `tA,tB` are the chosen group traces, independently of any
ambient C*-algebra realization. -/
structure Valid (tA : RankLimit RA →+ ℚ) (tB : RankLimit RB →+ ℚ)
    (P : Profile RA RB) : Prop where
  dim_pos : ∀ i, 0 < P.dim i
  positiveA : ∀ i, LimitCone RA (P.a i) ∧ P.a i ≠ 0
  positiveB : ∀ i, LimitCone RB (P.b i) ∧ P.b i ≠ 0
  scaleA : (∑ i, P.dim i • P.a i) = rankUnit RA
  scaleB : (∑ i, P.dim i • P.b i) = rankUnit RB
  trace_eq : ∀ i, tA (P.a i) = tB (P.b i)

/-- Class of the coordinate-one vector in a designated stage. -/
def blockClass {K : ℕ → Type} [∀ k, DecidableEq (K k)] (R : RankSystem K)
    (n : ℕ) (j : K n) : RankLimit R :=
  rankLeg R n (fun k => if k = j then 1 else 0)

/-- The images of the old rank-one generators under the connecting matrix. -/
def pullLabels {D E G : Type} [Fintype E] [AddCommMonoid G]
    (v : E → G) (M : E → D → ℕ) : D → G :=
  fun i => ∑ j, M j i • v j

/-- The dimension vector under a natural multiplicity matrix. -/
def pushDims {D E : Type} [Fintype D] (d : D → ℕ) (M : E → D → ℕ) : E → ℕ :=
  fun j => ∑ i, M j i * d i

/-- The left reply keeps the chosen left stage and names matched group
classes on the right. No matrix lift or ambient map is part of this datum. -/
def leftProfile (i : ℕ) (b : I i → RankLimit RB) : Profile RA RB where
  Block := I i
  dim := RA.dim i
  a := blockClass RA i
  b := b

/-- The corresponding construction when the right stage is played. -/
def rightProfile (j : ℕ) (a : J j → RankLimit RA) : Profile RA RB where
  Block := J j
  dim := RB.dim j
  a := a
  b := blockClass RB j

/-- Rank dynamics entirely on the group side. A move presents a scaled
matrix refinement of the old profile on the chosen side; the strategy
returns the new labels on the other side and extends each old label
through that very matrix. No stage index on the replying side or
finite-dimensional map is assumed. -/
structure Strategy (tA : RankLimit RA →+ ℚ) (tB : RankLimit RB →+ ℚ) where
  allowed : ℕ → Profile RA RB → Prop
  seed : ∀ k, ∃ P, allowed k P
  good : ∀ {k P}, allowed k P → Valid RA RB tA tB P
  lower : ∀ {k l P}, l ≤ k → allowed k P → allowed l P
  left : ∀ {k P}, allowed (k+1) P → ∀ (i : ℕ) (m : I i → P.Block → ℕ),
    pushDims P.dim m = RA.dim i →
    pullLabels (blockClass RA i) m = P.a →
    ∃ b, allowed k (leftProfile RA RB i b) ∧ pullLabels b m = P.b
  right : ∀ {k P}, allowed (k+1) P → ∀ (j : ℕ) (m : J j → P.Block → ℕ),
    pushDims P.dim m = RB.dim j →
    pullLabels (blockClass RB j) m = P.b →
    ∃ a, allowed k (rightProfile RA RB j a) ∧ pullLabels a m = P.a

section Realization

variable {A B : Type} [NormedRing A] [NormedRing B] [StarRing A] [StarRing B]
  [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] [StarModule ℂ A] [StarModule ℂ B]
  {CA : TracialStageChain A} {CB : TracialStageChain B}
  {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}

/-- The precise rank-independent realization hypothesis. It relates the
canonical group labels to actual finite-dimensional common placements,
can read off a chosen-side refinement matrix, and implements a compatible
group reply with exact anchors. Dimension-group dynamics is not assumed
here; in particular the interface mentions no rank or strategy. -/
structure AnchoredRealization (CA : TracialStageChain A) (CB : TracialStageChain B)
    (τA : A →ₗ[ℂ] ℂ) (τB : B →ₗ[ℂ] ℂ)
    (tA : RankLimit RA →+ ℚ) (tB : RankLimit RB →+ ℚ) where
  represents : Profile RA RB → FiniteStagePlacement CA CB τA τB → Prop
  initial : ∀ {p}, Valid RA RB tA tB p → ∃ P, represents p P
  leftMatrix : ∀ {p P}, represents p P → ∀ i, P.indexA ≤ i →
    ∃ m : I i → p.Block → ℕ, pushDims p.dim m = RA.dim i ∧
      pullLabels (blockClass RA i) m = p.a
  rightMatrix : ∀ {p P}, represents p P → ∀ j, P.indexB ≤ j →
    ∃ m : J j → p.Block → ℕ, pushDims p.dim m = RB.dim j ∧
      pullLabels (blockClass RB j) m = p.b
  realizeLeft : ∀ {p P}, represents p P → ∀ {i}, P.indexA ≤ i →
    ∀ (m : I i → p.Block → ℕ) (b : I i → RankLimit RB),
      pushDims p.dim m = RA.dim i → pullLabels (blockClass RA i) m = p.a →
      pullLabels b m = p.b → Valid RA RB tA tB (leftProfile RA RB i b) →
      ∃ Q, represents (leftProfile RA RB i b) Q ∧ Nonempty (P.Extension Q) ∧
        ∀ x ∈ CA.obj i, ∃ z, Q.intoA z = x
  realizeRight : ∀ {p P}, represents p P → ∀ {j}, P.indexB ≤ j →
    ∀ (m : J j → p.Block → ℕ) (a : J j → RankLimit RA),
      pushDims p.dim m = RB.dim j → pullLabels (blockClass RB j) m = p.b →
      pullLabels a m = p.a → Valid RA RB tA tB (rightProfile RA RB j a) →
      ∃ Q, represents (rightProfile RA RB j a) Q ∧ Nonempty (P.Extension Q) ∧
        ∀ y ∈ CB.obj j, ∃ z, Q.intoB z = y

variable {RA RB} {tA : RankLimit RA →+ ℚ} {tB : RankLimit RB →+ ℚ}

/-- The group strategy and independent realization data together yield a
finite-stage metric kernel. Its allowed positions are constructed by
existentially retaining the corresponding group position. -/
def Strategy.toFiniteStageResponseKernel
    (S : Strategy RA RB tA tB)
    (R : AnchoredRealization RA RB CA CB τA τB tA tB) :
    FiniteStageResponseKernel CA CB τA τB where
  allowed k P := ∃ p, S.allowed k p ∧ R.represents p P
  seed k := by
    obtain ⟨p, hp⟩ := S.seed k
    obtain ⟨P, hP⟩ := R.initial (S.good hp)
    exact ⟨P, p, hp, hP⟩
  lower h p := by
    obtain ⟨g, hg, hP⟩ := p
    exact ⟨g, S.lower h hg, hP⟩
  left p i hi := by
    obtain ⟨g, hg, hP⟩ := p
    obtain ⟨m, hm, ha⟩ := R.leftMatrix hP i hi
    obtain ⟨b, hb, he⟩ := S.left hg i m hm ha
    obtain ⟨Q, hQ, hExt, hCover⟩ := R.realizeLeft hP hi m b hm ha he (S.good hb)
    exact ⟨Q, ⟨leftProfile RA RB i b, hb, hQ⟩, hExt, hCover⟩
  right p j hj := by
    obtain ⟨g, hg, hP⟩ := p
    obtain ⟨m, hm, hb⟩ := R.rightMatrix hP j hj
    obtain ⟨a, ha, he⟩ := S.right hg j m hm hb
    obtain ⟨Q, hQ, hExt, hCover⟩ := R.realizeRight hP hj m a hm hb he (S.good ha)
    exact ⟨Q, ⟨rightProfile RA RB j a, ha, hQ⟩, hExt, hCover⟩

variable [NormedStarGroup A] [NormedStarGroup B]

/-- Equality of finite tracial sentence values from canonical quotient
strategy and actual anchored realization. There is no metric-game input. -/
theorem Strategy.sentence_values_eq
    {τA : A →L[ℂ] ℂ} {τB : B →L[ℂ] ℂ}
    (S : Strategy RA RB tA tB)
    (R : AnchoredRealization RA RB CA CB τA.toLinearMap τB.toLinearMap tA tB)
    {k : ℕ} (φ : Sentence TracialLanguage k) :
    φ.eval (tracialModel A τA.toLinearMap (concrete_atom_moduli τA))
        (tracialModel A τA.toLinearMap (concrete_atom_moduli τA)).emptyEnv =
      φ.eval (tracialModel B τB.toLinearMap (concrete_atom_moduli τB))
        (tracialModel B τB.toLinearMap (concrete_atom_moduli τB)).emptyEnv :=
  (S.toFiniteStageResponseKernel R).sentence_values_eq φ

end Realization

end CanonicalRankGame
end AFContinuousGame

#print axioms AFContinuousGame.CanonicalRankGame.Strategy.toFiniteStageResponseKernel
#print axioms AFContinuousGame.CanonicalRankGame.Strategy.sentence_values_eq
