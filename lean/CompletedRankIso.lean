import MatrixRankZigzag
import FiniteRankMetric
import ParityCompletion

/-! The forward isomorphism direction for supplied dense matrix
presentations of canonical rank systems, with compatible traces. -/

namespace AFPrimeObstruction.QuotientRankIntertwining
noncomputable section

open FiniteStageExtraction AFBratteli AFContinuousGame AFContinuousGame.CanonicalRankGame
open AFPrimeObstruction.FiniteRankLift (CStage cstarStageEquiv)
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 800000

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
variable {RA : RankSystem I} {RB : RankSystem J}
variable {E : ConeUnitIso RA RB}
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
variable {CA : TracialStageChain A} {CB : TracialStageChain B}
variable {tA : RankLimit RA →+ ℚ} {tB : RankLimit RB →+ ℚ}
variable {τA : A →ₗ[ℂ] ℂ} {τB : B →ₗ[ℂ] ℂ}

private def union (C : TracialStageChain A) : StarSubalgebra ℂ A := ⨆ i, C.obj i

private theorem union_cover (C : TracialStageChain A) (x : union C) : ∃ i, (x : A) ∈ C.obj i := by
  have h : (x : A) ∈ (union C : Set A) := x.property
  change (x : A) ∈ ((⨆ i, C.obj i : StarSubalgebra ℂ A) : Set A) at h
  rw [StarSubalgebra.coe_iSup_of_directed (Monotone.directed_le C.mono)] at h
  exact Set.mem_iUnion.mp h

private theorem union_dense (C : TracialStageChain A) : DenseRange (union C).subtype := by
  apply C.dense.mono
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨⟨x, (le_iSup C.obj i) hi⟩, rfl⟩

private def unionLeg (L : MatrixChainRealization RA CA tA τA) (i : ℕ) :
    CStage (RA.dim i) →⋆ₐ[ℂ] union CA :=
  ((L.leg i).comp (cstarStageEquiv (RA.dim i)).symm.toStarAlgHom).codRestrict (union CA) (by
    intro x
    apply le_iSup CA.obj i
    rw [← L.onto]
    exact ⟨_, rfl⟩)

omit [∀ n, Fintype (I n)] in
private theorem unionLeg_inj (L : MatrixChainRealization RA CA tA τA) (i : ℕ) :
    Function.Injective (unionLeg L i) :=
  fun _ _ h => (cstarStageEquiv (RA.dim i)).symm.injective (L.injective i (congrArg Subtype.val h))

private theorem unionLeg_iso (L : MatrixChainRealization RA CA tA τA) (i : ℕ) :
    Isometry (unionLeg L i) := by
  have h : Isometry ((L.leg i).comp (cstarStageEquiv (RA.dim i)).symm.toStarAlgHom) :=
    NonUnitalStarAlgHom.isometry _ ((L.injective i).comp (cstarStageEquiv (RA.dim i)).symm.injective)
  exact h

omit [∀ n, Fintype (I n)] in
private theorem stages_cover (L : MatrixChainRealization RA CA tA τA) (a : ℕ → ℕ)
    (hc : ∀ i, ∃ n, i ≤ a n) (x : union CA) : ∃ n y, unionLeg L (a n) y = x := by
  obtain ⟨i, hi⟩ := union_cover CA x
  obtain ⟨n, hn⟩ := hc i
  have h : (x : A) ∈ (L.leg (a n)).range := by
    rw [L.onto]
    exact CA.mono hn hi
  obtain ⟨y, hy⟩ := h
  refine ⟨n, cstarStageEquiv _ y, Subtype.ext ?_⟩
  change L.leg (a n) ((cstarStageEquiv _).symm (cstarStageEquiv _ y)) = _
  rwa [StarAlgEquiv.symm_apply_apply]

private def toNormed {K M : Type} [DecidableEq K] [DecidableEq M]
    {d : K → ℕ} {e : M → ℕ} (f : Stage d →⋆ₐ[ℂ] Stage e) :
    CStage d →⋆ₐ[ℂ] CStage e :=
  (cstarStageEquiv e).toStarAlgHom.comp (f.comp (cstarStageEquiv d).symm.toStarAlgHom)

private theorem toNormed_comp {K M N : Type} [DecidableEq K] [DecidableEq M] [DecidableEq N]
    {d : K → ℕ} {e : M → ℕ} {h : N → ℕ} (f : Stage d →⋆ₐ[ℂ] Stage e)
    (g : Stage e →⋆ₐ[ℂ] Stage h) :
    (toNormed g).comp (toNormed f) = toNormed (g.comp f) := by
  apply StarAlgHom.ext
  intro x
  change cstarStageEquiv h (g ((cstarStageEquiv e).symm (cstarStageEquiv e
      (f ((cstarStageEquiv d).symm x))))) = cstarStageEquiv h (g (f ((cstarStageEquiv d).symm x)))
  rw [StarAlgEquiv.symm_apply_apply]

omit [∀ n, Fintype (I n)] in
private theorem unionLeg_coherent (L : MatrixChainRealization RA CA tA τA)
    {i j : ℕ} (h : i ≤ j) : (unionLeg L j).comp (toNormed (L.transition h)) = unionLeg L i := by
  apply StarAlgHom.ext
  intro x
  apply Subtype.ext
  change L.leg j ((cstarStageEquiv (RA.dim j)).symm (cstarStageEquiv _
    (L.transition h ((cstarStageEquiv _).symm x)))) = L.leg i ((cstarStageEquiv _).symm x)
  rw [StarAlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (L.coherent h) _

variable {L : MatrixChainRealization RA CA tA τA} {R : MatrixChainRealization RB CB tB τB}

theorem MatrixIntertwining.completedIso {Z : CofinalZigzag E}
    (M : MatrixIntertwining Z L R) (cA : Continuous τA) (cB : Continuous τB) :
    ∃ H : A ≃⋆ₐ[ℂ] B, Isometry H ∧ ∀ x, τB (H x) = τA x := by
  let e (n : ℕ) := toNormed (L.transition (Z.leftStep n))
  let o (n : ℕ) := toNormed (R.transition (Z.rightStep n))
  let f (n : ℕ) := toNormed (M.f n)
  let g (n : ℕ) := toNormed (M.g n)
  have ef (n : ℕ) : (g n).comp (f n) = e n := by
    dsimp only [g, f, e]
    rw [toNormed_comp, M.exactLeft]
  have of_ (n : ℕ) : (f (n+1)).comp (g n) = o n := by
    dsimp only [f, g, o]
    rw [toNormed_comp, M.exactRight]
  have finj (n : ℕ) : Function.Injective (f n) := by
    intro x y h
    apply unionLeg_inj L (Z.left n)
    have hw := congrArg (g n) h
    change (g n).comp (f n) x = (g n).comp (f n) y at hw
    rw [ef] at hw
    have he := unionLeg_coherent L (Z.leftStep n)
    exact (DFunLike.congr_fun he x).symm.trans ((congrArg (unionLeg L (Z.left (n+1))) hw).trans
      (DFunLike.congr_fun he y))
  have tr (n : ℕ) (x : CStage (RA.dim (Z.left n))) :
    τA ((union CA).subtype (unionLeg L (Z.left n) x)) =
      τB ((union CB).subtype (unionLeg R (Z.right n) (f n x))) := by
    change τA (L.leg _ ((cstarStageEquiv _).symm x)) =
      τB (R.leg _ ((cstarStageEquiv _).symm (cstarStageEquiv _
        (M.f n ((cstarStageEquiv _).symm x)))))
    rw [StarAlgEquiv.symm_apply_apply]
    exact (M.traceForward n _).symm
  obtain ⟨H, hH, _, ht⟩ := AFAlgebraicLimit.parity_isometric_completion_equiv
    (e := e) (o := o) (fun n => unionLeg L (Z.left n)) (fun n => unionLeg R (Z.right n))
    (fun n => unionLeg_coherent L (Z.leftStep n)) (fun n => unionLeg_coherent R (Z.rightStep n))
    (fun n => unionLeg_iso L (Z.left n)) (fun n => unionLeg_iso R (Z.right n))
    (stages_cover L Z.left (fun i => ⟨max i i, (Z.cofinal i i).1⟩))
    (stages_cover R Z.right (fun i => ⟨max i i, (Z.cofinal i i).2⟩))
    f g ef of_ (fun n => NonUnitalStarAlgHom.isometry _ (finj n))
    (union CA).subtype (union CB).subtype
    (fun _ _ => rfl) (fun _ _ => rfl) (union_dense CA) (union_dense CB) τA τB cA cB tr
  exact ⟨H, hH, ht⟩

/-- An order-unit isomorphism of canonical rank quotients compatible with
the supplied rational traces lifts to an isometric, trace-preserving
star-algebra isomorphism of the two completed presented algebras. -/
theorem completed_iso_of_rank_iso (E : ConeUnitIso RA RB)
    (L : MatrixChainRealization RA CA tA τA) (R : MatrixChainRealization RB CB tB τB)
    (htrace : ∀ x, tB (E.equiv x) = tA x)
    (cA : Continuous τA) (cB : Continuous τB) :
    ∃ H : A ≃⋆ₐ[ℂ] B, Isometry H ∧ ∀ x, τB (H x) = τA x := by
  obtain ⟨Z, _, _⟩ := cofinal_zigzag E 0 0
  obtain ⟨M⟩ := Z.matrixIntertwining L R htrace
  exact M.completedIso cA cB

/-- The unconstrained isomorphism conclusion does not need trace compatibility:
forget the trace by giving both realizations the zero functional. -/
theorem completed_star_iso_of_rank_iso (E : ConeUnitIso RA RB)
    (L : MatrixChainRealization RA CA tA τA) (R : MatrixChainRealization RB CB tB τB) :
    ∃ H : A ≃⋆ₐ[ℂ] B, Isometry H := by
  let L0 : MatrixChainRealization RA CA 0 0 :=
    ⟨L.leg, L.injective, L.onto, L.point, L.transition, L.coherent, L.rank_transition,
      fun _ _ => rfl, by intro i j; simp [quotientWeights]⟩
  let R0 : MatrixChainRealization RB CB 0 0 :=
    ⟨R.leg, R.injective, R.onto, R.point, R.transition, R.coherent, R.rank_transition,
      fun _ _ => rfl, by intro i j; simp [quotientWeights]⟩
  have hA : Continuous (0 : A →ₗ[ℂ] ℂ) := continuous_const
  have hB : Continuous (0 : B →ₗ[ℂ] ℂ) := continuous_const
  obtain ⟨H, hH, _⟩ := completed_iso_of_rank_iso E L0 R0 (fun _ => rfl) hA hB
  exact ⟨H, hH⟩

end
end AFPrimeObstruction.QuotientRankIntertwining

#print axioms AFPrimeObstruction.QuotientRankIntertwining.MatrixIntertwining.completedIso
#print axioms AFPrimeObstruction.QuotientRankIntertwining.completed_iso_of_rank_iso

#print axioms AFPrimeObstruction.QuotientRankIntertwining.completed_star_iso_of_rank_iso
