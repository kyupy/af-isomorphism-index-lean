import AFCompiledArithmeticTerms
import AFDenseScalarSyntax
import AFReserveDenseSeed
import AFProtocolTypedPostfixIndex
import AFReserveRecoveredClosed

/-! Reconstructed terminal argument for ordinary norm program numbers. -/
namespace AFExactFixedTargetRebuilt
open AFRecoveredUniformFamily AFProgramIndex
open AFDenseGeneratorEnumeration AFActualTermArithmetic
open AFProtocolNormUpper
open scoped Matrix.Norms.L2Operator

noncomputable abbrev F : Family := AFReserveDenseSeed.family

abbrev Source (c : AFRelativeJump.Code) (e : ℕ) : Prop :=
  ∃ Z : ℕ → ℕ, ∀ n,
    1 ∈ AFRelativeJump.eval (AFKBQueryComputability.asOracle Z) c (Nat.pair e n)

abbrev InClassAt (target x : ℕ) : Prop :=
  ∃ Z : ℕ → ℕ, ∀ n, AFProtocolNormUpper.testAt x target Z n = true

theorem seed_eq (e i : ℕ) :
    canonicalValue F e (enumerate F e i) = some (value F e i) := by
  obtain ⟨x,hx⟩ := enumerate_canonical F e i
  have hv : value F e i = AFRecoveredAmbientNames.denote (Pad F e) labels x := by
    rw [value,hx,AFRecoveredUniformFamily.decode_roundtrip]
    rfl
  rw [hx,hv,canonicalValue_encode]

theorem canonical_norm (dispatch : Nat.Partrec.Code)
    (hh : ∀ n, dispatch.eval n = Part.some (AFNormDenseNumeral.packed n))
    (e a p : ℕ) (z : Algebra F e) (hz : canonicalValue F e a = some z) :
    ∃ b : ℚ × ℚ, dispatch.eval (input e (mkQuery 5 a p)) =
      Part.some (replyCode (some (Encodable.encode b))) ∧
      (b.1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ eps p := by
  obtain ⟨x,rfl,rfl⟩ := canonicalValue_witness F e hz
  obtain ⟨b,hb,hl,hu,hw⟩ := AFNormDenseNumeral.packed_encloses (Pad F e) labels x e p
  refine ⟨b,(hh _).trans (congrArg Part.some hb),?_,?_,?_⟩
  · simpa only [AFRecoveredAmbientNames.denote_norm] using hl
  · simpa only [AFRecoveredAmbientNames.denote_norm] using hu
  · simpa only [eps,one_div,inv_pow] using hw

/-- The reduction lands in valid norm programs, irrespective of branch status.
The numerical predicate tests a raw input against one fixed target numeral. -/
def FixedTargetResult : Prop :=
  ∃ f : ℕ → ℕ, Primrec f ∧
    (∀ e, Valid (f e)
      (fun n => ‖foldTerm (value F e) (algOp (Algebra F e)) n‖)) ∧
    (∀ e, Nonempty (Algebra F e ≃⋆ₐ[ℂ] Algebra F 0) ↔ InClassAt (f 0) (f e)) ∧
    ∀ c : AFRelativeJump.Code, ∃ g : ℕ → ℕ, Primrec g ∧
      ∀ e, Source c e ↔ InClassAt (f 0) (g e)

theorem fixed_target : FixedTargetResult := by
  let d := AFArithmeticDispatcher.actualRun F
  have st := AFReserveRecoveredStage.staged AFUniversalAnalyticTree.uniform_primrec
  have hd : Nat.Partrec d := AFArithmeticDispatcher.actualRun_partrec F st.domain.to_comp st.before
  obtain ⟨raw,hraw⟩ := AFTermPostfixLower.ordinary_code hd
  obtain ⟨dispatch,hdisp⟩ := AFNormDenseNumeral.ordinary_code
  have hseed := enumerate_computable F (stageDims_computable F AFReserveDenseSeed.universal_stage)
  have hhandler (e : ℕ) : AFTermPostfixLower.ValidHandlers d e (canonicalValue F e) :=
    canonicalHandlers F e (AFArithmeticDispatcher.actualTermReplies F e)
  obtain ⟨lower,hLower⟩ := ordinary_tree_lowerer raw d hraw
    AFDenseScalarSyntax.canon_primrec AFDenseScalarSyntax.canon_exact hseed
    (Algebra F) (canonicalValue F) (value F) seed_eq hhandler
  choose name hname hv using hLower
  let f := uniformNormIndex dispatch lower
  have hf : Primrec f := uniformNormIndex_primrec dispatch lower
  have hvd (e : ℕ) : Valid (f e)
      (fun n => ‖foldTerm (value F e) (algOp (Algebra F e)) n‖) :=
    valid_uniformNormIndex dispatch lower e (name e) _ (hname e)
      (fun t p => canonical_norm dispatch hdisp e _ p _ (hv e t))
  have hden (e : ℕ) := foldedDense_of_generators (value F e) (algOp (Algebra F e))
    (value_dense F e)
  have hIso (e : ℕ) : Nonempty (Algebra F e ≃⋆ₐ[ℂ] Algebra F 0) ↔
      InClassAt (f 0) (f e) :=
    starIso_iff_oneFunctionAllNat _ _ (hden e) (hden 0) (hvd e) (hvd 0)
  refine ⟨f,hf,hvd,hIso,?_⟩
  intro c
  obtain ⟨b,hb,hbranch⟩ := AFUniversalAnalyticTree.primitive_recursive_many_one c
  refine ⟨fun e => f (b e + 1),hf.comp (Primrec.succ.comp hb),?_⟩
  intro e
  have hClosed := (AFReserveRecoveredClosed.closed AFUniversalAnalyticTree.uniform_primrec).2.2 (b e)
  exact (hbranch e).trans (hClosed.2.2.2.symm.trans (hIso (b e + 1)))

#print axioms fixed_target
/-- For every valid presentation, not only the ones in the reducing family,
the raw predicate agrees with isomorphism to the fixed C*-algebra. -/
theorem fixed_target_every_valid :
    ∃ t : ℕ,
      (∀ (A : Type) [CStarAlgebra A] (g : ℕ → A) (j : ℕ),
        DenseRange (foldTerm g (algOp A)) →
        Valid j (fun n => ‖foldTerm g (algOp A) n‖) →
        (Nonempty (A ≃⋆ₐ[ℂ] Algebra F 0) ↔ InClassAt t j)) ∧
      ∀ c : AFRelativeJump.Code, ∃ h : ℕ → ℕ, Primrec h ∧
        ∀ e, Source c e ↔ InClassAt t (h e) := by
  obtain ⟨f,_,hv,_,hr⟩ := fixed_target
  refine ⟨f 0,?_,hr⟩
  intro A inst g j hd hj
  exact starIso_iff_oneFunctionAllNat g (value F 0) hd
    (foldedDense_of_generators _ _ (value_dense F 0)) hj (hv 0)

#print axioms fixed_target_every_valid

/-- The genuine semantic index set. A number is in it only when it is
a valid presentation of some C*-algebra isomorphic to the fixed target. -/
def NamesTarget (j : ℕ) : Prop :=
  ∃ A : Type, ∃ I : CStarAlgebra A,
    letI : CStarAlgebra A := I
    ∃ g : ℕ → A, DenseRange (foldTerm g (algOp A)) ∧
      Valid j (fun n => ‖foldTerm g (algOp A) n‖) ∧
      Nonempty (A ≃⋆ₐ[ℂ] Algebra F 0)

theorem namesTarget_on_valid {A : Type} [CStarAlgebra A] (g : ℕ → A) {j : ℕ}
    (hg : DenseRange (foldTerm g (algOp A)))
    (hv : Valid j (fun n => ‖foldTerm g (algOp A) n‖)) :
    NamesTarget j ↔ Nonempty (A ≃⋆ₐ[ℂ] Algebra F 0) := by
  constructor
  · rintro ⟨B,instB,u,hu,hw,hIso⟩
    let _ : CStarAlgebra B := instB
    obtain ⟨e⟩ := sameIndex_iso g u hg hu hv hw
    obtain ⟨h⟩ := hIso
    exact ⟨e.trans h⟩
  · intro h
    exact ⟨A,inferInstance,g,hg,hv,h⟩

/-- Hardness for the exact semantic set itself, with no promise on its
numerical domain; the reducing programs are valid on all source inputs. -/
theorem genuine_raw_hardness (c : AFRelativeJump.Code) :
    ∃ r : ℕ → ℕ, Primrec r ∧ ∀ e, Source c e ↔ NamesTarget (r e) := by
  obtain ⟨f,hf,hv,_,_⟩ := fixed_target
  obtain ⟨b,hb,hbranch⟩ := AFUniversalAnalyticTree.primitive_recursive_many_one c
  refine ⟨fun e => f (b e + 1),hf.comp (Primrec.succ.comp hb),?_⟩
  intro e
  let k := b e + 1
  have hClosed := (AFReserveRecoveredClosed.closed AFUniversalAnalyticTree.uniform_primrec).2.2 (b e)
  have d := foldedDense_of_generators (value F k) (algOp (Algebra F k)) (value_dense F k)
  exact (hbranch e).trans (hClosed.2.2.2.symm.trans
    (namesTarget_on_valid (value F k) d (hv k)).symm)

#print axioms genuine_raw_hardness

end AFExactFixedTargetRebuilt
