import AFDenseEqualityAlgorithm
import AFProgramIndex

/-! Partial-recursiveness of bounded dense-name transport and equality. -/

namespace AFDenseEqualityIndex

open AFProgramIndex Encodable

theorem stageOf_primrec : Primrec stageOf := Primrec.fst.comp Primrec.unpair
theorem left_primrec : Primrec left := argA_primrec.comp queryOf_primrec
theorem right_primrec : Primrec right := argB_primrec.comp queryOf_primrec
theorem sourceOf_primrec : Primrec sourceOf := Primrec.fst.comp Primrec.unpair

theorem target_primrec : Primrec target :=
  Primrec.nat_max.comp (stageOf_primrec.comp left_primrec) (stageOf_primrec.comp right_primrec)

theorem compareToken_primrec : Primrec₂ compareToken :=
  (replyCode_primrec.comp (Primrec.option_some.comp
    (Primrec.encode.comp (Primrec.eq (α := ℕ)).decide))).to₂

theorem advance_partrec {step : ℕ → ℕ →. ℕ} (h : Partrec₂ step) :
    Partrec (fun p : (ℕ × ℕ) × ℕ => advance step p.1.1 p.1.2 p.2) := by
  have hs : Partrec₂ (fun (p : (ℕ × ℕ) × ℕ) (kv : ℕ × ℕ) => step p.1.1 kv.2) :=
    (h.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.snd)).to₂
  have hh := Partrec.nat_rec Computable.snd
    (Computable.snd.comp Computable.fst).partrec hs
  apply hh.of_eq
  rintro ⟨⟨e,c⟩,k⟩
  induction k with
  | zero => rfl
  | succ k ih => change _ = (advance step e c k).bind (step e); rw [← ih]; rfl

def leftPacket (n : ℕ) : (ℕ × ℕ) × ℕ :=
  ((sourceOf n, left n), target n - stageOf (left n))

def rightPacket (n : ℕ) : (ℕ × ℕ) × ℕ :=
  ((sourceOf n, right n), target n - stageOf (right n))

theorem leftPacket_primrec : Primrec leftPacket :=
  (sourceOf_primrec.pair left_primrec).pair
    (Primrec.nat_sub.comp target_primrec (stageOf_primrec.comp left_primrec))

theorem rightPacket_primrec : Primrec rightPacket :=
  (sourceOf_primrec.pair right_primrec).pair
    (Primrec.nat_sub.comp target_primrec (stageOf_primrec.comp right_primrec))

/-- Conditional on a numerically partial-recursive one-stage transport,
the actual two-arm alignment and comparison procedure is partial
recursive. No bound on the one-step run time is needed. -/
theorem comparePacked_partrec {step : ℕ → ℕ →. ℕ} (h : Partrec₂ step) :
    Nat.Partrec (comparePacked step) := by
  let loop := fun p : (ℕ × ℕ) × ℕ => advance step p.1.1 p.1.2 p.2
  have hLoop : Partrec loop := advance_partrec h
  have hL : Partrec (fun n => loop (leftPacket n)) :=
    Partrec.comp (f := loop) (g := leftPacket) hLoop leftPacket_primrec.to_comp
  have hR : Partrec (fun p : ℕ × ℕ => loop (rightPacket p.1)) :=
    Partrec.comp (f := fun n => loop (rightPacket n)) (g := Prod.fst)
      (Partrec.comp (f := loop) (g := rightPacket) hLoop rightPacket_primrec.to_comp)
      Computable.fst
  have hCompare : Computable₂ (fun (p : ℕ × ℕ) b => compareToken p.2 b) :=
    (compareToken_primrec.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
  have hBoth : Partrec (fun n => (loop (leftPacket n)).bind (fun a =>
      (loop (rightPacket n)).map (compareToken a))) :=
    hL.bind (hR.map hCompare).to₂
  exact Partrec.nat_iff.mp hBoth

theorem fastEqPacked_primrec : Primrec fastEqPacked :=
  compareToken_primrec.comp left_primrec right_primrec

theorem fastEqPacked_indices :
    ∃ factory : ℕ → ℕ, Primrec factory ∧
      ∀ e q, (Denumerable.ofNat Code (factory e)).eval q =
        Part.some (fastEqPacked (input e q)) :=
  specialize (Partrec.nat_iff.mp fastEqPacked_primrec.to_comp.partrec)

#print axioms fastEqPacked_indices
#print axioms compareToken_primrec
#print axioms fastEqPacked_primrec
#print axioms advance_partrec
#print axioms comparePacked_partrec
#print axioms comparePacked_of_equal_stage

end AFDenseEqualityIndex
