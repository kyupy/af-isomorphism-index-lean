import AFDenseGeneratorEnumeration
import AFNormDenseNumeral

/-! One total ordinary numerical program emits the canonical dense seed
and its certified norm reply. The computation uses the actual finite
stage, and the enclosure applies after inclusion into the completion. -/
namespace AFDenseSeedNorm

open AFRecoveredUniformFamily AFRecoveredAmbientNames AFProgramIndex
open AFDenseGeneratorEnumeration
open scoped Matrix.Norms.L2Operator

abbrev Input := ℕ × ℕ × ℕ
abbrev Output := ℕ × ℕ

def packet (F : Family) (q : Input) : Output :=
  let seed := enumerate F q.1 q.2.1
  (seed, AFNormDenseNumeral.token seed q.2.2)

theorem packet_computable (F : Family)
    (h : Computable₂ (stage F)) : Computable (packet F) := by
  have hx : Computable (fun q : Input => enumerate F q.1 q.2.1) :=
    (enumerate_computable F (stageDims_computable F h)).comp Computable.fst
      (Computable.fst.comp Computable.snd)
  exact Computable.pair hx
    (AFNormDenseNumeral.token_primrec.to_comp.comp hx (Computable.snd.comp Computable.snd))

theorem packet_protocol (F : Family) (e n p : ℕ) :
    (packet F (e,n,p)).2 =
      AFNormDenseNumeral.packed (input e (mkQuery 5 (packet F (e,n,p)).1 p)) := by
  simp only [packet, AFNormDenseNumeral.packed, query_input, argA_mkQuery, argB_mkQuery]

theorem packet_exact (F : Family) (e n p : ℕ) :
    ∃ x : Name F e, ∃ b : ℚ × ℚ,
      (packet F (e,n,p)).1 = encode F e x ∧
      decodeValue F e (packet F (e,n,p)).1 = some (denote (Pad F e) labels x) ∧
      (packet F (e,n,p)).2 = replyCode (some (Encodable.encode b)) ∧
      (b.1 : ℝ) ≤ ‖value F e n‖ ∧ ‖value F e n‖ ≤ (b.2 : ℝ) ∧
      b.2 - b.1 ≤ 1 / (2^p : ℚ) := by
  obtain ⟨x,hx⟩ := enumerate_canonical F e n
  have hd : decodeValue F e (enumerate F e n) = some (denote (Pad F e) labels x) := by
    rw [hx, AFRecoveredUniformFamily.decode_roundtrip]
  have hv : value F e n = denote (Pad F e) labels x := by simp [value,hd]
  have hnorm := AFEffectiveStageNorm.stageBracket_correct x.2 p
  refine ⟨x, AFEffectiveStageNorm.stageBracket x.2 p, hx, hd, ?_, ?_⟩
  · change AFNormDenseNumeral.token (enumerate F e n) p =
      Encodable.encode (AFEffectiveStageNorm.stageBracket x.2 p) + 1
    rw [hx]
    exact AFNormDenseNumeral.token_symbol (Pad F e) labels x p
  · simpa only [hv, denote_norm] using hnorm

def run (F : Family) (n : ℕ) : ℕ :=
  Encodable.encode (packet F (n.unpair.1, n.unpair.2.unpair))

theorem run_computable (F : Family) (h : Computable₂ (stage F)) :
    Computable (run F) :=
  Computable.encode.comp ((packet_computable F h).comp
    (Computable.pair (Primrec.fst.comp Primrec.unpair).to_comp
      (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)).to_comp))

theorem ordinary_seed_norm_code (F : Family) (h : Computable₂ (stage F)) :
    ∃ c : Nat.Partrec.Code, ∀ n, c.eval n = Part.some (run F n) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (run_computable F h).partrec)
  exact ⟨c,congrFun hc⟩

theorem dense_program_contract (F : Family) (h : Computable₂ (stage F)) :
    (∃ c : Nat.Partrec.Code, ∀ n, c.eval n = Part.some (run F n)) ∧
    ∀ e, DenseRange (value F e) :=
  ⟨ordinary_seed_norm_code F h, value_dense F⟩

end AFDenseSeedNorm

#print axioms AFDenseSeedNorm.packet_protocol
#print axioms AFDenseSeedNorm.packet_exact
#print axioms AFDenseSeedNorm.ordinary_seed_norm_code
#print axioms AFDenseSeedNorm.dense_program_contract
