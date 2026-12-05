import AFDenseNameValidity
import RecoveredUniformFamily
import Mathlib.Computability.PartrecCode

/-! Total enumeration of the actual Gaussian-rational dense subalgebra.
Malformed numerals map to the initial chart zero. Only computation of the
stage dimension list is external to the enumeration. -/
namespace AFDenseGeneratorEnumeration

open AFDenseStageCode AFDenseNameValidity AFNumericTransport AFActualNumericTransport
open AFRecoveredUniformFamily AFExecutablePresentation AFRecoveredAmbientNames
open scoped Matrix.Norms.L2Operator

def zeroWord : ℕ := Nat.pair 0 (pack [[[Encodable.encode (0 : QI)]]])

def word (dims : ℕ → ℕ → List ℕ) (zero : ℕ → ℕ) (e n : ℕ) : ℕ :=
  bif valid (dims e n.unpair.1) n.unpair.2 then n else zero e

theorem word_computable {dims : ℕ → ℕ → List ℕ} {zero : ℕ → ℕ}
    (h : Computable₂ dims) (hz : Computable zero) : Computable₂ (word dims zero) := by
  have h1 := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd : Primrec fun p : ℕ × ℕ => p.2))
  have h2 := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd : Primrec fun p : ℕ × ℕ => p.2))
  exact (Computable.cond (valid_primrec.to_comp.comp
    (h.comp Computable.fst h1.to_comp) h2.to_comp) Computable.snd
    (hz.comp Computable.fst)).to₂

def stageDims (F : Family) (e i : ℕ) : List ℕ :=
  List.ofFn (dimension (Pad F e) labels i)

theorem stageDims_eq (F : Family) (e i : ℕ) :
    stageDims F e i = (stage F e i).map Prod.fst := by
  exact List.ofFn_getElem_eq_map _ Prod.fst

theorem stageDims_computable (F : Family) (h : Computable₂ (stage F)) :
    Computable₂ (stageDims F) := by
  let f (p : ℕ × ℕ) := (stage F p.1 p.2).map Prod.fst
  have hf : Computable f :=
    (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp.comp h
  exact (hf.of_eq fun p => (stageDims_eq F p.1 p.2).symm).to₂

def zeroSymbol (F : Family) (e : ℕ) : Name F e := ⟨0,0⟩

theorem zeroWord_exact (F : Family) (e : ℕ) :
    zeroWord = encode F e (zeroSymbol F e) := by
  change Nat.pair 0 (pack [[[Encodable.encode (0 : QI)]]]) =
    Nat.pair 0 (Encodable.encode (0 : Dense (dimension (Pad F e) labels 0)))
  rw [← pack_serialize]
  rfl

theorem name_valid_iff (F : Family) (e n : ℕ) :
    valid (stageDims F e n.unpair.1) n.unpair.2 = true ↔
      ∃ x : Name F e, encode F e x = n := by
  obtain ⟨i,c,rfl⟩ : ∃ i c, Nat.pair i c = n :=
    ⟨n.unpair.1,n.unpair.2,Nat.pair_unpair n⟩
  rw [Nat.unpair_pair, stageDims, valid_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨i,x⟩,congrArg (Nat.pair i) hx⟩
  · rintro ⟨⟨j,x⟩, hx⟩
    change Nat.pair j (Encodable.encode x) = Nat.pair i c at hx
    have hh := congrArg Nat.unpair hx
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hh
    obtain ⟨rfl,hc⟩ := hh
    exact ⟨x,hc⟩

/-- Ordinary total numeric enumeration. Its range is exactly the
canonical dense names, including the genuine zero at the initial stage. -/
def enumerate (F : Family) : ℕ → ℕ → ℕ := word (stageDims F) (fun _ => zeroWord)

theorem enumerate_computable (F : Family) (h : Computable₂ (stageDims F)) :
    Computable₂ (enumerate F) :=
  word_computable h (Computable.const zeroWord)

theorem enumerate_fixed (F : Family) (e : ℕ) (x : Name F e) :
    enumerate F e (encode F e x) = encode F e x := by
  have h := (name_valid_iff F e (encode F e x)).2 ⟨x,rfl⟩
  simp [enumerate,word,h]

theorem enumerate_invalid (F : Family) (e n : ℕ)
    (h : ¬ ∃ x : Name F e, encode F e x = n) :
    enumerate F e n = zeroWord := by
  cases hv : valid (stageDims F e n.unpair.1) n.unpair.2
  · simp [enumerate,word,hv]
  · exact (h ((name_valid_iff F e n).mp hv)).elim

theorem enumerate_canonical (F : Family) (e n : ℕ) :
    ∃ x : Name F e, enumerate F e n = encode F e x := by
  by_cases h : ∃ x : Name F e, encode F e x = n
  · obtain ⟨x,rfl⟩ := h
    exact ⟨x,enumerate_fixed F e x⟩
  · exact ⟨zeroSymbol F e,(enumerate_invalid F e n h).trans (zeroWord_exact F e)⟩

theorem enumerate_range (F : Family) (e : ℕ) :
    Set.range (enumerate F e) = Set.range (encode F e) := by
  ext v
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨x,h⟩ := enumerate_canonical F e n
    exact ⟨x,h.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,enumerate_fixed F e x⟩

theorem enumerate_decodes (F : Family) (e n : ℕ) :
    ∃ x : Name F e, decodeValue F e (enumerate F e n) = some (denote (Pad F e) labels x) := by
  obtain ⟨x,h⟩ := enumerate_canonical F e n
  exact ⟨x,h ▸ AFRecoveredUniformFamily.decode_roundtrip F e x⟩

noncomputable def value (F : Family) (e n : ℕ) : Algebra F e :=
  (decodeValue F e (enumerate F e n)).getD 0

theorem value_on_name (F : Family) (e : ℕ) (x : Name F e) :
    value F e (encode F e x) = denote (Pad F e) labels x := by
  rw [value,enumerate_fixed,AFRecoveredUniformFamily.decode_roundtrip]
  rfl

theorem zero_denote (F : Family) (e : ℕ) :
    denote (Pad F e) labels (zeroSymbol F e) = 0 := by
  have hz : interpret (0 : Dense (dimension (Pad F e) labels 0)) = 0 := by
    funext i u v
    exact scalar_zero
  change (Seq (Pad F e) labels).completedLeg 0
    (permute (ordering (Pad F e) labels 0)
      (interpret (0 : Dense (dimension (Pad F e) labels 0)))) = 0
  rw [hz, map_zero]
  exact map_zero ((Seq (Pad F e) labels).completedLeg 0)

theorem invalid_value_zero (F : Family) (e n : ℕ)
    (h : ¬ ∃ x : Name F e, encode F e x = n) :
    value F e n = 0 := by
  rw [value, enumerate_invalid F e n h, zeroWord_exact F e,
    AFRecoveredUniformFamily.decode_roundtrip, Option.getD_some, zero_denote]

theorem value_range (F : Family) (e : ℕ) :
    Set.range (value F e) = Set.range (denote (Pad F e) labels) := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨x,h⟩ := enumerate_decodes F e n
    exact ⟨x,by simp [value,h]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨encode F e x,value_on_name F e x⟩

theorem value_dense (F : Family) (e : ℕ) : DenseRange (value F e) := by
  apply (denote_dense (Pad F e) labels).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨encode F e x, value_on_name F e x⟩

theorem ordinary_code (F : Family) (h : Computable₂ (stageDims F)) :
    ∃ c : Nat.Partrec.Code, ∀ n,
      c.eval n = Part.some (enumerate F n.unpair.1 n.unpair.2) := by
  have h₀ : Computable (fun n : ℕ => enumerate F n.unpair.1 n.unpair.2) :=
    (enumerate_computable F h).comp (Primrec.fst.comp Primrec.unpair).to_comp
      (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h₀.partrec)
  exact ⟨c,congrFun hc⟩

theorem ordinary_code_from_stage (F : Family) (h : Computable₂ (stage F)) :
    ∃ c : Nat.Partrec.Code, ∀ n,
      c.eval n = Part.some (enumerate F n.unpair.1 n.unpair.2) :=
  ordinary_code F (stageDims_computable F h)

end AFDenseGeneratorEnumeration

#print axioms AFDenseGeneratorEnumeration.name_valid_iff
#print axioms AFDenseGeneratorEnumeration.enumerate_range
#print axioms AFDenseGeneratorEnumeration.value_range
#print axioms AFDenseGeneratorEnumeration.invalid_value_zero
#print axioms AFDenseGeneratorEnumeration.value_dense
#print axioms AFDenseGeneratorEnumeration.ordinary_code
