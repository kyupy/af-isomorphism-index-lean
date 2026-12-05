import AFProgramProtocol
import AFNormMatrixHandler
import AFNormScalarPacket
import AFCanonicalNumericTransport
import AFNumericPacketCodecIndex

/-! The tag-5 numerical kernel works directly on a canonical dense
symbol numeral. The number of rows of each decoded square block gives
its dimension, so this path does not query the source diagram. -/
namespace AFNormDenseNumeral

open AFDenseStageCode AFNumericTransport AFActualNumericTransport
open AFNormScalarPacket AFNormMatrixPacket AFNormMatrixHandler

def matrixOfRows (b : Rows) : Mat := b.map fun row => row.map rawGaussian

theorem matrixOfRows_primrec : Primrec matrixOfRows :=
  Primrec.list_map Primrec.id (Primrec.list_map Primrec.snd
    (rawGaussian_primrec.comp Primrec.snd).to₂).to₂

def blockOfRows (b : Rows) : ℕ × Mat := (b.length, matrixOfRows b)

theorem blockOfRows_primrec : Primrec blockOfRows :=
  Primrec.pair Primrec.list_length matrixOfRows_primrec

/-- The first argument is a complete Sigma-symbol numeral, and the
second is the requested precision. -/
def packetOfName (name p : ℕ) : RawPacket :=
  (p, (unpack name.unpair.2).map blockOfRows)

theorem packetOfName_primrec : Primrec₂ packetOfName :=
  (Primrec.pair Primrec.snd (Primrec.list_map
    (unpack_primrec.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
    (blockOfRows_primrec.comp Primrec.snd).to₂)).to₂

theorem matrixOfRows_represents {d : ℕ} (x : Fin d → Fin d → QI) :
    represented d (matrixOfRows (serializeBlock x)) = x := by
  funext i j
  simp [represented, AFNormMatrixPacket.get, matrixOfRows, serializeBlock, List.map_ofFn,
    Function.comp_def, List.getD_eq_getElem?_getD, rawGaussian_exact]

theorem packetOfName_canonical {r : ℕ} {d : Fin r → ℕ} (x : Dense d) (i p : ℕ) :
    packetOfName (Nat.pair i (Encodable.encode x)) p =
      (p, List.ofFn fun j => (d j, matrixOfRows (serializeBlock (x j)))) := by
  rw [packetOfName, Nat.unpair_pair, ← pack_serialize x, unpack_pack]
  simp [serialize, List.map_ofFn, Function.comp_def, blockOfRows, serializeBlock]

/-- Output is a protocol reply: one plus the canonical encoding of
the rational lower and upper endpoints. -/
def token (name p : ℕ) : ℕ := runPacket (packetOfName name p) + 1

theorem token_primrec : Primrec₂ token :=
  ((Primrec.succ.comp runPacket_primrec).comp packetOfName_primrec).to₂

theorem token_canonical {r : ℕ} {d : Fin r → ℕ} (x : Dense d) (i p : ℕ) :
    token (Nat.pair i (Encodable.encode x)) p =
      Encodable.encode (AFEffectiveStageNorm.stageBracket x p) + 1 := by
  unfold token
  rw [packetOfName_canonical, runPacket_exact x p _ (fun j => matrixOfRows_represents (x j))]

variable (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
  (labels : ℕ → ℕ)

theorem token_symbol (x : Symbol α labels) (p : ℕ) :
    token (symbolCode α labels x) p =
      Encodable.encode (AFEffectiveStageNorm.stageBracket x.2 p) + 1 := by
  obtain ⟨i,x⟩ := x
  exact token_canonical x i p

open AFProgramIndex
open scoped Matrix.Norms.L2Operator

/-- Tag-5 branch of the paired source/query interpreter. The caller
dispatches on the tag; there is no assumption about the source index. -/
def packed (n : ℕ) : ℕ := token (argA (queryOf n)) (argB (queryOf n))

theorem packed_primrec : Primrec packed := by
  have hu : Primrec (fun n : ℕ => (queryOf n).unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  exact token_primrec.comp (Primrec.fst.comp hu) (Primrec.snd.comp hu)

theorem packed_tag5 (x : Symbol α labels) (e p : ℕ) :
    packed (input e (mkQuery 5 (symbolCode α labels x) p)) =
      replyCode (some (Encodable.encode (AFEffectiveStageNorm.stageBracket x.2 p))) := by
  simpa only [packed, query_input, argA_mkQuery, argB_mkQuery, replyCode] using token_symbol α labels x p

/-- The actual successful reply specifies a certified real operator-norm
interval for each canonical name and arbitrary requested precision. -/
theorem packed_encloses (x : Symbol α labels) (e p : ℕ) :
    ∃ b : ℚ × ℚ, packed (input e (mkQuery 5 (symbolCode α labels x) p)) =
      replyCode (some (Encodable.encode b)) ∧
      (b.1 : ℝ) ≤ ‖interpret x.2‖ ∧ ‖interpret x.2‖ ≤ (b.2 : ℝ) ∧
      b.2 - b.1 ≤ 1 / (2^p : ℚ) := by
  exact ⟨_, packed_tag5 α labels x e p, AFEffectiveStageNorm.stageBracket_correct x.2 p⟩

/-- An ordinary machine on the actual source/query protocol. On
malformed names this total extension may return a nonzero answer. -/
theorem ordinary_code :
    ∃ c : Nat.Partrec.Code, ∀ n, c.eval n = Part.some (packed n) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp packed_primrec.to_comp.partrec)
  exact ⟨c,congrFun hc⟩

end AFNormDenseNumeral

#print axioms AFNormDenseNumeral.packetOfName_primrec
#print axioms AFNormDenseNumeral.matrixOfRows_represents
#print axioms AFNormDenseNumeral.token_primrec
#print axioms AFNormDenseNumeral.packed_tag5
#print axioms AFNormDenseNumeral.packed_encloses
#print axioms AFNormDenseNumeral.ordinary_code
