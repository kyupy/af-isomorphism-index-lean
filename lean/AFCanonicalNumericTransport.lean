import AFNumericPacketCodec
import AFActualNumericTransport

/-! The repacketizing code is for the existing AFDenseStageCode
Encodable instance, including its dependent block indices. -/

namespace AFActualNumericTransport

open AFNumericTransport AFDenseStageCode Encodable

private theorem encode_list_content {T : Type*} [Encodable T] (l : List T) :
    encode (l.map encode) = encode l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons, Encodable.encode_list_cons, Encodable.encode_nat, ih]

private theorem encode_finPi_content {d : ℕ} {β : Fin d → Type*}
    [∀ i, Encodable (β i)] (f : ∀ i, β i) :
    encode f = packRow (List.ofFn fun i => encode (f i)) := by
  unfold packRow
  rw [tagList_ofFn]
  have hf : encode f =
      encode (List.Vector.toList (List.Vector.ofFn (fun i => (⟨i,f i⟩ : Sigma β)))) := rfl
  rw [hf, List.Vector.toList_ofFn, ← encode_list_content]
  simp only [List.map_ofFn]
  rfl

def serializeBlock {d : ℕ} (x : Fin d → Fin d → QI) : Rows :=
  List.ofFn fun u => List.ofFn fun v => encode (x u v)

theorem packBlock_serializeBlock {d : ℕ} (x : Fin d → Fin d → QI) :
    packBlock (serializeBlock x) = encode x := by
  simp only [packBlock, serializeBlock, List.map_ofFn]
  rw [encode_finPi_content]
  apply congrArg packRow
  apply congrArg List.ofFn
  funext u
  exact (encode_finPi_content (x u)).symm

variable {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ} {m : Matrix (Fin s) (Fin r) ℕ}

theorem pack_serialize (x : Dense a) : pack (serialize x) = encode x := by
  have hs : (serialize x).map packBlock =
      List.ofFn (fun i : Fin r =>
        encode (fun (u v : Fin (a i)) => x i u v)) := by
    rw [serialize, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact packBlock_serializeBlock (fun (u v : Fin (a i)) => x i u v)
  rw [pack, hs]
  exact (encode_finPi_content (f := fun (i : Fin r) (u v : Fin (a i)) => x i u v)).symm

/-- A numeric one-step rule using a supplied layout produces the exact
old raw symbol numeral, not only an equivalent object under decoding. -/
theorem oneStepCode_exact (h : AFBratteli.UnitalDims a b m) (n : ℕ) (x : Dense a) :
    oneStepCode (encode (0 : QI)) (actualPlan h) (Nat.pair n (encode x)) =
      Nat.pair (n+1) (encode (transport h x)) := by
  simp only [oneStepCode, Nat.unpair_pair]
  rw [← pack_serialize x, unpack_pack, copyPacket_transport, pack_serialize]

variable (α : Type*) [Preorder α] [DecidableLT α] [DecidableEq α] [Encodable α]
  (p : ℕ → ℕ)

/-- Specialization to the actual canonical successor in the AF scheduler.
Only production of this concrete layout from source-machine indices
remains external to the finite numeric transport kernel. -/
theorem computed_oneStepCode (x : Symbol α p) :
    oneStepCode (encode (0 : QI)) (actualPlan (AFExecutablePresentation.unit_dimensions α p x.1))
      (symbolCode α p x) =
        symbolCode α p ⟨x.1+1, computedTransport α p x.1 x.2⟩ := by
  obtain ⟨n,x⟩ := x
  exact oneStepCode_exact (AFExecutablePresentation.unit_dimensions α p n) n x

#print axioms packBlock_serializeBlock
#print axioms pack_serialize
#print axioms oneStepCode_exact
#print axioms computed_oneStepCode

end AFActualNumericTransport
