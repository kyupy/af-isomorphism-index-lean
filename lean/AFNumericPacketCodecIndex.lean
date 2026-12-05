import AFNumericTransportIndex
import AFNumericPacketCodec

/-! Primitive-recursive transformations of the numeric dense symbols,
including the exact dependent-packet list shape and Sigma index. -/

namespace AFNumericTransport

open Primrec Encodable Denumerable

theorem tagList_primrec : Primrec tagList := by
  have hget : Primrec (fun p : List ℕ × ℕ => (p.1[p.2]?).getD 0) :=
    option_getD.comp (list_getElem?.comp fst snd) (const 0)
  have hentry : Primrec₂ (fun (x : List ℕ) (i : ℕ) => Nat.pair i ((x[i]?).getD 0)) :=
    (Primrec.encode.comp (snd.pair hget)).to₂
  exact list_map (list_range.comp list_length) hentry

theorem packRow_primrec : Primrec packRow := Primrec.encode.comp tagList_primrec

theorem unpackRow_primrec : Primrec unpackRow :=
  list_map (Primrec.ofNat (List ℕ)) ((snd.comp unpair).comp snd).to₂

theorem packBlock_primrec : Primrec packBlock :=
  packRow_primrec.comp (list_map Primrec.id (packRow_primrec.comp snd).to₂)

theorem unpackBlock_primrec : Primrec unpackBlock :=
  list_map unpackRow_primrec (unpackRow_primrec.comp snd).to₂

theorem pack_primrec : Primrec pack :=
  packRow_primrec.comp (list_map Primrec.id (packBlock_primrec.comp snd).to₂)

theorem unpack_primrec : Primrec unpack :=
  list_map unpackRow_primrec (unpackBlock_primrec.comp snd).to₂

theorem oneStepCode_primrec (zeroCode : ℕ) : Primrec₂ (oneStepCode zeroCode) := by
  have hu : Primrec (fun p : Plan × ℕ => (p.2).unpair) := unpair.comp snd
  have hcopy : Primrec (fun p : Plan × ℕ => copyPacket zeroCode (unpack p.2.unpair.2) p.1) :=
    (copyPacket_primrec zeroCode).comp (unpack_primrec.comp (snd.comp hu)) fst
  exact (Primrec.encode.comp ((succ.comp (fst.comp hu)).pair (pack_primrec.comp hcopy))).to₂

theorem fixed_oneStepCode_primrec (zeroCode : ℕ) (plan : Plan) :
    Primrec (oneStepCode zeroCode plan) :=
  (oneStepCode_primrec zeroCode).comp (const plan) Primrec.id

theorem suppliedPlan_step_computable (zeroCode : ℕ) {provide : ℕ → ℕ → Plan}
    (h : Computable₂ provide) :
    Computable₂ (fun e name => oneStepCode zeroCode (provide e name) name) :=
  ((oneStepCode_primrec zeroCode).to_comp.comp h Computable.snd).to₂

#print axioms suppliedPlan_step_computable
#print axioms pack_primrec
#print axioms unpack_primrec
#print axioms oneStepCode_primrec

end AFNumericTransport
