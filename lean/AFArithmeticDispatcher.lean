import AFArithmeticPacket
import AFDenseEqualityIndex
import AFDenseEqualityActual
import AFActualProgramQueries

namespace AFArithmeticDispatcher
set_option maxHeartbeats 200000
open AFProgramIndex AFDenseEqualityIndex AFDenseEqualityActual
open AFDenseStageCode AFDenseSymbolArithmetic AFActualNumericTransport AFArithmeticPacket AFNumericTransport
open AFRecoveredUniformFamily

abbrev Dims := ℕ → ℕ → List ℕ
abbrev Step := ℕ → ℕ → Part ℕ

def succeed (j : ℕ) (P : Packet) : ℕ :=
  replyCode (some (Nat.pair j (pack P)))
def payload (a : ℕ) : Packet := unpack a.unpair.2
def tagOf (n : ℕ) : ℕ := tag (queryOf n)

def binaryResult (d : Dims) (n a b : ℕ) : ℕ :=
  let j := target n
  let l := d (sourceOf n) j
  succeed j (if tagOf n = 0 then pAdd l (payload a) (payload b)
    else pMul l (payload a) (payload b))

def aligned (step : Step) (p : (ℕ × ℕ) × ℕ) : Part ℕ := advance step p.1.1 p.1.2 p.2

def binary (d : Dims) (step : Step) (n : ℕ) : Part ℕ :=
  (aligned step (leftPacket n)).bind fun a =>
    (aligned step (rightPacket n)).map (binaryResult d n a)

def starResult (d : Dims) (n : ℕ) : ℕ :=
  let j := stageOf (left n)
  succeed j (pStar (d (sourceOf n) j) (payload (left n)))

def scaleResult (d : Dims) (n : ℕ) : ℕ :=
  let j := stageOf (right n)
  succeed j (pScale (d (sourceOf n) j) (left n) (payload (right n)))

def unitResult (d : Dims) (b : Bool) (n : ℕ) : ℕ :=
  succeed 0 (pConst (d (sourceOf n) 0) b)

def simple (d : Dims) (n : ℕ) : ℕ :=
  if tagOf n = 2 then starResult d n
  else if tagOf n = 3 then scaleResult d n
  else if tagOf n = 7 then unitResult d false n
  else if tagOf n = 8 then unitResult d true n
  else 0

def run (d : Dims) (step : Step) (n : ℕ) : Part ℕ :=
  if tagOf n ≤ 1 then binary d step n else Part.some (simple d n)

section Comp
open Computable

theorem succeed_primrec : Primrec₂ succeed :=
  (replyCode_primrec.comp (Primrec.option_some.comp (Primrec₂.natPair.comp
    Primrec.fst (pack_primrec.comp Primrec.snd)))).to₂

theorem payload_primrec : Primrec payload :=
  unpack_primrec.comp (Primrec.snd.comp Primrec.unpair)

theorem tagOf_primrec : Primrec tagOf := tag_primrec.comp queryOf_primrec

theorem tagTest_primrec (k : ℕ) : Primrec (fun n => decide (tagOf n = k)) :=
  (Primrec.eq.comp tagOf_primrec (Primrec.const k)).decide

variable {d : Dims}

theorem binaryResult_c (hd : Computable₂ d) :
    Computable (fun n : ℕ × ℕ × ℕ => binaryResult d n.1 n.2.1 n.2.2) := by
  have ht := target_primrec.to_comp.comp (fst : Computable (Prod.fst : ℕ × ℕ × ℕ → ℕ))
  have hd' := hd.comp (sourceOf_primrec.to_comp.comp fst) ht
  have ha := payload_primrec.to_comp.comp (fst.comp (snd : Computable (Prod.snd : ℕ × ℕ × ℕ → ℕ × ℕ)))
  have hb := payload_primrec.to_comp.comp (snd.comp (snd : Computable (Prod.snd : ℕ × ℕ × ℕ → ℕ × ℕ)))
  have h := Computable.cond ((tagTest_primrec 0).to_comp.comp fst) (cAdd hd' ha hb) (cMul hd' ha hb)
  refine (succeed_primrec.to_comp.comp ht h).of_eq ?_
  intro n
  by_cases hh : tagOf n.1 = 0 <;> simp [binaryResult, hh]

theorem binary_pr {step : Step} (hd : Computable₂ d) (hs : Partrec₂ step) :
    Partrec (binary d step) := by
  let loop := fun p : (ℕ × ℕ) × ℕ => advance step p.1.1 p.1.2 p.2
  have hLoop : Partrec loop := advance_partrec hs
  have hL : Partrec (fun n => loop (leftPacket n)) :=
    Partrec.comp (f := loop) (g := leftPacket) hLoop leftPacket_primrec.to_comp
  have hR : Partrec (fun p : ℕ × ℕ => loop (rightPacket p.1)) :=
    Partrec.comp (f := fun n => loop (rightPacket n)) (g := Prod.fst)
      (Partrec.comp (f := loop) (g := rightPacket) hLoop rightPacket_primrec.to_comp) fst
  have hMap : Computable₂ (fun (p : ℕ × ℕ) b => binaryResult d p.1 p.2 b) :=
    ((binaryResult_c hd).comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂
  exact hL.bind (hR.map hMap).to₂

theorem star_c (hd : Computable₂ d) : Computable (starResult d) := by
  have ht := (stageOf_primrec.comp left_primrec).to_comp
  exact succeed_primrec.to_comp.comp ht
    (cStar (hd.comp sourceOf_primrec.to_comp ht) (payload_primrec.comp left_primrec).to_comp)

theorem scale_c (hd : Computable₂ d) : Computable (scaleResult d) := by
  have ht := (stageOf_primrec.comp right_primrec).to_comp
  exact succeed_primrec.to_comp.comp ht
    (cScale (hd.comp sourceOf_primrec.to_comp ht) left_primrec.to_comp
      (payload_primrec.comp right_primrec).to_comp)

theorem unit_c (hd : Computable₂ d) (b : Bool) : Computable (unitResult d b) :=
  succeed_primrec.to_comp.comp (const 0)
    (cConst (hd.comp sourceOf_primrec.to_comp (const 0)) (const b))

theorem simple_c (hd : Computable₂ d) : Computable (simple d) := by
  refine (Computable.cond (tagTest_primrec 2).to_comp (star_c hd)
    (Computable.cond (tagTest_primrec 3).to_comp (scale_c hd)
      (Computable.cond (tagTest_primrec 7).to_comp (unit_c hd false)
        (Computable.cond (tagTest_primrec 8).to_comp (unit_c hd true) (const 0))))).of_eq ?_
  intro n
  by_cases h₂ : tagOf n = 2 <;> by_cases h₃ : tagOf n = 3 <;>
    by_cases h₇ : tagOf n = 7 <;> by_cases h₈ : tagOf n = 8 <;> simp [simple,h₂,h₃,h₇,h₈]

theorem run_partrec {step : Step} (hd : Computable₂ d) (hs : Partrec₂ step) :
    Nat.Partrec (run d step) := by
  have hf : Computable (fun n => if tagOf n ≤ 1 then 1 else 0) :=
    (Primrec.ite (Primrec.nat_le.comp tagOf_primrec (Primrec.const 1))
      (Primrec.const 1) (Primrec.const 0)).to_comp
  have hbin := ((binary_pr hd hs).comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))).to₂
  apply Partrec.nat_iff.mp
  refine (Partrec.nat_casesOn_right hf (simple_c hd) hbin).of_eq ?_
  intro n
  by_cases h : tagOf n ≤ 1 <;> simp [run,h]
end Comp

section Exact
open AFExecutablePresentation
variable (F : Family)

def actualDims (e j : ℕ) : List ℕ := (stage F e j).map Prod.fst

theorem actualDims_exact (e j : ℕ) :
    actualDims F e j = List.ofFn (dimension (Pad F e) labels j) := by
  change (stage F e j).map Prod.fst = List.ofFn (Prod.fst ∘ (stage F e j).get)
  rw [← List.map_ofFn]
  simp

theorem actualDims_c (h : Computable₂ (stage F)) : Computable₂ (actualDims F) :=
  ((Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp.comp h).to₂

@[simp] theorem tagOf_input (e t a b : ℕ) : tagOf (input e (mkQuery t a b)) = t := by simp [tagOf]

theorem stageOf_code (e : ℕ) (x : Name F e) : stageOf (encode F e x) = x.1 :=
  symbol_stage (Pad F e) labels x

theorem payload_code (e : ℕ) (x : Name F e) : payload (encode F e x) = serialize x.2 := by
  obtain ⟨i,x⟩ := x
  change unpack ((Nat.pair i (Encodable.encode x)).unpair.2) = _
  rw [Nat.unpair_pair, ← pack_serialize x, unpack_pack]

theorem succeed_code (e j : ℕ) (x : Dense (dimension (Pad F e) labels j)) :
    succeed j (serialize x) = replyCode (some (encode F e ⟨j,x⟩)) := by
  unfold succeed
  rw [pack_serialize]
  rfl

theorem aligned_pair (step : Step) (e t : ℕ) (hs : ImplementsStep (Pad F e) labels step e)
    (x y : Name F e) :
    let n := input e (mkQuery t (encode F e x) (encode F e y))
    aligned step (leftPacket n) =
      Part.some (encode F e ⟨max x.1 y.1, computedMove (Pad F e) labels (Nat.le_max_left x.1 y.1) x.2⟩)
    ∧ aligned step (rightPacket n) =
      Part.some (encode F e ⟨max x.1 y.1, computedMove (Pad F e) labels (Nat.le_max_right x.1 y.1) y.2⟩) := by
  dsimp only
  unfold aligned leftPacket rightPacket target left right
  simp only [source_input,query_input,argA_mkQuery,argB_mkQuery,stageOf_code]
  exact ⟨advance_actual (Pad F e) labels step e hs _ _, advance_actual (Pad F e) labels step e hs _ _⟩

theorem add_exact (step : Step) (e : ℕ) (hs : ImplementsStep (Pad F e) labels step e) (x y : Name F e) :
    run (actualDims F) step (input e (mkQuery 0 (encode F e x) (encode F e y))) =
      Part.some (replyCode ((AFActualProgramQueries.operations F e).response
        (mkQuery 0 (encode F e x) (encode F e y)))) := by
  obtain ⟨ha,hb⟩ := aligned_pair F step e 0 hs x y
  simp only [run,tagOf_input,show (0 : ℕ) ≤ 1 by decide,ite_true,binary,ha,hb,Part.bind_some,Part.map_some,
    binaryResult,target,left,right,query_input,argA_mkQuery,argB_mkQuery,stageOf_code,source_input,
    actualDims_exact,payload_code,pAdd_exact,succeed_code]
  simp only [AFActualProgramQueries.response_add,rawAdd,rawBinary,encode,parse_symbol,
    Option.bind_some,Option.map_some,addSymbol,align]

theorem mul_exact (step : Step) (e : ℕ) (hs : ImplementsStep (Pad F e) labels step e) (x y : Name F e) :
    run (actualDims F) step (input e (mkQuery 1 (encode F e x) (encode F e y))) =
      Part.some (replyCode ((AFActualProgramQueries.operations F e).response
        (mkQuery 1 (encode F e x) (encode F e y)))) := by
  obtain ⟨ha,hb⟩ := aligned_pair F step e 1 hs x y
  simp only [run,tagOf_input,show (1 : ℕ) ≤ 1 by decide,ite_true,binary,ha,hb,Part.bind_some,Part.map_some,
    binaryResult,target,left,right,query_input,argA_mkQuery,argB_mkQuery,stageOf_code,source_input,
    actualDims_exact,payload_code,show (1 : ℕ) ≠ 0 by decide,ite_false,pMul_exact,succeed_code]
  simp only [Operations.response,tag_mkQuery,argA_mkQuery,argB_mkQuery,
    AFActualProgramQueries.operations,rawMul,rawBinary,encode,parse_symbol,
    Option.bind_some,Option.map_some,mulSymbol,align]

theorem star_exact (step : Step) (e : ℕ) (x : Name F e) (b : ℕ) :
    run (actualDims F) step (input e (mkQuery 2 (encode F e x) b)) =
      Part.some (replyCode ((AFActualProgramQueries.operations F e).response
        (mkQuery 2 (encode F e x) b))) := by
  simp only [run,simple,tagOf_input,show ¬ (2 : ℕ) ≤ 1 by decide,ite_false,ite_true,starResult,left,
    query_input,argA_mkQuery,stageOf_code,source_input,actualDims_exact,payload_code,pStar_exact,succeed_code]
  simp only [Operations.response,tag_mkQuery,argA_mkQuery,AFActualProgramQueries.operations,
    rawStar,rawUnary,encode,parse_symbol,Option.map_some,Function.comp_apply,starSymbol]

theorem scale_exact (step : Step) (e : ℕ) (q : QI) (x : Name F e) :
    run (actualDims F) step (input e (mkQuery 3 (Encodable.encode q) (encode F e x))) =
      Part.some (replyCode ((AFActualProgramQueries.operations F e).response
        (mkQuery 3 (Encodable.encode q) (encode F e x)))) := by
  simp only [run,simple,tagOf_input,show ¬ (3 : ℕ) ≤ 1 by decide,show (3 : ℕ) ≠ 2 by decide,
    ite_false,ite_true,scaleResult,left,right,query_input,argA_mkQuery,argB_mkQuery,stageOf_code,source_input,
    actualDims_exact,payload_code,pScale_exact,succeed_code]
  simp only [Operations.response,tag_mkQuery,argA_mkQuery,argB_mkQuery,
    AFActualProgramQueries.operations,rawScale,rawUnary,encode,parse_symbol,scaleSymbol,
    Encodable.encodek,Option.bind_some,Option.map_some,Function.comp_apply]

theorem zero_exact (step : Step) (e a b : ℕ) :
    run (actualDims F) step (input e (mkQuery 7 a b)) =
      Part.some (replyCode ((AFActualProgramQueries.operations F e).response (mkQuery 7 a b))) := by
  simp only [run,simple,tagOf_input,show ¬ (7 : ℕ) ≤ 1 by decide,
    show (7 : ℕ) ≠ 2 by decide,show (7 : ℕ) ≠ 3 by decide,ite_false,ite_true,
    unitResult,source_input,actualDims_exact,pConst_zero,succeed_code,Operations.response,tag_mkQuery,
    AFActualProgramQueries.operations,rawZero,zeroSymbol,encode]

theorem one_exact (step : Step) (e a b : ℕ) :
    run (actualDims F) step (input e (mkQuery 8 a b)) =
      Part.some (replyCode ((AFActualProgramQueries.operations F e).response (mkQuery 8 a b))) := by
  simp only [run,simple,tagOf_input,show ¬ (8 : ℕ) ≤ 1 by decide,
    show (8 : ℕ) ≠ 2 by decide,show (8 : ℕ) ≠ 3 by decide,show (8 : ℕ) ≠ 7 by decide,ite_false,ite_true,
    unitResult,source_input,actualDims_exact,pConst_one,succeed_code,Operations.response,tag_mkQuery,
    AFActualProgramQueries.operations,rawOne,oneSymbol,encode]
end Exact

#print axioms run_partrec
#print axioms add_exact
#print axioms mul_exact
#print axioms star_exact
#print axioms scale_exact
#print axioms zero_exact
#print axioms one_exact
end AFArithmeticDispatcher
