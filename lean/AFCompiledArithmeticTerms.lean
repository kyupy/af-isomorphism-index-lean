import AFCompiledArithmetic
import AFActualTermArithmetic

namespace AFArithmeticDispatcher
open AFProgramIndex AFRecoveredUniformFamily AFDenseStageCode AFDenseSymbolArithmetic

theorem termReplies_of_arithmetic (F : Family) (e : ℕ) {core : ℕ → Part ℕ}
    (h : CanonicalArithmetic F core) :
    AFActualTermArithmetic.CanonicalReplies F e core where
  zero := by
    simpa only [semanticEval_input,Operations.response,tag_mkQuery,
      AFActualProgramQueries.operations,replyCode] using h.zero e 0 0
  one := by
    simpa only [semanticEval_input,Operations.response,tag_mkQuery,
      AFActualProgramQueries.operations,replyCode] using h.one e 0 0
  add x y := by
    simpa only [semanticEval_input,AFActualProgramQueries.response_add,rawAdd,rawBinary,
      encode,parse_symbol,Option.bind_some,Option.map_some,replyCode] using h.add e x y
  mul x y := by
    simpa only [semanticEval_input,Operations.response,tag_mkQuery,argA_mkQuery,argB_mkQuery,
      AFActualProgramQueries.operations,rawMul,rawBinary,encode,parse_symbol,
      Option.bind_some,Option.map_some,replyCode] using h.mul e x y
  adjoint x := by
    simpa only [semanticEval_input,Operations.response,tag_mkQuery,argA_mkQuery,
      AFActualProgramQueries.operations,rawStar,rawUnary,encode,parse_symbol,
      Option.map_some,Function.comp_apply,replyCode] using h.star e x 0
  scale q x := by
    simpa only [semanticEval_input,Operations.response,tag_mkQuery,argA_mkQuery,argB_mkQuery,
      AFActualProgramQueries.operations,rawScale,rawUnary,encode,parse_symbol,
      Encodable.encodek,Option.bind_some,Option.map_some,Function.comp_apply,replyCode] using h.scale e q x

theorem actualTermReplies (F : Family) (e : ℕ) :
    AFActualTermArithmetic.CanonicalReplies F e (actualRun F) :=
  termReplies_of_arithmetic F e (actualRun_canonical F)

#print axioms actualTermReplies
end AFArithmeticDispatcher
