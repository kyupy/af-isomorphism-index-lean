import AFProgramProtocol
import Mathlib.Computability.PartrecCode

/-! Primitive-recursive protocol gates and exact s-m-n specialization for
a supplied numerical AF query evaluator. -/

namespace AFProgramIndex

open Encodable Denumerable
abbrev Code := Nat.Partrec.Code

/-- The format-level gate is primitive recursive, independently of any
scheduler, source language, or matrix norm computation. -/
theorem tag_primrec : Primrec tag := Primrec.fst.comp Primrec.unpair

theorem argA_primrec : Primrec argA :=
  tag_primrec.comp (Primrec.snd.comp Primrec.unpair)

theorem argB_primrec : Primrec argB :=
  (Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)

theorem queryOf_primrec : Primrec queryOf := Primrec.snd.comp Primrec.unpair

theorem supported_primrec : PrimrecPred Supported :=
  Primrec.nat_lt.comp tag_primrec (Primrec.const tagCount)

theorem replyCode_primrec : Primrec replyCode :=
  (Primrec.option_casesOn Primrec.id (Primrec.const 0)
    (Primrec.succ.comp Primrec.snd).to₂).of_eq fun o => by cases o <;> rfl

def gateFlag (n : ℕ) : ℕ := if Supported (queryOf n) then 1 else 0

theorem gateFlag_primrec : Primrec gateFlag :=
  Primrec.ite (supported_primrec.comp queryOf_primrec) (Primrec.const 1) (Primrec.const 0)

/-- Reject unsupported tags before running any machine, even if the
implementation diverges on those inputs. -/
def guard (run : ℕ →. ℕ) (n : ℕ) : Part ℕ :=
  if Supported (queryOf n) then run n else Part.some 0

theorem guard_partrec {run : ℕ →. ℕ} (h : Nat.Partrec run) : Nat.Partrec (guard run) := by
  have h' : Partrec₂ (fun (n _ : ℕ) => run n) :=
    ((Partrec.nat_iff.mpr h).comp Computable.fst).to₂
  refine Partrec.nat_iff.mp ((Partrec.nat_casesOn_right gateFlag_primrec.to_comp
    (Computable.const 0) h').of_eq ?_)
  intro n
  by_cases hn : Supported (queryOf n) <;> simp [gateFlag, guard, hn]

/-- Standard Gödel numerals are produced without calling the evaluator. -/
def index (c : Code) (e : ℕ) : ℕ := encode (c.curry e)

theorem index_primrec (c : Code) : Primrec (index c) :=
  Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)

theorem index_eval (c : Code) (e q : ℕ) :
    (ofNat Code (index c e)).eval q = c.eval (input e q) := by
  simp [index, input, ofNat_encode]

/-- Exact s-m-n specialization for a supplied single partial-recursive
paired evaluator. The function producing indices is total even when
the index produced does not halt on a given query. -/
theorem specialize {run : ℕ →. ℕ} (h : Nat.Partrec run) :
    ∃ specializeIndex : ℕ → ℕ, Primrec specializeIndex ∧
      ∀ e q, (ofNat Code (specializeIndex e)).eval q = run (input e q) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  exact ⟨index c, index_primrec c, fun e q => (index_eval c e q).trans (congrFun hc _)⟩

/-- The only implementation premise left is agreement of a single
partial-recursive core on supported tags of the admissible source
inputs. The raw code is guaranteed to reject unsupported tags without
requiring admissibility, and valid replies are exact. -/
theorem compile_family (family : ℕ → Operations) (Admissible : ℕ → Prop)
    {run : ℕ →. ℕ} (h : Nat.Partrec run)
    (implemented : ∀ e, Admissible e → ∀ q, Supported q →
      run (input e q) = Part.some (replyCode ((family e).response q))) :
    ∃ factory : ℕ → ℕ, Primrec factory ∧
      (∀ e q, ¬ Supported q → (ofNat Code (factory e)).eval q = Part.some 0) ∧
      (∀ e, Admissible e → ∀ q,
        (ofNat Code (factory e)).eval q = Part.some (semanticEval family (input e q))) := by
  obtain ⟨factory,hfactory,heval⟩ := specialize (guard_partrec h)
  refine ⟨factory,hfactory,?_,?_⟩
  · intro e q hq
    rw [heval, guard, query_input, ite_eq_right hq]
  · intro e he q
    rw [heval, guard, query_input, semanticEval_input]
    by_cases hq : Supported q
    · rw [ite_eq_left hq]
      exact implemented e he q hq
    · rw [ite_eq_right hq, response_unsupported (family e) q hq]
      rfl

/-- Supported case with its tag supplied statically and arguments decoded
from the one paired source/query input. -/
def packedCase (family : ℕ → Operations) (k : Fin tagCount) (n : ℕ) : Option ℕ :=
  (family (sourceOf n)).response (mkQuery k.val (argA (queryOf n)) (argB (queryOf n)))

theorem mkQuery_fields (q : ℕ) : mkQuery (tag q) (argA q) (argB q) = q := by
  simp [mkQuery, tag, argA, argB, Nat.pair_unpair]

/-- A finite table of separately computable genuine query handlers
gives one computable paired evaluator. No compilation assumption for a
monolithic dispatcher, array lookup, projections, or reply encoding
is left. This version assumes total computable handlers on the family. -/
theorem semanticEval_computable (family : ℕ → Operations)
    (handlers : ∀ k : Fin tagCount, Computable (packedCase family k)) :
    Computable (semanticEval family) := by
  let entries (n : ℕ) := List.ofFn (fun k : Fin tagCount => packedCase family k n)
  have hentries : Computable entries := Computable.list_ofFn handlers
  have hlookup : Computable (fun n => (entries n)[tag (queryOf n)]?) :=
    Computable.list_getElem?.comp hentries (tag_primrec.comp queryOf_primrec).to_comp
  have hjoin : Primrec (Option.join : Option (Option ℕ) → Option ℕ) :=
    (Primrec.option_casesOn Primrec.id (Primrec.const none) Primrec.snd.to₂).of_eq
      fun o => by cases o <;> rfl
  apply (replyCode_primrec.to_comp.comp (hjoin.to_comp.comp hlookup)).of_eq
  intro n
  unfold semanticEval
  congr 1
  by_cases hn : Supported (queryOf n)
  · have hidx : tag (queryOf n) < (entries n).length := by
      simpa only [entries, List.length_ofFn, Supported] using hn
    rw [List.getElem?_eq_getElem hidx]
    simp only [entries, List.getElem_ofFn, Option.join, packedCase, mkQuery_fields]
    rfl
  · have hidx : (entries n).length ≤ tag (queryOf n) := by
      simpa only [entries, List.length_ofFn] using Nat.le_of_not_gt hn
    rw [List.getElem?_eq_none hidx, response_unsupported _ _ hn]
    rfl

theorem compile_of_handlers (family : ℕ → Operations)
    (handlers : ∀ k : Fin tagCount, Computable (packedCase family k)) :
    ∃ factory : ℕ → ℕ, Primrec factory ∧
      ∀ e q, (ofNat Code (factory e)).eval q = Part.some (semanticEval family (input e q)) :=
  specialize (Partrec.nat_iff.mp (semanticEval_computable family handlers).partrec)

#print axioms semanticEval_computable
#print axioms compile_of_handlers

#print axioms tag_primrec
#print axioms argA_primrec
#print axioms argB_primrec
#print axioms replyCode_primrec
#print axioms guard_partrec
#print axioms index_eval
#print axioms compile_family

end AFProgramIndex
