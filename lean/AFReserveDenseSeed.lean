import AFDenseSeedNorm
import AFCompiledTreeSuccessor
import AFUniversalAnalyticTree

/-! The actual reserve reduction has a single ordinary dense seed code,
and a single ordinary joint seed/norm code, at all source indices. -/
namespace AFReserveDenseSeed

open AFKleeneBrouwer AFRecoveredUniformFamily AFDenseGeneratorEnumeration

theorem reserve_seed_code {trees : ℕ → Tree} (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    ∃ c : Nat.Partrec.Code, ∀ n, c.eval n =
      Part.some (enumerate (AFReserveRecoveredStage.recovered trees) n.unpair.1 n.unpair.2) :=
  ordinary_code_from_stage _ (AFCompiledTreeSuccessor.reserve h).1

theorem reserve_seed_norm {trees : ℕ → Tree} (h : Primrec₂ (fun i s => (trees i).accepts s)) :
    (∃ c : Nat.Partrec.Code, ∀ n, c.eval n =
      Part.some (AFDenseSeedNorm.run (AFReserveRecoveredStage.recovered trees) n)) ∧
    ∀ e, DenseRange (value (AFReserveRecoveredStage.recovered trees) e) :=
  AFDenseSeedNorm.dense_program_contract _ (AFCompiledTreeSuccessor.reserve h).1

noncomputable abbrev family : Family :=
  AFReserveRecoveredStage.recovered AFUniversalAnalyticTree.universalFamily

theorem universal_stage : Computable₂ (stage family) :=
  (AFCompiledTreeSuccessor.reserve AFUniversalAnalyticTree.uniform_primrec).1

theorem universal_seed : ∃ c : Nat.Partrec.Code, ∀ n,
    c.eval n = Part.some (enumerate family n.unpair.1 n.unpair.2) :=
  reserve_seed_code AFUniversalAnalyticTree.uniform_primrec

theorem universal_joint : (∃ c : Nat.Partrec.Code, ∀ n,
    c.eval n = Part.some (AFDenseSeedNorm.run family n)) ∧
    ∀ e, DenseRange (value family e) :=
  reserve_seed_norm AFUniversalAnalyticTree.uniform_primrec

theorem universal_range (e : ℕ) :
    Set.range (value family e) =
      Set.range (AFRecoveredAmbientNames.denote (Pad family e) labels) :=
  value_range family e

end AFReserveDenseSeed

#print axioms AFReserveDenseSeed.universal_seed
#print axioms AFReserveDenseSeed.universal_joint
#print axioms AFReserveDenseSeed.universal_range
