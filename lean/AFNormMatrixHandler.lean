import AFNormMatrixPacket
import Mathlib.Computability.PartrecCode

/-! Ordinary effective tag-5 kernel given a computably decoded finite list
of matrix packets from the selected dense name. -/
namespace AFNormMatrixHandler

open AFNormMatrixPacket

abbrev RawPacket := ℕ × List (ℕ × Mat) -- precision followed by matrix sizes/entries

def preparePacket (p : RawPacket) : AFNormStagePacket.Packet :=
  (p.1,p.2.map fun b => prepare b.1 b.2 p.1)

theorem preparePacket_primrec : Primrec preparePacket := by
  have h : Primrec (fun q : RawPacket × (ℕ × Mat) => prepare q.2.1 q.2.2 q.1.1) :=
    prepare_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)))
  exact Primrec.pair Primrec.fst (Primrec.list_map Primrec.snd h.to₂)

def runPacket (p : RawPacket) : ℕ :=
  AFNormReplyCode.reencode (AFNormStagePacket.stageData (preparePacket p))

theorem runPacket_primrec : Primrec runPacket :=
  AFNormReplyCode.reencode_primrec.comp
    (AFNormStagePacket.stageData_primrec.comp preparePacket_primrec)

theorem runPacket_exact {r : ℕ} {d : Fin r → ℕ} (x : AFDenseStageCode.Dense d)
    (p : ℕ) (b : Fin r → Mat) (h : ∀ i, represented (d i) (b i) = x i) :
    runPacket (p, List.ofFn (fun i => (d i,b i))) =
      Encodable.encode (AFEffectiveStageNorm.stageBracket x p) := by
  have hprep : preparePacket (p,List.ofFn (fun i => (d i,b i))) =
      (p,List.ofFn (fun i => prepare (d i) (b i) p)) := by
    simp [preparePacket,List.map_ofFn,Function.comp_def]
  rw [runPacket, AFNormReplyCode.reencode_exact, hprep]
  exact congrArg Encodable.encode (AFNormStagePacket.stageBracket_from_packet x p
    (fun i => prepare (d i) (b i) p) (fun i => by rw [← h i]; exact prepare_models ..))

/-- Protocol rejects a missing input packet, and otherwise emits one
plus the exact encoded rationals. -/
def run (supply : ℕ → Option RawPacket) (n : ℕ) : ℕ :=
  ((supply n).map fun p => runPacket p + 1).getD 0

theorem run_computable {supply : ℕ → Option RawPacket} (h : Computable supply) :
    Computable (run supply) := by
  refine (Computable.option_casesOn h (Computable.const 0)
    ((Primrec.succ.comp runPacket_primrec).to_comp.comp Computable.snd).to₂).of_eq ?_
  intro n
  unfold run
  cases supply n <;> rfl

theorem run_missing {supply : ℕ → Option RawPacket} {n : ℕ} (h : supply n = none) :
    run supply n = 0 := by simp [run,h]

theorem run_present {supply : ℕ → Option RawPacket} {n r : ℕ} {d : Fin r → ℕ}
    (x : AFDenseStageCode.Dense d) (p : ℕ) (b : Fin r → Mat)
    (hs : supply n = some (p,List.ofFn fun i => (d i,b i)))
    (h : ∀ i, represented (d i) (b i) = x i) :
    run supply n = Encodable.encode (AFEffectiveStageNorm.stageBracket x p) + 1 := by
  simp [run,hs,runPacket_exact x p b h]

/-- Actual ordinary code existence from a computable finite packet
supplier. The source numeral parser itself is an explicit premise. -/
theorem ordinary_code {supply : ℕ → Option RawPacket} (h : Computable supply) :
    ∃ c : Nat.Partrec.Code, ∀ n, c.eval n = Part.some (run supply n) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (run_computable h).partrec)
  exact ⟨c,congrFun hc⟩

end AFNormMatrixHandler

#print axioms AFNormMatrixHandler.runPacket_primrec
#print axioms AFNormMatrixHandler.runPacket_exact
#print axioms AFNormMatrixHandler.ordinary_code
