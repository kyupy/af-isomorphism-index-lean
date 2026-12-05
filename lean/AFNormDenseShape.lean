import Mathlib.Computability.Partrec
import AFCanonicalNumericTransport
import AFNumericPacketCodecIndex

/-! Primitive-recursive structural validity of a dense matrix payload,
with the stage dimensions supplied as an ordinary list. This checks the
positional tags and every row width. It does not validate scalars. -/
namespace AFNormDenseShape

open AFDenseStageCode AFNumericTransport AFActualNumericTransport

def widths (P : Packet) : List ℕ := P.map List.length

theorem widths_primrec : Primrec widths :=
  Primrec.list_map Primrec.id (Primrec.list_length.comp Primrec.snd).to₂

def square (b : Rows) : Bool := b.all (fun row => row.length == b.length)

theorem square_primrec : Primrec square :=
  Primrec.list_all Primrec.id
    (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)).to₂

def squares (P : Packet) : Bool := P.all square

theorem squares_primrec : Primrec squares :=
  Primrec.list_all Primrec.id (square_primrec.comp Primrec.snd).to₂

def check (d : List ℕ) (word : ℕ) : Bool :=
  let P := unpack word
  (decide (pack P = word) && decide (widths P = d)) && squares P

theorem check_primrec : Primrec₂ check := by
  have hu : Primrec (fun p : List ℕ × ℕ => unpack p.2) := unpack_primrec.comp Primrec.snd
  exact (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (pack_primrec.comp hu) Primrec.snd)
    (Primrec.eq.decide.comp (widths_primrec.comp hu) Primrec.fst))
    (squares_primrec.comp hu)).to₂

theorem check_iff (d : List ℕ) (w : ℕ) :
    check d w = true ↔
      pack (unpack w) = w ∧ widths (unpack w) = d ∧
      ∀ b ∈ unpack w, ∀ row ∈ b, row.length = b.length := by
  simp [check, squares, square, and_assoc]

theorem check_actual {r : ℕ} {d : Fin r → ℕ} (x : Dense d) :
    check (List.ofFn d) (Encodable.encode x) = true := by
  rw [check_iff, ← pack_serialize x, unpack_pack]
  refine ⟨rfl, ?_, ?_⟩
  · simp [widths, serialize, List.map_ofFn, Function.comp_def]
  · intro b hb row hr
    simp only [serialize, List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    simp only [List.mem_ofFn] at hr
    obtain ⟨j, rfl⟩ := hr
    simp

end AFNormDenseShape

#print axioms AFNormDenseShape.check_primrec
#print axioms AFNormDenseShape.check_iff
#print axioms AFNormDenseShape.check_actual
