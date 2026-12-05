import AFNumericTransport
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-! Fixed-layout finite dense transport requires no arithmetic on
Gaussian rationals; the entry payloads are simply canonical numerals. -/

namespace AFNumericTransport

open Primrec

private theorem indexedInBlock_pr :
    Primrec₂ (fun (ij : ℕ × ℕ) (b : Rows) =>
      (b[ij.1]?).bind fun (r : List ℕ) => r[ij.2]?) := by
  have hi : Primrec (fun p : (ℕ × ℕ) × Rows => p.2[p.1.1]?) :=
    list_getElem?.comp snd (fst.comp fst)
  have hj : Primrec₂ (fun (p : (ℕ × ℕ) × Rows) (r : List ℕ) => r[p.1.2]?) :=
    (list_getElem?.comp snd (snd.comp (fst.comp fst))).to₂
  exact (option_bind hi hj).to₂

theorem indexed_primrec : Primrec₂ indexed := by
  have hb : Primrec (fun p : Packet × Coord => p.1[p.2.1]?) :=
    list_getElem?.comp fst (fst.comp snd)
  have hr : Primrec₂ (fun (p : Packet × Coord) (b : Rows) =>
      (b[p.2.2.1]?).bind fun (r : List ℕ) => r[p.2.2.2]?) :=
    (indexedInBlock_pr.comp (snd.comp (snd.comp fst)) snd).to₂
  exact (option_bind hb hr).to₂

theorem pull_primrec (zeroCode : ℕ) : Primrec₂ (pull zeroCode) := by
  have h : Primrec (fun p : Packet × Option Coord => p.2.bind (indexed p.1)) :=
    option_bind snd ((indexed_primrec.comp (fst.comp fst) snd).to₂)
  exact (option_getD.comp h (const zeroCode)).to₂

private theorem map_ctx {A B C : Type*} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A → B → C} (hf : Primrec₂ f) : Primrec₂ (fun a l => (l : List B).map (f a)) :=
  (list_map snd ((hf.comp (fst.comp fst) snd).to₂)).to₂

/-- Uniform in the explicit numerical layout, dimensions, and entry
packet. In particular a fixed layout uses a primitive-recursive map. -/
theorem copyPacket_primrec (zeroCode : ℕ) : Primrec₂ (copyPacket zeroCode) :=
  map_ctx (map_ctx (map_ctx (pull_primrec zeroCode)))

theorem fixed_layout_primrec (zeroCode : ℕ) (p : Plan) :
    Primrec (fun x => copyPacket zeroCode x p) :=
  (copyPacket_primrec zeroCode).comp Primrec.id (const p)

/-- A computable layout provider and numeric packet provider suffice,
with no implicit assumption on the Bratteli scheduler. -/
theorem given_layout_computable {x : ℕ → Packet} {p : ℕ → Plan}
    (hx : Computable x) (hp : Computable p) (zeroCode : ℕ) :
    Computable (fun n => copyPacket zeroCode (x n) (p n)) :=
  (copyPacket_primrec zeroCode).to_comp.comp hx hp

#print axioms indexed_primrec
#print axioms copyPacket_primrec
#print axioms fixed_layout_primrec
#print axioms given_layout_computable

end AFNumericTransport
