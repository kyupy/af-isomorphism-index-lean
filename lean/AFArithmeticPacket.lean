import AFArithmeticScalarCode
import AFCandidatePrefix
import AFCanonicalNumericTransport
import DenseSymbolArithmetic
import AFNumericPacketCodecIndex

namespace AFArithmeticPacket
open AFArithmeticScalarCode AFNormScalarPacket AFNormFractionArithmetic
open AFDenseStageCode AFDenseSymbolArithmetic AFNumericTransport AFActualNumericTransport AFCandidateVerifier
open Encodable

abbrev Entry := ℕ × ℕ × ℕ
def zc : ℕ := encode (0 : QI)
def oc : ℕ := encode ((1,0) : QI)
def entry (x : Packet) (c : Entry) : ℕ := (indexed x c).getD zc
def width (d : List ℕ) (i : ℕ) : ℕ := d.getD i 0
def create (d : List ℕ) (f : Entry → ℕ) : Packet :=
  tab d.length fun i => tab (width d i) fun u => tab (width d i) fun v => f (i,u,v)

def addEntry (a b : ℕ) : ℕ := reGaussian (gadd (rawGaussian a) (rawGaussian b))
def mulEntry (a b : ℕ) : ℕ := reGaussian (gmul (rawGaussian a) (rawGaussian b))
def starEntry (a : ℕ) : ℕ := reGaussian (gstar (rawGaussian a))
def sumEntries (xs : List GFrac) : GFrac := xs.foldr gadd gz

def pAdd (d : List ℕ) (x y : Packet) : Packet :=
  create d fun c => addEntry (entry x c) (entry y c)
def pMul (d : List ℕ) (x y : Packet) : Packet :=
  create d fun c => reGaussian (sumEntries (tab (width d c.1) fun k =>
    gmul (rawGaussian (entry x (c.1,c.2.1,k))) (rawGaussian (entry y (c.1,k,c.2.2)))))
def pStar (d : List ℕ) (x : Packet) : Packet :=
  create d fun c => starEntry (entry x (c.1,c.2.2,c.2.1))
def pScale (d : List ℕ) (q : ℕ) (x : Packet) : Packet :=
  create d fun c => mulEntry q (entry x c)
def pConst (d : List ℕ) (one : Bool) : Packet :=
  create d fun c => if one && (c.2.1 == c.2.2) then oc else zc

theorem cEntry : Computable₂ entry :=
  (Computable.option_getD ((indexed_primrec).to_comp.comp Computable.fst Computable.snd)
    (Computable.const zc)).to₂

theorem cWidth : Computable₂ width := cgetD 0 Computable.fst Computable.snd

section Comp
open Computable
variable {A : Type*} [Primcodable A]
attribute [local fun_prop] Computable
attribute [local fun_prop] Computable.id Computable.const Computable.comp Computable.pair
  Computable.fst Computable.snd Computable.list_length

theorem cCreate {d : A → List ℕ} {f : A → Entry → ℕ}
    (hd : Computable d) (hf : Computable₂ f) : Computable (fun a => create (d a) (f a)) := by
  unfold create
  apply ctab (list_length.comp hd)
  unfold Computable₂
  apply ctab (cWidth.comp (hd.comp fst) snd)
  unfold Computable₂
  apply ctab (cWidth.comp (hd.comp (fst.comp fst)) (snd.comp fst))
  unfold Computable₂
  exact hf.comp (by fun_prop) (by fun_prop)

variable {d : A → List ℕ} {x y : A → Packet} {q : A → ℕ}

theorem cAdd (hd : Computable d) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => pAdd (d a) (x a) (y a)) := by
  apply cCreate hd
  show Computable (fun z : A × Entry => addEntry (entry (x z.1) z.2) (entry (y z.1) z.2))
  exact reGaussian_primrec.to_comp.comp (gadd_primrec.to_comp.comp
    (rawGaussian_primrec.to_comp.comp (cEntry.comp (hx.comp fst) snd))
    (rawGaussian_primrec.to_comp.comp (cEntry.comp (hy.comp fst) snd)))

theorem cStar (hd : Computable d) (hx : Computable x) :
    Computable (fun a => pStar (d a) (x a)) := by
  apply cCreate hd
  show Computable (fun z : A × Entry => starEntry (entry (x z.1) (z.2.1,z.2.2.2,z.2.2.1)))
  exact reGaussian_primrec.to_comp.comp (gstar_primrec.to_comp.comp
    (rawGaussian_primrec.to_comp.comp (cEntry.comp (hx.comp fst) (by fun_prop))))

theorem cScale (hd : Computable d) (hq : Computable q) (hx : Computable x) :
    Computable (fun a => pScale (d a) (q a) (x a)) := by
  apply cCreate hd
  show Computable (fun z : A × Entry => mulEntry (q z.1) (entry (x z.1) z.2))
  exact reGaussian_primrec.to_comp.comp (gmul_primrec.to_comp.comp
    (rawGaussian_primrec.to_comp.comp (hq.comp fst))
    (rawGaussian_primrec.to_comp.comp (cEntry.comp (hx.comp fst) snd)))

theorem cConst (hd : Computable d) {b : A → Bool} (hb : Computable b) :
    Computable (fun a => pConst (d a) (b a)) := by
  apply cCreate hd
  show Computable (fun z : A × Entry => if b z.1 && (z.2.2.1 == z.2.2.2) then oc else zc)
  exact (Computable.cond (Primrec.and.to_comp.comp (hb.comp fst)
    (Primrec.beq.to_comp.comp
      (show Computable (fun z : A × Entry => z.2.2.1) from by fun_prop)
      (show Computable (fun z : A × Entry => z.2.2.2) from by fun_prop))) (const oc) (const zc)).of_eq
      (fun z => by cases (b z.1 && (z.2.2.1 == z.2.2.2)) <;> rfl)

theorem sumEntries_primrec : Primrec sumEntries :=
  Primrec.list_foldr Primrec.id (Primrec.const gz)
    (gadd_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem cMul (hd : Computable d) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => pMul (d a) (x a) (y a)) := by
  apply cCreate hd
  unfold Computable₂
  apply reGaussian_primrec.to_comp.comp
  apply sumEntries_primrec.to_comp.comp
  apply ctab (cWidth.comp (hd.comp fst) (fst.comp snd))
  show Computable (fun z : (A × Entry) × ℕ =>
    gmul (rawGaussian (entry (x z.1.1) (z.1.2.1,z.1.2.2.1,z.2)))
      (rawGaussian (entry (y z.1.1) (z.1.2.1,z.2,z.1.2.2.2))))
  exact gmul_primrec.to_comp.comp
    (rawGaussian_primrec.to_comp.comp (cEntry.comp (hx.comp (fst.comp fst)) (by fun_prop)))
    (rawGaussian_primrec.to_comp.comp (cEntry.comp (hy.comp (fst.comp fst)) (by fun_prop)))
end Comp

section Exact
variable {r : ℕ} {d : Fin r → ℕ}

@[simp] theorem width_eq (i : Fin r) : width (List.ofFn d) i = d i := by
  simp [width, List.getD_eq_getElem?_getD, i.isLt]

theorem create_exact (f : Entry → ℕ) :
    create (List.ofFn d) f = List.ofFn (fun i : Fin r =>
      List.ofFn (fun u : Fin (d i) => List.ofFn (fun v : Fin (d i) => f (i,u,v)))) := by
  simp only [create,List.length_ofFn,tab_eq,width_eq,Fin.val_cast]

theorem entry_exact (x : Dense d) (i : Fin r) (u v : Fin (d i)) :
    entry (serialize x) (i,u,v) = encode (x i u v) := by
  simp only [entry,indexed_serialize,Option.getD_some]

@[simp] theorem addEntry_exact (a b : QI) : addEntry (encode a) (encode b) = encode (a+b) := by
  rw [addEntry,reGaussian_exact,gval_add,rawGaussian_exact,rawGaussian_exact]

@[simp] theorem mulEntry_exact (a b : QI) : mulEntry (encode a) (encode b) = encode (qmul a b) := by
  rw [mulEntry,reGaussian_exact,gval_mul,rawGaussian_exact,rawGaussian_exact]

@[simp] theorem starEntry_exact (a : QI) : starEntry (encode a) = encode (qstar a) := by
  rw [starEntry,reGaussian_exact,gval_star,rawGaussian_exact]

theorem gval_sumEntries (xs : List GFrac) : gval (sumEntries xs) = (xs.map gval).sum := by
  induction xs with
  | nil => exact gval_gz
  | cons a l ih => simp [sumEntries, ← ih]

theorem pAdd_exact (x y : Dense d) :
    pAdd (List.ofFn d) (serialize x) (serialize y) = serialize (denseAdd x y) := by
  conv_rhs => rw [serialize]
  simp [pAdd,create_exact,entry_exact,denseAdd]

theorem pStar_exact (x : Dense d) :
    pStar (List.ofFn d) (serialize x) = serialize (denseStar x) := by
  conv_rhs => rw [serialize]
  simp [pStar,create_exact,entry_exact,denseStar]

theorem pScale_exact (q : QI) (x : Dense d) :
    pScale (List.ofFn d) (encode q) (serialize x) = serialize (denseScale q x) := by
  conv_rhs => rw [serialize]
  simp [pScale,create_exact,entry_exact,denseScale]

theorem pMul_exact (x y : Dense d) :
    pMul (List.ofFn d) (serialize x) (serialize y) = serialize (denseMul x y) := by
  conv_rhs => rw [serialize]
  simp only [pMul,create_exact,denseMul,Matrix.of_apply]
  congr 1
  funext i
  congr 1
  funext u
  congr 1
  funext v
  rw [width_eq i,tab_eq,reGaussian_exact,gval_sumEntries,List.map_ofFn,List.sum_ofFn]
  apply congrArg encode
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply,gval_mul,entry_exact,rawGaussian_exact]

theorem pConst_zero :
    pConst (List.ofFn d) false = serialize (0 : Dense d) := by
  simp [pConst,create_exact,serialize,zc]

theorem pConst_one :
    pConst (List.ofFn d) true = serialize (denseOne d) := by
  simp only [pConst,create_exact,serialize,denseOne,Bool.true_and,Matrix.of_apply]
  congr 1
  funext i
  congr 1
  funext u
  congr 1
  funext v
  by_cases h : u = v
  · subst v
    simp [oc]
  · have hh : u.val ≠ v.val := fun hv => h (Fin.ext hv)
    simp [hh,h,zc]
end Exact

#print axioms pMul_exact
#print axioms cMul
end AFArithmeticPacket
