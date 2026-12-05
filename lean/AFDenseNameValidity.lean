import AFNormDenseShape
import AFNormReplyCode
import AFScaledScalarCore

/-! The canonical input domain of the Gaussian-rational dense-stage names. -/
namespace AFDenseNameValidity

open Encodable Denumerable AFDenseStageCode AFNumericTransport AFActualNumericTransport
open AFNormDenseShape

def intAbsCode (n : ℕ) : ℕ := bif n.bodd then n.div2+1 else n.div2

theorem intAbsCode_primrec : Primrec intAbsCode :=
  Primrec.cond Primrec.nat_bodd (Primrec.succ.comp Primrec.nat_div2) Primrec.nat_div2

theorem intAbsCode_exact (z : ℤ) : intAbsCode (encode z) = z.natAbs := by
  cases z with
  | ofNat n =>
    change intAbsCode (Nat.bit false n) = _
    simp [intAbsCode]
  | negSucc n =>
    change intAbsCode (Nat.bit true n) = _
    simp [intAbsCode]

def ratOK (n : ℕ) : Bool :=
  decide (0 < n.unpair.2) && decide (Nat.Coprime (intAbsCode n.unpair.1) n.unpair.2)

theorem ratOK_primrec : Primrec ratOK := by
  have ha := intAbsCode_primrec.comp (Primrec.fst.comp Primrec.unpair)
  have hb := Primrec.snd.comp Primrec.unpair
  exact Primrec.and.comp (Primrec.nat_lt.decide.comp (Primrec.const 0) hb)
    (Primrec.eq.decide.comp (AFNormReplyCode.gcd_primrec.comp ha hb) (Primrec.const 1))

theorem ratOK_iff (n : ℕ) : ratOK n = true ↔ ∃ q : ℚ, encode q = n := by
  simp only [ratOK, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hd,hc⟩
    let z := ofNat ℤ n.unpair.1
    have hz : encode z = n.unpair.1 := encode_ofNat _
    have hc' : z.natAbs.Coprime n.unpair.2 := by
      rwa [← intAbsCode_exact, hz]
    refine ⟨⟨z,n.unpair.2, Nat.ne_of_gt hd,hc'⟩,?_⟩
    change Nat.pair (encode z) n.unpair.2 = n
    rw [hz, Nat.pair_unpair]
  · rintro ⟨q,rfl⟩
    change 0 < (Nat.pair (encode q.num) q.den).unpair.2 ∧
      Nat.Coprime (intAbsCode (Nat.pair (encode q.num) q.den).unpair.1)
        (Nat.pair (encode q.num) q.den).unpair.2
    rw [Nat.unpair_pair, intAbsCode_exact]
    exact ⟨q.den_pos, q.reduced⟩

def scalarOK (n : ℕ) : Bool := ratOK n.unpair.1 && ratOK n.unpair.2

theorem scalarOK_primrec : Primrec scalarOK :=
  Primrec.and.comp (ratOK_primrec.comp (Primrec.fst.comp Primrec.unpair))
    (ratOK_primrec.comp (Primrec.snd.comp Primrec.unpair))

theorem scalarOK_iff (n : ℕ) : scalarOK n = true ↔ ∃ z : QI, encode z = n := by
  simp only [scalarOK, Bool.and_eq_true, ratOK_iff]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b), by rw [encode_prod_val,ha,hb,Nat.pair_unpair]⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    simp [encode_prod_val]

def entriesOK (P : Packet) : Bool := P.all fun b => b.all fun row => row.all scalarOK

theorem entriesOK_primrec : Primrec entriesOK := by
  have hr : Primrec (fun row : List ℕ => row.all scalarOK) :=
    Primrec.list_all Primrec.id (scalarOK_primrec.comp Primrec.snd).to₂
  have hb : Primrec (fun b : Rows => b.all fun row => row.all scalarOK) :=
    Primrec.list_all Primrec.id (hr.comp Primrec.snd).to₂
  exact Primrec.list_all Primrec.id (hb.comp Primrec.snd).to₂

theorem entriesOK_iff (P : Packet) : entriesOK P = true ↔
    ∀ b ∈ P, ∀ row ∈ b, ∀ n ∈ row, ∃ z : QI, encode z = n := by
  simp [entriesOK,scalarOK_iff]

def valid (d : List ℕ) (n : ℕ) : Bool := check d n && entriesOK (unpack n)

theorem valid_primrec : Primrec₂ valid :=
  (Primrec.and.comp check_primrec (entriesOK_primrec.comp (unpack_primrec.comp Primrec.snd))).to₂

theorem valid_encoded {r : ℕ} {d : Fin r → ℕ} (x : Dense d) :
    valid (List.ofFn d) (encode x) = true := by
  rw [valid, Bool.and_eq_true]
  refine ⟨check_actual x, ?_⟩
  rw [← pack_serialize x,unpack_pack,entriesOK_iff]
  intro b hb row hr n hn
  simp only [serialize,List.mem_ofFn] at hb
  obtain ⟨i,rfl⟩ := hb
  simp only [List.mem_ofFn] at hr
  obtain ⟨j,rfl⟩ := hr
  simp only [List.mem_ofFn] at hn
  obtain ⟨k,rfl⟩ := hn
  exact ⟨x i j k,rfl⟩

def fromPacket {r : ℕ} {d : Fin r → ℕ} (P : Packet) : Dense d :=
  fun i u v => ((indexed P (i.val,u.val,v.val)).bind Encodable.decode).getD 0

theorem serialize_fromPacket {r : ℕ} {d : Fin r → ℕ} (P : Packet)
    (hd : widths P = List.ofFn d)
    (hs : ∀ b ∈ P, ∀ row ∈ b, row.length = b.length)
    (he : entriesOK P = true) :
    serialize (fromPacket (d := d) P) = P := by
  have hLen : P.length = r := by
    have h := congrArg List.length hd
    simpa [widths] using h
  apply List.ext_getElem (by simpa [serialize] using hLen.symm)
  intro i hi hPi
  have hir : i < r := by simpa [hLen] using hPi
  have hDim : P[i].length = d ⟨i,hir⟩ := by
    have h := congrArg (fun ds : List ℕ => ds[i]?) hd
    simpa [widths,List.getElem?_eq_getElem,hPi,hir] using h
  simp only [serialize,List.getElem_ofFn]
  apply List.ext_getElem (by simpa using hDim.symm)
  intro u hu hPu
  have hud : u < d ⟨i,hir⟩ := by simpa [← hDim] using hPu
  have hRow : P[i][u].length = d ⟨i,hir⟩ :=
    (hs P[i] (List.getElem_mem hPi) P[i][u] (List.getElem_mem hPu)).trans hDim
  simp only [List.getElem_ofFn]
  apply List.ext_getElem (by simpa using hRow.symm)
  intro v hv hPv
  have hvd : v < d ⟨i,hir⟩ := by simpa [← hRow] using hPv
  obtain ⟨z,hz⟩ := (entriesOK_iff P).mp he P[i] (List.getElem_mem hPi)
    P[i][u] (List.getElem_mem hPu) P[i][u][v] (List.getElem_mem hPv)
  simp only [List.getElem_ofFn,fromPacket,indexed, List.getElem?_eq_getElem,hPi,hPu,hPv,
    Option.bind_some]
  rw [← hz, Encodable.encodek]
  rfl

theorem valid_iff {r : ℕ} (d : Fin r → ℕ) (n : ℕ) :
    valid (List.ofFn d) n = true ↔ ∃ x : Dense d, encode x = n := by
  constructor
  · intro h
    rw [valid, Bool.and_eq_true] at h
    obtain ⟨hs, he⟩ := h
    obtain ⟨hk,hd,hrows⟩ := (check_iff _ _).mp hs
    refine ⟨fromPacket (unpack n),?_⟩
    rw [← pack_serialize, serialize_fromPacket (unpack n) hd hrows he, hk]
  · rintro ⟨x,rfl⟩
    exact valid_encoded x

end AFDenseNameValidity

#print axioms AFDenseNameValidity.ratOK_primrec
#print axioms AFDenseNameValidity.ratOK_iff
#print axioms AFDenseNameValidity.valid_primrec
#print axioms AFDenseNameValidity.valid_iff
