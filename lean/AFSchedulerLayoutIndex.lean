import AFSchedulerLayout
import Mathlib.Computability.Primrec.List

/-! All layout work after the scheduler produces its finite numeric packet
is primitive recursive, uniformly in dimensions and multiplicities. -/

namespace AFSchedulerLayout

open AFNumericTransport Primrec

theorem atNat_primrec : Primrec₂ atNat :=
  (option_getD.comp (list_getElem?.comp fst snd) (const 0)).to₂

theorem blockWidth_primrec : Primrec₂ blockWidth :=
  (nat_mul.comp (atNat_primrec.comp (snd.comp fst) snd)
    (atNat_primrec.comp (fst.comp fst) snd)).to₂

theorem prefix_primrec : Primrec₂ prefixWidth :=
  (list_sum (list_map (list_range.comp snd)
    (blockWidth_primrec.comp (fst.comp fst) snd).to₂)).to₂

theorem position_primrec : Primrec₂ position := by
  have hx : Primrec (fun p : Counts × Origin => p.2.1) := fst.comp snd
  have hy : Primrec (fun p : Counts × Origin => p.2.2.1) := fst.comp (snd.comp snd)
  have hz : Primrec (fun p : Counts × Origin => p.2.2.2) := snd.comp (snd.comp snd)
  exact (nat_add.comp (prefix_primrec.comp fst hx)
    (nat_add.comp hz (nat_mul.comp (atNat_primrec.comp (fst.comp fst) hx) hy))).to₂

private theorem fromCopy_pr :
    Primrec (fun p : Origin => fromCopy p.1 p.2.1 p.2.2) := by
  exact list_map (list_range.comp (snd.comp snd))
    ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair snd)).to₂

theorem fromBlock_primrec : Primrec₂ fromBlock := by
  have hd : Primrec (fun p : Counts × ℕ => atNat p.1.1 p.2) :=
    atNat_primrec.comp (fst.comp fst) snd
  have hc : Primrec₂ (fun (p : Counts × ℕ) c => fromCopy p.2 c (atNat p.1.1 p.2)) :=
    (fromCopy_pr.comp ((snd.comp fst).pair (snd.pair (hd.comp fst)))).to₂
  exact (list_flatMap (list_range.comp (atNat_primrec.comp (snd.comp fst) snd)) hc).to₂

theorem candidates_primrec : Primrec candidates :=
  list_flatMap (list_range.comp (list_length.comp fst)) fromBlock_primrec

theorem originAt_primrec : Primrec₂ originAt := by
  have h : PrimrecRel (fun (x : Origin) (p : Counts × ℕ) => position p.1 x = p.2) :=
    (Primrec.eq (α := ℕ)).comp (position_primrec.comp (fst.comp snd) fst) (snd.comp snd)
  exact (list_head?.comp
    (h.listFilter.comp (candidates_primrec.comp fst) Primrec.id)).to₂

private theorem slotValues_pr :
    Primrec₂ (fun (x y : Origin) =>
      if (x.1,x.2.1) = (y.1,y.2.1) then some (x.1,x.2.2,y.2.2) else none) := by
  have h : PrimrecPred (fun p : Origin × Origin =>
      (p.1.1,p.1.2.1) = (p.2.1,p.2.2.1)) :=
    (Primrec.eq (α := ℕ × ℕ)).comp
      ((fst.comp fst).pair (fst.comp (snd.comp fst)))
      ((fst.comp snd).pair (fst.comp (snd.comp snd)))
  exact (Primrec.ite h (option_some.comp
    ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair (snd.comp (snd.comp snd)))))
    (const none)).to₂

theorem slotOf_primrec : Primrec₂ slotOf := by
  have hr : Primrec₂ (fun (x : Origin) (v : Option Origin) =>
    v.bind (fun y => if (x.1,x.2.1) = (y.1,y.2.1) then some (x.1,x.2.2,y.2.2) else none)) :=
    (option_bind snd ((slotValues_pr.comp (fst.comp fst) snd).to₂)).to₂
  exact (option_bind fst ((hr.comp snd (snd.comp fst)).to₂)).to₂

theorem originList_primrec : Primrec₂ originList :=
  (list_map (list_range.comp snd) (originAt_primrec.comp (fst.comp fst) snd).to₂).to₂

theorem rowLayout_primrec : Primrec₂ rowLayout := by
  have hi : Primrec₂ (fun x (os : List (Option Origin)) => os.map (slotOf x)) :=
    (list_map snd (slotOf_primrec.comp (fst.comp fst) snd).to₂).to₂
  have hh : Primrec (fun os : List (Option Origin) => os.map fun x => os.map (slotOf x)) :=
    list_map Primrec.id (hi.comp snd fst).to₂
  exact (hh.comp originList_primrec).to₂

/-- The input's first component is source and target dimensions;
the second is the scheduler's finite row list. -/
theorem packetLayout_primrec :
    Primrec (fun p : Counts × List (List ℕ) => packetLayout p.1.1 p.1.2 p.2) := by
  have hrow : Primrec (fun p : (Counts × List (List ℕ)) × ℕ => ((p.1.2)[p.2]?).getD []) :=
    option_getD.comp (list_getElem?.comp (snd.comp fst) snd) (const [])
  have htarget : Primrec (fun p : (Counts × List (List ℕ)) × ℕ => atNat p.1.1.2 p.2) :=
    atNat_primrec.comp (snd.comp (fst.comp fst)) snd
  have hslot : Primrec₂ (fun (p : Counts × List (List ℕ)) j =>
    rowLayout (p.1.1,((p.2)[j]?).getD []) (atNat p.1.2 j)) :=
    (rowLayout_primrec.comp ((fst.comp (fst.comp fst)).pair hrow) htarget).to₂
  exact list_map (list_range.comp (list_length.comp (snd.comp fst))) hslot

#print axioms originAt_primrec
#print axioms packetLayout_primrec

end AFSchedulerLayout
