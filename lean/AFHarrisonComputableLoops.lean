import Mathlib.Computability.Partrec

/-! Computability of the finite register loop and bounded conjunction used by
the Harrison selected-chain checker. This file has no ordinal dependencies. -/

namespace AFHarrisonComputableLoops

variable {A : Type*} [Primcodable A]

/-- Read one tape slot and append the result to the registers. A missing
slot leaves the bounded run unresolved. -/
def bindRead (s : List ℕ) (r : Option (List ℕ)) (f : List ℕ → ℕ) :
    Option (List ℕ) :=
  r.bind fun rs => s[f rs]?.map fun x => rs ++ [x]

private theorem computable_read {s r : A → List ℕ} {i : A → ℕ}
    (hs : Computable s) (hr : Computable r) (hi : Computable i) :
    Computable fun a => (s a)[i a]?.map (fun x => r a ++ [x]) :=
  Computable.option_map (Computable.list_getElem?.comp hs hi)
    (Computable.list_concat.comp (hr.comp Computable.fst) Computable.snd).to₂

theorem computable_bindRead {s : A → List ℕ} {r : A → Option (List ℕ)}
    {f : A → List ℕ → ℕ} (hs : Computable s) (hr : Computable r)
    (hf : Computable₂ f) : Computable fun a => bindRead (s a) (r a) (f a) :=
  Computable.option_bind hr
    (computable_read (hs.comp Computable.fst) Computable.snd hf).to₂

/-- The entire bounded read is a natural recursion in a state with a fixed
size type. The state does not grow a nested product type with the query count. -/
def registers (s : List ℕ) (cursor : ℕ → List ℕ → ℕ) (n : ℕ) : Option (List ℕ) :=
  Nat.rec (some []) (fun j r => bindRead s r (cursor j)) n

theorem computable_registers {s : A → List ℕ} {cursor : A → ℕ → List ℕ → ℕ}
    (hs : Computable s)
    (hc : Computable fun a : A × ℕ × List ℕ => cursor a.1 a.2.1 a.2.2) :
    Computable fun a : A × ℕ => registers (s a.1) (cursor a.1) a.2 := by
  let B := (A × ℕ) × ℕ × Option (List ℕ)
  have hp : Computable (fun b : B => b.1.1) := Computable.fst.comp Computable.fst
  have hj : Computable (fun b : B => b.2.1) := Computable.fst.comp Computable.snd
  have hr : Computable (fun b : B => b.2.2) := Computable.snd.comp Computable.snd
  have hcur : Computable₂ (fun (b : B) r => cursor b.1.1 b.2.1 r) :=
    (hc.comp ((hp.comp Computable.fst).pair
      ((hj.comp Computable.fst).pair Computable.snd))).to₂
  have hStep : Computable₂ (fun (a : A × ℕ) (jr : ℕ × Option (List ℕ)) =>
      bindRead (s a.1) jr.2 (cursor a.1 jr.1)) :=
    (computable_bindRead (hs.comp hp) hr hcur).to₂
  exact Computable.nat_rec Computable.snd (Computable.const (some [])) hStep

theorem computable_range_all {bound : A → ℕ}
    {test : A → ℕ → Bool} (hb : Computable bound) (ht : Computable₂ test) :
    Computable fun a => (List.range (bound a)).all (test a) := by
  have hprev : Computable (fun p : A × ℕ × Bool => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hj : Computable (fun p : A × ℕ × Bool => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hStep : Computable₂ (fun a (jv : ℕ × Bool) => jv.2 && test a jv.1) :=
    ((Primrec₂.to_comp Primrec.and).comp hprev (ht.comp Computable.fst hj)).to₂
  refine (Computable.nat_rec hb (Computable.const true) hStep).of_eq ?_
  intro a
  induction bound a with
  | zero => rfl
  | succ j ih =>
    simpa only [List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true] using congrArg (fun r => r && test a j) ih

private theorem foundFalse_eq (q : Option Bool) :
    q.casesOn false (fun z => !z) = (q == some false) := by
  cases q with
  | none => rfl
  | some z => cases z <;> rfl

theorem computable_found_false {f : A → Option Bool} (hf : Computable f) :
    Computable fun a => f a == some false :=
  (Computable.option_casesOn hf (Computable.const false)
    ((Primrec.not.to_comp.comp Computable.snd : Computable (fun p : A × Bool => !p.2)).to₂)).of_eq
      (fun _ => foundFalse_eq _)

#print axioms computable_bindRead
#print axioms computable_registers
#print axioms computable_range_all
#print axioms computable_found_false

end AFHarrisonComputableLoops
