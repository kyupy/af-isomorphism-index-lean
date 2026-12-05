import AFProgramProtocol
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Analysis.Complex.Basic

/-! Exact lowering from a postfix code to the natural name consumed by tag 5.
Arithmetic is called as a partial numerical dispatcher. Soundness and halting
are asserted only on well-formed term numerals. -/
namespace AFTermPostfixLower
open AFProgramIndex Encodable

set_option maxHeartbeats 300000

abbrev QI := ℚ × ℚ
abbrev Dispatch := ℕ →. ℕ

inductive Term where
  | name (n : ℕ)
  | zero
  | one
  | add (x y : Term)
  | mul (x y : Term)
  | adjoint (x : Term)
  | scale (q : QI) (x : Term)

def Term.postfix : Term → List ℕ
  | .name n => [mkQuery 9 n 0]
  | .zero => [mkQuery 7 0 0]
  | .one => [mkQuery 8 0 0]
  | .add x y => x.postfix ++ y.postfix ++ [mkQuery 0 0 0]
  | .mul x y => x.postfix ++ y.postfix ++ [mkQuery 1 0 0]
  | .adjoint x => x.postfix ++ [mkQuery 2 0 0]
  | .scale q x => x.postfix ++ [mkQuery 3 (encode q) 0]

def Term.numeral (t : Term) : ℕ := encode t.postfix

def operands (t : ℕ) : ℕ := if tag t < 2 then 2 else if tag t < 4 then 1 else 0

def query (t : ℕ) (s : List ℕ) : ℕ :=
  if tag t < 2 then mkQuery (tag t) (s.getD 1 0) (s.getD 0 0) else
  if tag t = 3 then mkQuery 3 (argA t) (s.getD 0 0) else
  if tag t = 2 then mkQuery 2 (s.getD 0 0) 0 else
  mkQuery (tag t) 0 0

def step (d : Dispatch) (e t : ℕ) (s : List ℕ) : Part (List ℕ) :=
  if tag t = 9 then Part.some (argA t :: s) else
    (d (input e (query t s))).map (fun w => w.pred :: s.drop (operands t))

def run (d : Dispatch) (e : ℕ) : List ℕ → List ℕ → Part (List ℕ)
  | [], s => Part.some s
  | t :: ts, s => (step d e t s).bind (run d e ts)

theorem run_append (d : Dispatch) (e : ℕ) (l r : List ℕ) (s : List ℕ) :
    run d e (l ++ r) s = (run d e l s).bind (run d e r) := by
  induction l generalizing s with
  | nil => simp [run]
  | cons t ts ih =>
    simp only [List.cons_append, run, Part.bind_assoc]
    rw [show run d e (ts ++ r) = fun x => (run d e ts x).bind (run d e r) from funext ih]

/-- If the dispatcher halts, its successful protocol code is a successor.
This contract is required only for arguments which already denote values. -/
structure ValidHandlers {A : Type} [Zero A] [One A] [Add A] [Mul A] [Star A]
    [SMul ℂ A] (d : Dispatch) (e : ℕ) (value : ℕ → Option A) where
  zero : ∃ k, d (input e (mkQuery 7 0 0)) = Part.some (k+1) ∧ value k = some 0
  one : ∃ k, d (input e (mkQuery 8 0 0)) = Part.some (k+1) ∧ value k = some 1
  add : ∀ a b x y, value a = some x → value b = some y →
    ∃ k, d (input e (mkQuery 0 a b)) = Part.some (k+1) ∧ value k = some (x+y)
  mul : ∀ a b x y, value a = some x → value b = some y →
    ∃ k, d (input e (mkQuery 1 a b)) = Part.some (k+1) ∧ value k = some (x*y)
  adjoint : ∀ a x, value a = some x →
    ∃ k, d (input e (mkQuery 2 a 0)) = Part.some (k+1) ∧ value k = some (star x)
  scale : ∀ q : QI, ∀ a x, value a = some x →
    ∃ k, d (input e (mkQuery 3 (encode q) a)) = Part.some (k+1) ∧
      value k = some ((⟨q.1, q.2⟩ : ℂ) • x)

inductive HasValue {A : Type} [Zero A] [One A] [Add A] [Mul A] [Star A] [SMul ℂ A]
    (value : ℕ → Option A) : Term → A → Prop where
  | name {n x} : value n = some x → HasValue value (.name n) x
  | zero : HasValue value .zero 0
  | one : HasValue value .one 1
  | add {a b x y} : HasValue value a x → HasValue value b y → HasValue value (.add a b) (x+y)
  | mul {a b x y} : HasValue value a x → HasValue value b y → HasValue value (.mul a b) (x*y)
  | adjoint {a x} : HasValue value a x → HasValue value (.adjoint a) (star x)
  | scale {q : QI} {a x} : HasValue value a x →
      HasValue value (.scale q a) ((⟨q.1, q.2⟩ : ℂ) • x)

theorem run_sound {A : Type} [Zero A] [One A] [Add A] [Mul A] [Star A] [SMul ℂ A]
    {d : Dispatch} {e : ℕ} {value : ℕ → Option A}
    (h : ValidHandlers d e value) {t : Term} {z : A} (ht : HasValue value t z) (s : List ℕ) :
    ∃ k, run d e t.postfix s = Part.some (k :: s) ∧ value k = some z := by
  induction ht generalizing s with
  | name hx => exact ⟨_, by simp [Term.postfix, run, step], hx⟩
  | zero =>
    obtain ⟨k, hk, hv⟩ := h.zero
    exact ⟨k, by simp [Term.postfix, run, step, query, operands, hk], hv⟩
  | one =>
    obtain ⟨k, hk, hv⟩ := h.one
    exact ⟨k, by simp [Term.postfix, run, step, query, operands, hk], hv⟩
  | add _ _ ihx ihy =>
    obtain ⟨a, ha, hva⟩ := ihx s
    obtain ⟨b, hb, hvb⟩ := ihy (a :: s)
    obtain ⟨k, hk, hv⟩ := h.add a b _ _ hva hvb
    exact ⟨k, by simp [Term.postfix, run_append, ha, hb, run, step, query, operands, hk, List.getD], hv⟩
  | mul _ _ ihx ihy =>
    obtain ⟨a, ha, hva⟩ := ihx s
    obtain ⟨b, hb, hvb⟩ := ihy (a :: s)
    obtain ⟨k, hk, hv⟩ := h.mul a b _ _ hva hvb
    exact ⟨k, by simp [Term.postfix, run_append, ha, hb, run, step, query, operands, hk, List.getD], hv⟩
  | adjoint _ ih =>
    obtain ⟨a, ha, hva⟩ := ih s
    obtain ⟨k, hk, hv⟩ := h.adjoint a _ hva
    exact ⟨k, by simp [Term.postfix, run_append, ha, run, step, query, operands, hk, List.getD], hv⟩
  | @scale q a x _ ih =>
    obtain ⟨a', ha, hva⟩ := ih s
    obtain ⟨k, hk, hv⟩ := h.scale q a' _ hva
    exact ⟨k, by simp [Term.postfix, run_append, ha, run, step, query, operands, hk, List.getD], hv⟩

def lower (d : Dispatch) (n : ℕ) : Part ℕ :=
  (run d n.unpair.1 ((decode (α := List ℕ) n.unpair.2).getD []) []).map
    (fun s => s.getD 0 0)

theorem lower_sound {A : Type} [Zero A] [One A] [Add A] [Mul A] [Star A] [SMul ℂ A]
    {d : Dispatch} {e : ℕ} {value : ℕ → Option A} (h : ValidHandlers d e value)
    {t : Term} {v : A} (ht : HasValue value t v) :
    ∃ k, lower d (input e t.numeral) = Part.some k ∧ value k = some v := by
  obtain ⟨k, hk, hv⟩ := run_sound h ht []
  exact ⟨k, by simp [lower, input, Term.numeral, hk, List.getD], hv⟩


private theorem cTag : Primrec tag := Primrec.fst.comp Primrec.unpair
private theorem cArgA : Primrec argA := cTag.comp (Primrec.snd.comp Primrec.unpair)

private theorem cPair {α : Type} [Primcodable α] {a b : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec fun p => Nat.pair (a p) (b p) :=
  (Primrec₂.natPair).comp ha hb

private theorem cQuery {α : Type} [Primcodable α] {t a b : α → ℕ}
    (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun p => mkQuery (t p) (a p) (b p) :=
  cPair ht (cPair ha hb)

private theorem cOperands : Primrec operands := by
  unfold operands
  exact Primrec.ite (Primrec.nat_lt.comp cTag (Primrec.const 2)) (Primrec.const 2)
    (Primrec.ite (Primrec.nat_lt.comp cTag (Primrec.const 4)) (Primrec.const 1) (Primrec.const 0))

private theorem query_primrec : Primrec (fun p : ℕ × List ℕ => query p.1 p.2) := by
  have htag := cTag.comp (Primrec.fst : Primrec (fun p : ℕ × List ℕ => p.1))
  have ha := (Primrec.list_getD 0).comp (Primrec.snd : Primrec (fun p : ℕ × List ℕ => p.2))
    (Primrec.const 0)
  have hb := (Primrec.list_getD 0).comp (Primrec.snd : Primrec (fun p : ℕ × List ℕ => p.2))
    (Primrec.const 1)
  unfold query
  exact Primrec.ite (Primrec.nat_lt.comp htag (Primrec.const 2)) (cQuery htag hb ha)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (cQuery (Primrec.const 3) (cArgA.comp Primrec.fst) ha)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
        (cQuery (Primrec.const 2) ha (Primrec.const 0))
        (cQuery htag (Primrec.const 0) (Primrec.const 0))))

private abbrev Args := ℕ × ℕ × List ℕ

theorem step_partrec {d : Dispatch} (hd : Partrec d) :
    Partrec (fun p : Args => step d p.1 p.2.1 p.2.2) := by
  let flag (p : Args) : ℕ := if tag p.2.1 = 9 then 0 else 1
  have cflag : Primrec flag :=
    Primrec.ite (Primrec.eq.comp (cTag.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const 9)) (Primrec.const 0) (Primrec.const 1)
  have cQ : Primrec (fun p : Args => query p.2.1 p.2.2) :=
    query_primrec.comp Primrec.snd
  have cPush : Primrec (fun p : Args => argA p.2.1 :: p.2.2) :=
    Primrec.list_cons.comp (cArgA.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have cOrd : Partrec (fun p : Args =>
      (d (input p.1 (query p.2.1 p.2.2))).map fun w => w.pred :: p.2.2.drop (operands p.2.1)) := by
    apply Partrec.map (hd.comp (cPair Primrec.fst cQ).to_comp)
    apply Primrec₂.to_comp
    exact (Primrec.list_cons.comp (Primrec.pred.comp Primrec.snd)
      (Primrec.list_drop.comp (cOperands.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  refine (Partrec.nat_casesOn_right (f := flag) (h := fun p _ => _) cflag.to_comp
    cPush.to_comp (cOrd.comp Computable.fst).to₂).of_eq ?_
  intro p
  by_cases he : tag p.2.1 = 9 <;> simp [flag, step, he]

private def iterate (d : Dispatch) (e : ℕ) (l : List ℕ) (s : List ℕ) (i : ℕ) :
    Part (List ℕ) :=
  i.rec (Part.some s) fun j acc => acc.bind (step d e (l.getD j 0))

private theorem iterate_eq_run (d : Dispatch) (e : ℕ) (l s : List ℕ) (i : ℕ)
    (hi : i ≤ l.length) : iterate d e l s i = run d e (l.take i) s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i < l.length := Nat.lt_of_succ_le hi
    rw [List.take_succ_eq_append_getElem hlt, run_append, ← ih hlt.le]
    rw [List.getElem_eq_getD 0]
    simp [iterate, run]

theorem run_partrec {d : Dispatch} (hd : Partrec d) :
    Partrec (fun p : ℕ × List ℕ × List ℕ => run d p.1 p.2.1 p.2.2) := by
  let A := ℕ × List ℕ × List ℕ
  let B := A × ℕ × List ℕ
  have hlist : Computable (fun p : B => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hidx : Computable (fun p : B => p.2.1) := Computable.fst.comp Computable.snd
  have hget : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) :=
    (Primrec.list_getD (0 : ℕ)).to_comp
  have hinstr : Computable (fun p : B => p.1.2.1.getD p.2.1 0) :=
    hget.comp hlist hidx
  have he : Computable (fun p : B => p.1.1) := Computable.fst.comp Computable.fst
  have hstack : Computable (fun p : B => p.2.2) := Computable.snd.comp Computable.snd
  have hargs : Computable (fun p : B => (p.1.1, (p.1.2.1.getD p.2.1 0, p.2.2))) :=
    he.pair (hinstr.pair hstack)
  have hnext : Partrec (fun p : B => step d p.1.1 (p.1.2.1.getD p.2.1 0) p.2.2) :=
    Partrec.comp (f := fun p : Args => step d p.1 p.2.1 p.2.2)
      (g := fun p : B => (p.1.1, (p.1.2.1.getD p.2.1 0, p.2.2)))
      (step_partrec hd) hargs
  have hlen : Computable (fun p : A => p.2.1.length) :=
    Computable.list_length.comp (Computable.fst.comp Computable.snd)
  have hbase : Computable (fun p : A => p.2.2) := Computable.snd.comp Computable.snd
  have hh : Partrec₂ (fun (p : A) (js : ℕ × List ℕ) =>
      step d p.1 (p.2.1.getD js.1 0) js.2) := hnext.to₂
  have hIter : Partrec (fun p : A => iterate d p.1 p.2.1 p.2.2 p.2.1.length) :=
    Partrec.nat_rec hlen hbase.partrec hh
  refine hIter.of_eq fun p => ?_
  rw [iterate_eq_run d p.1 p.2.1 p.2.2 p.2.1.length (Nat.le_refl _), List.take_length]

theorem lower_partrec {d : Dispatch} (hd : Nat.Partrec d) : Nat.Partrec (lower d) := by
  apply Partrec.nat_iff.mp
  have ht : Computable (fun n : ℕ => (decode (α := List ℕ) n.unpair.2).getD []) :=
    Computable.option_getD (Computable.decode.comp (Computable.snd.comp Computable.unpair))
      (Computable.const [])
  have hrun : Partrec (fun n : ℕ =>
      run d n.unpair.1 ((decode (α := List ℕ) n.unpair.2).getD []) []) :=
    (run_partrec (Partrec.nat_iff.mpr hd)).comp
      ((Computable.fst.comp Computable.unpair).pair (ht.pair (Computable.const [])))
  have hget : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) :=
    (Primrec.list_getD (0 : ℕ)).to_comp
  have htop : Computable₂ (fun (_ : ℕ) (s : List ℕ) => s.getD 0 0) :=
    (hget.comp Computable.snd (Computable.const 0)).to₂
  exact hrun.map htop

theorem ordinary_code {d : Dispatch} (hd : Nat.Partrec d) :
    ∃ c : Nat.Partrec.Code, ∀ n, c.eval n = lower d n := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (lower_partrec hd)
  exact ⟨c, congrFun hc⟩

#print axioms lower_sound
#print axioms ordinary_code

end AFTermPostfixLower
