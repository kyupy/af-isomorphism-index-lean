import AFProtocolNormUpper

namespace AFProtocolNormUpper
abbrev Words := List ℕ
abbrev Table := List Words

/-- Numeric postfixWords assembly using earlier entries only. -/
def tableStep (leaf : ℕ → Words) (node : ℕ → Words → Words → Words)
    (p : ℕ × Table) : Table :=
  let n := p.1
  let entries := p.2
  let t := n.unpair
  let children := t.2.unpair
  entries ++ [if t.1 = 0 then leaf t.2 else
    node (t.1 - 1) (entries[children.1]?.getD []) (entries[children.2]?.getD [])]

def table (leaf : ℕ → Words) (node : ℕ → Words → Words → Words) : ℕ → Table
  | 0 => []
  | n+1 => tableStep leaf node (n,table leaf node n)

theorem table_spec (leaf : ℕ → Words) (node : ℕ → Words → Words → Words) (n : ℕ) :
    table leaf node n = (List.range n).map (foldTerm leaf node) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [table, ih, List.range_succ, List.map_append, List.map_singleton, tableStep]
    congr 1
    rw [foldTerm]
    by_cases h : n.unpair.1 = 0
    · simp [h]
    · have hp := Nat.unpair_add_le n
      have h₁ := Nat.unpair_left_le n.unpair.2
      have h₂ := Nat.unpair_right_le n.unpair.2
      have ht₁ : n.unpair.2.unpair.1 < n := by omega
      have ht₂ : n.unpair.2.unpair.2 < n := by omega
      simp [h, List.getElem?_map, List.getElem?_range ht₁, List.getElem?_range ht₂]

def postfixWords (leaf : ℕ → Words) (node : ℕ → Words → Words → Words) (t : ℕ) : Words :=
  (table leaf node (t+1))[t]?.getD []

theorem postfix_exact (leaf : ℕ → Words) (node : ℕ → Words → Words → Words) (n : ℕ) :
    postfixWords leaf node n = foldTerm leaf node n := by
  simp [postfixWords, table_spec]

theorem tableStep_primrec {leaf : ℕ → Words} {node : ℕ → Words → Words → Words}
    (hl : Primrec leaf) (hn : Primrec (fun p : ℕ × Words × Words => node p.1 p.2.1 p.2.2)) :
    Primrec (tableStep leaf node) := by
  let u : ℕ × Table → ℕ × ℕ := fun p => p.1.unpair
  let v : ℕ × Table → ℕ × ℕ := fun p => (u p).2.unpair
  have hu : Primrec u := Primrec.unpair.comp Primrec.fst
  have hv : Primrec v := Primrec.unpair.comp (Primrec.snd.comp hu)
  have lookup {f : (ℕ × Table) → ℕ} (hf : Primrec f) :
      Primrec (fun p => (p.2[f p]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hf) (Primrec.const [])
  have init : Primrec (fun x => leaf (u x).2) := hl.comp (Primrec.snd.comp hu)
  have step : Primrec (fun x => node ((u x).1 - 1) ((x.2[(v x).1]?).getD [])
      ((x.2[(v x).2]?).getD [])) :=
    hn.comp ((Primrec.nat_sub.comp (Primrec.fst.comp hu) (Primrec.const 1)).pair
      ((lookup (Primrec.fst.comp hv)).pair (lookup (Primrec.snd.comp hv))))
  have hflag : PrimrecPred (fun x => (u x).1 = 0) := Primrec.eq.comp
    (Primrec.fst.comp hu) (Primrec.const 0)
  exact Primrec.list_append.comp Primrec.snd
    (Primrec.list_cons.comp (Primrec.ite hflag init step) (Primrec.const []))

theorem postfix_primrec {leaf : ℕ → Words} {node : ℕ → Words → Words → Words}
    (hl : Primrec leaf) (hn : Primrec (fun p : ℕ × Words × Words => node p.1 p.2.1 p.2.2)) :
    Primrec (postfixWords leaf node) := by
  have ht : Primrec (table leaf node) :=
    (Primrec.nat_rec₁ [] (tableStep_primrec hl hn).to₂).of_eq (by intro n; induction n with
      | zero => rfl
      | succ n ih =>
        change tableStep leaf node (n,Nat.rec [] (fun a b => tableStep leaf node (a,b)) n) = _
        rw [ih, table])
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (ht.comp Primrec.succ) Primrec.id) (Primrec.const [])

end AFProtocolNormUpper

#print axioms AFProtocolNormUpper.postfix_exact
#print axioms AFProtocolNormUpper.postfix_primrec
namespace AFProtocolNormUpper
open AFProgramIndex Nat.Partrec Encodable

def instruction (tag a : ℕ) : ℕ := mkQuery tag a 0

theorem instruction_primrec : Primrec₂ instruction :=
  (Primrec.encode.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const (0 : ℕ))))).to₂

def postLeaf (i : ℕ) : Words := [instruction 9 i]

theorem postLeaf_primrec : Primrec postLeaf :=
  Primrec.list_cons.comp (instruction_primrec.comp (Primrec.const 9) Primrec.id) (Primrec.const [])

def postNode (canon : ℕ → ℕ) (r : ℕ) (l q : Words) : Words :=
  if r = 0 then [instruction 7 0] else
  if r = 1 then [instruction 8 0] else
  if r = 2 then l ++ q ++ [instruction 0 0] else
  if r = 3 then l ++ q ++ [instruction 1 0] else
  if r = 4 then l ++ [instruction 2 0] else
  if r = 5 then l ++ q ++ [instruction 3 (encode ((-1,0) : ℚ × ℚ)), instruction 0 0] else
  if r = 6 then l ++ [instruction 3 (encode ((0,1) : ℚ × ℚ))] else
  l ++ [instruction 3 (canon (r-7))]

theorem postNode_primrec {canon : ℕ → ℕ} (hc : Primrec canon) :
    Primrec (fun p : ℕ × Words × Words => postNode canon p.1 p.2.1 p.2.2) := by
  let pr : ℕ × Words × Words → ℕ := Prod.fst
  let pl : ℕ × Words × Words → Words := fun p => p.2.1
  let pq : ℕ × Words × Words → Words := fun p => p.2.2
  have hr : Primrec pr := Primrec.fst
  have hl : Primrec pl := Primrec.fst.comp Primrec.snd
  have hq : Primrec pq := Primrec.snd.comp Primrec.snd
  have eqN (n : ℕ) : PrimrecPred (fun p => pr p = n) := Primrec.eq.comp hr (Primrec.const _)
  have happ := Primrec.list_append.comp hl hq
  have form (xs : Words) : Primrec (fun a => (pl a ++ pq a) ++ xs) :=
    Primrec.list_append.comp happ (Primrec.const _)
  have form' (xs : Words) : Primrec (fun a => pl a ++ xs) :=
    Primrec.list_append.comp hl (Primrec.const _)
  have hc' := instruction_primrec.comp (Primrec.const 3)
    (hc.comp (Primrec.nat_sub.comp hr (Primrec.const 7)))
  have last := Primrec.list_append.comp hl (Primrec.list_cons.comp hc' (Primrec.const []))
  exact Primrec.ite (eqN 0) (Primrec.const _) (Primrec.ite (eqN 1) (Primrec.const _)
    (Primrec.ite (eqN 2) (form _) (Primrec.ite (eqN 3) (form _)
    (Primrec.ite (eqN 4) (form' _) (Primrec.ite (eqN 5) (form _)
    (Primrec.ite (eqN 6) (form' _) last))))))

def renameLeaf (seed : ℕ → ℕ → ℕ) (e t : ℕ) : ℕ :=
  if tag t = 9 then instruction 9 (seed e (argA t)) else t

def preparePostfix (canon : ℕ → ℕ) (seed : ℕ → ℕ → ℕ) (a : ℕ) : ℕ :=
  Nat.pair a.unpair.1 (encode ((foldTerm postLeaf (postNode canon) a.unpair.2).map
    (renameLeaf seed a.unpair.1)))

def mapPrefix (seed : ℕ → ℕ → ℕ) (e : ℕ) (l : Words) : ℕ → Words
  | 0 => []
  | k+1 => mapPrefix seed e l k ++ [renameLeaf seed e (l[k]?.getD 0)]

theorem mapPrefix_exact (seed : ℕ → ℕ → ℕ) (e : ℕ) (l : Words) (k : ℕ)
    (h : k ≤ l.length) :
    mapPrefix seed e l k = (l.take k).map (renameLeaf seed e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < l.length := Nat.lt_of_succ_le h
    rw [mapPrefix, ih hk.le, List.take_succ_eq_append_getElem hk, List.map_append]
    simp [List.getElem?_eq_getElem hk]

theorem renameLeaf_computable {seed : ℕ → ℕ → ℕ} (hs : Computable₂ seed) :
    Computable (fun p : ℕ × ℕ => renameLeaf seed p.1 p.2) := by
  have hc := (Primrec.eq.comp (tag_primrec.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ)))
      (Primrec.const 9)).decide
  have hr := instruction_primrec.to_comp.comp (Computable.const 9)
    (hs.comp Computable.fst (argA_primrec.to_comp.comp Computable.snd))
  apply (Computable.cond hc.to_comp hr Computable.snd).of_eq
  intro p
  by_cases h : tag p.2 = 9 <;> simp [renameLeaf,h]

theorem remapped_computable {seed : ℕ → ℕ → ℕ} (hs : Computable₂ seed) :
    Computable (fun p : ℕ × Words => p.2.map (renameLeaf seed p.1)) := by
  let step (x : ℕ × Words) (y : ℕ × Words) :=
    y.2 ++ [renameLeaf seed x.1 (x.2[y.1]?.getD 0)]
  have hx : Primrec (fun p : (ℕ × Words) × (ℕ × Words) =>
      (p.1.2[p.2.1]?).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.const 0)
  have hrename := (renameLeaf_computable hs).comp
    ((Primrec.fst.comp Primrec.fst).to_comp.pair hx.to_comp)
  have hstep : Computable₂ step := (Primrec.list_append.to_comp.comp
    ((Primrec.snd.comp Primrec.snd).to_comp)
    (Primrec.list_cons.to_comp.comp hrename (Computable.const []))).to₂
  apply (Computable.nat_rec (Primrec.list_length.to_comp.comp Computable.snd)
    (Computable.const []) hstep).of_eq
  intro p
  have eq (k : ℕ) : Nat.rec [] (fun a b => step p (a,b)) k =
      mapPrefix seed p.1 p.2 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change step p (k,Nat.rec [] (fun a b => step p (a,b)) k) = _
      rw [ih]
      rfl
  rw [eq, mapPrefix_exact _ _ _ _ (Nat.le_refl _), List.take_length]

set_option maxHeartbeats 2000000 in
theorem preparePostfix_computable {canon : ℕ → ℕ} (hc : Primrec canon)
    {seed : ℕ → ℕ → ℕ} (hs : Computable₂ seed) : Computable (preparePostfix canon seed) := by
  have hsrc := (Primrec.fst.comp Primrec.unpair).to_comp
  have hterm := (Primrec.snd.comp Primrec.unpair).to_comp
  have htab := (postfix_primrec postLeaf_primrec (postNode_primrec hc)).to_comp.comp hterm
  have hraw := htab.of_eq (fun a => postfix_exact postLeaf (postNode canon) a.unpair.2)
  have hlist := (remapped_computable hs).comp (hsrc.pair hraw)
  exact Primrec₂.natPair.to_comp.comp hsrc (Primrec.encode.to_comp.comp hlist)

end AFProtocolNormUpper
namespace AFProtocolNormUpper
open AFProgramIndex Nat.Partrec Encodable

theorem preparePostfix_exact (canon : ℕ → ℕ) (seed : ℕ → ℕ → ℕ) (e t : ℕ) :
    preparePostfix canon seed (input e t) = input e
      (encode ((foldTerm postLeaf (postNode canon) t).map (renameLeaf seed e))) := by
  simp [preparePostfix,input]

theorem syntax_lower_code (raw : Nat.Partrec.Code) {canon : ℕ → ℕ} (hc : Primrec canon)
    {seed : ℕ → ℕ → ℕ} (hs : Computable₂ seed) :
    ∃ lower : Nat.Partrec.Code, ∀ e t, lower.eval (input e t) =
      raw.eval (input e (encode ((foldTerm postLeaf (postNode canon) t).map (renameLeaf seed e)))) := by
  obtain ⟨prep,hprep⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (preparePostfix_computable hc hs).partrec)
  refine ⟨Nat.Partrec.Code.comp raw prep,?_⟩
  intro e t
  change (prep.eval (input e t)).bind (fun n => raw.eval n) = _
  rw [congrFun hprep (input e t)]
  change (Part.some (preparePostfix canon seed (input e t))).bind (fun n => raw.eval n) = _
  rw [Part.bind_some,preparePostfix_exact]

/-- Free syntax recursion for any representation with the same variable and
operation maps; useful when checking the native handler's typed stack AST. -/
theorem foldTerm_hom {X Y : Type*} (g : ℕ → X) (h : ℕ → Y)
    (opX : ℕ → X → X → X) (opY : ℕ → Y → Y → Y) (f : X → Y)
    (hvar : ∀ i, f (g i) = h i)
    (hnode : ∀ r i j, f (opX r i j) = opY r (f i) (f j)) (n : ℕ) :
    f (foldTerm g opX n) = foldTerm h opY n := by
  by_cases hp : n.unpair.1 = 0
  · rw [foldTerm.eq_1 g opX n, foldTerm.eq_1 h opY n]
    simp [hp,hvar]
  · rw [foldTerm.eq_1 g opX n, foldTerm.eq_1 h opY n]
    simp only [dite_eq_right hp, hnode]
    rw [foldTerm_hom g h opX opY f hvar hnode n.unpair.2.unpair.1]
    rw [foldTerm_hom g h opX opY f hvar hnode n.unpair.2.unpair.2]
termination_by n
decreasing_by
  all_goals
    have h := Nat.unpair_add_le n
    have h1 := Nat.unpair_left_le n.unpair.2
    have h2 := Nat.unpair_right_le n.unpair.2
    omega

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.preparePostfix_computable
#print axioms AFProtocolNormUpper.syntax_lower_code
#print axioms AFProtocolNormUpper.foldTerm_hom

namespace AFProtocolNormUpper
open AFProgramIndex Nat.Partrec Encodable

theorem rename_ops (seed : ℕ → ℕ → ℕ) (e : ℕ) (canon : ℕ → ℕ) (r : ℕ) (l q : Words) :
    (postNode canon r l q).map (renameLeaf seed e) =
      postNode canon r (l.map (renameLeaf seed e)) (q.map (renameLeaf seed e)) := by
  unfold postNode
  split_ifs <;> simp [renameLeaf,instruction]

theorem compiledTree_eq (canon : ℕ → ℕ) (seed : ℕ → ℕ → ℕ) (e t : ℕ) :
    (foldTerm postLeaf (postNode canon) t).map (renameLeaf seed e) =
      foldTerm (fun i => postLeaf (seed e i)) (postNode canon) t := by
  apply foldTerm_hom
  · intro i
    simp [postLeaf,renameLeaf,instruction]
  · exact rename_ops seed e canon

/-- Portability of the adapter to a separately certified postfix AST:
only the local constructor equations are needed. -/
theorem translate_through_typed_ast {T : Type*} (astLeaf : ℕ → T)
    (astOp : ℕ → T → T → T) (out : T → Words) (canon : ℕ → ℕ) (seed : ℕ → ℕ → ℕ)
    (leaf : ∀ a, out (astLeaf a) = postLeaf a)
    (op : ∀ r a b, out (astOp r a b) = postNode canon r (out a) (out b)) (e t : ℕ) :
    preparePostfix canon seed (input e t) =
      input e (encode (out (foldTerm (fun i => astLeaf (seed e i)) astOp t))) := by
  rw [preparePostfix_exact, compiledTree_eq]
  rw [foldTerm_hom _ _ _ _ _ (fun i => leaf (seed e i)) op t]

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.translate_through_typed_ast

namespace AFProtocolNormUpper
open AFProgramIndex Encodable
#guard preparePostfix id (fun e i => e+i)
    (input 4 (difference (Nat.pair 0 1) (Nat.pair 0 2))) ==
  input 4 (encode ([mkQuery 9 5 0,mkQuery 9 6 0,
    mkQuery 3 (encode ((-1,0) : ℚ × ℚ)) 0,mkQuery 0 0 0] : List ℕ))
#guard preparePostfix id (fun e i => e+i)
    (input 4 (op 6 (Nat.pair 0 1) (Nat.pair 0 10))) ==
  input 4 (encode ([mkQuery 9 5 0,
    mkQuery 3 (encode ((0,1) : ℚ × ℚ)) 0] : List ℕ))
end AFProtocolNormUpper
