import AFRemovalPhaseOne
import AFReservedPhaseIssued

/-! Least points of nonempty sets decidable in the actual reserved
hierarchy, assuming no descent in that same class. No lightface
classification is needed for the oracle search. -/
namespace AFReserveLeast

open AFReserveJumpHierarchy AFKBQueryComputability AFRelativeJump
open AFReservedHierarchyClosure AFRemovalPhaseZero

abbrev Tape := AFReserveJumpHierarchy.Tape

theorem total_comp {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (asOracle f)) (hg : Nat.RecursiveIn O (asOracle g)) :
    Nat.RecursiveIn O (asOracle (fun n => f (g n))) := by
  apply (hf.comp hg).of_eq
  intro n
  change (Part.some (g n)).bind (asOracle f) = Part.some (f (g n))
  exact Part.bind_some _ _

theorem total_pair {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (asOracle f)) (hg : Nat.RecursiveIn O (asOracle g)) :
    Nat.RecursiveIn O (asOracle (fun n => Nat.pair (f n) (g n))) := by
  apply (hf.pair hg).of_eq
  intro n
  change (Part.some (Nat.pair (f n)) <*> Part.some (g n) : Part ℕ) = _
  change (pure (Nat.pair (f n)) <*> pure (g n) : Part ℕ) = _
  rw [pure_seq]
  rfl

theorem ordinary {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Computable f) :
    Nat.RecursiveIn O (asOracle f) :=
  (Partrec.nat_iff.mp hf.partrec).recursiveIn

theorem tape_query (D : Tape) {q : ℕ → ℕ} (hq : Computable q) :
    Nat.RecursiveIn {asOracle D} (asOracle (fun n => D (q n))) :=
  total_comp (.oracle _ (by simp)) (ordinary hq)

def memberBit (n : ℕ) : ℕ := cond (n == 1) 0 1

theorem memberBit_comp : Computable memberBit :=
  Computable.cond ((Primrec₂.to_comp Primrec.beq).comp Computable.id (Computable.const 1))
    (Computable.const 0) (Computable.const 1)

theorem memberBit_zero (n : ℕ) : memberBit n = 0 ↔ n = 1 := by
  by_cases h : n = 1 <;> simp [memberBit,h]

/-- Specialize the already checked finite existential scan to a
membership tape. Only the projection of the candidate name matters;
the syntactic phase coordinate itself is ignored by this adapter. -/
def adapted (D : Tape) (q : ℕ) : ℕ := memberBit (D q.unpair.1)

theorem adapted_recursive (D : Tape) : Nat.RecursiveIn {asOracle D} (asOracle (adapted D)) := by
  unfold adapted
  exact total_comp (f := memberBit) (g := fun n => D n.unpair.1)
    (ordinary memberBit_comp) (tape_query D (Computable.fst.comp Computable.unpair))

def next {P : OrderCode} (K : Inputs P id) (D : Tape) (n : ℕ) : Part ℕ :=
  eval (asOracle (adapted D)) (phaseZeroCode K) (input 0 n 0 0)

private theorem searchInput_comp : Computable (fun n : ℕ => input 0 n 0 0) :=
  (Primrec₂.to_comp Primrec₂.natPair).comp (Computable.const 0)
    ((Primrec₂.to_comp Primrec₂.natPair).comp Computable.id (Computable.const (Nat.pair 0 0)))

theorem next_recursive {P : OrderCode} (K : Inputs P id) (D : Tape) :
    Nat.RecursiveIn {asOracle D} (next K D) := by
  have h : Nat.RecursiveIn {asOracle (adapted D)}
      (eval (asOracle (adapted D)) (phaseZeroCode K)) := eval_recursive _ _
  have hOrig : Nat.RecursiveIn {asOracle D} (eval (asOracle (adapted D)) (phaseZeroCode K)) :=
    h.subst fun _ he => (Set.mem_singleton_iff.mp he).symm ▸ adapted_recursive D
  apply (hOrig.comp (ordinary searchInput_comp)).of_eq
  intro n
  exact Part.bind_some _ _

theorem next_dom {P : OrderCode} (K : Inputs P id) (D : Tape) (n : ℕ) :
    (next K D n).Dom ↔ ∃ b, P.Rel b n ∧ D b = 1 := by
  rw [next,phaseZero_dom]
  simp only [adapted,Nat.unpair_pair,id_eq,memberBit_zero]

theorem next_mem {P : OrderCode} (K : Inputs P id) (D : Tape) {n b : ℕ}
    (h : b ∈ next K D n) : P.Rel b n ∧ D b = 1 := by
  change b ∈ Nat.rfind (fun u => (fun m => decide (m = 0)) <$>
    eval (asOracle (adapted D)) (testCode K) (Nat.pair (input 0 n 0 0) u)) at h
  have hb := Nat.rfind_spec h
  rw [testCode_eval,earlierAddress_input] at hb
  change true ∈ (Part.some _).map (fun m : ℕ => decide (m = 0)) at hb
  rw [Part.map_some] at hb
  have hdec : decide (earlierGuard P (Nat.pair (input 0 n 0 0) b) +
      adapted D (Nat.pair (id b) (bitIndex (Nat.unpair 0).2 0 b 0 0)) = 0) = true :=
    (Part.mem_some_iff.mp (show true ∈ Part.some _ from hb)).symm
  have hr := of_decide_eq_true hdec
  simpa only [Nat.add_eq_zero_iff,earlierGuard_zero,adapted,Nat.unpair_pair,id_eq,
    memberBit_zero] using hr

def iterate {P : OrderCode} (K : Inputs P id) (D : Tape) (seed : ℕ) : ℕ → Part ℕ
  | 0 => Part.some seed
  | k+1 => (iterate K D seed k).bind (next K D)

private theorem iterate_recursive {P : OrderCode} (K : Inputs P id)
    (D : Tape) (seed : ℕ) : Nat.RecursiveIn {asOracle D} (iterate K D seed) := by
  let O : Set (ℕ →. ℕ) := {asOracle D}
  let f : ℕ →. ℕ := next K D
  let proj (n : ℕ) := n.unpair.2.unpair.2
  have hProj : Primrec proj :=
    (Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)
  have hs : Nat.RecursiveIn O (fun _ => Part.some seed) := ordinary (Computable.const seed)
  have ht : Nat.RecursiveIn O (fun n => f (proj n)) := by
    apply ((next_recursive K D).comp (ordinary hProj.to_comp)).of_eq
    intro n
    exact Part.bind_some _ _
  have hc := Nat.RecursiveIn.prec hs ht
  have hWhole : Nat.RecursiveIn O (fun n => iterate K D seed n.unpair.2) := by
    apply hc.of_eq
    intro n
    change Nat.rec (motive := fun _ => Part ℕ) (Part.some seed) (fun j p => p.bind
      (fun z => f (proj (Nat.pair n.unpair.1 (Nat.pair j z))))) n.unpair.2 = _
    generalize n.unpair.2 = k
    induction k with
    | zero => rfl
    | succ j ih =>
      change (Nat.rec (motive := fun _ => Part ℕ) (Part.some seed) (fun j p => p.bind
        (fun z => f (proj (Nat.pair n.unpair.1 (Nat.pair j z))))) j).bind
          (fun z => f (proj (Nat.pair n.unpair.1 (Nat.pair j z)))) =
        (iterate K D seed j).bind (next K D)
      rw [ih]
      simp only [proj,Nat.unpair_pair]
      rfl
  have hp : Primrec (fun n : ℕ => Nat.pair 0 n) :=
    Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
  apply (hWhole.comp (ordinary hp.to_comp)).of_eq
  intro n
  change (Part.some (Nat.pair 0 n)).bind
    (fun u => iterate K D seed u.unpair.2) = iterate K D seed n
  rw [Part.bind_some,Nat.unpair_pair]

/-- Absence of a least point makes the oracle search total along its
trajectory from any one member, so its entire descent is relative
computable in the very same tape. -/
theorem relativeDescent {P : OrderCode} (K : Inputs P id) (D : Tape)
    {seed : ℕ} (hseed : D seed = 1)
    (hLower : ∀ n, D n = 1 → ∃ b, P.Rel b n ∧ D b = 1) :
    ∃ f : Tape, ComputableIn {asOracle D} f ∧
      ∀ n, D (f n) = 1 ∧ P.Rel (f (n+1)) (f n) := by
  classical
  have hRun (n : ℕ) : ∃ a : ℕ, a ∈ iterate K D seed n ∧ D a = 1 := by
    induction n with
    | zero => exact ⟨seed,Part.mem_some _,hseed⟩
    | succ n ih =>
      obtain ⟨a,ha,haa⟩ := ih
      obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp ((next_dom K D a).mpr (hLower a haa))
      exact ⟨b,Part.mem_bind ha hb,(next_mem K D hb).2⟩
  let f := fun n => (hRun n).choose
  have hF (n : ℕ) : f n ∈ iterate K D seed n ∧ D (f n) = 1 := (hRun n).choose_spec
  refine ⟨f,?_,fun n => ⟨(hF n).2,?_⟩⟩
  · change RecursiveIn {asOracle D} (asOracle f)
    exact RecursiveIn.iff_nat.mpr ((iterate_recursive K D seed).of_eq_tot
      (fun n => (hF n).1))
  · have hstep : f (n+1) ∈ (iterate K D seed n).bind (next K D) := (hF (n+1)).1
    obtain ⟨b,hb,hnext⟩ := Part.mem_bind_iff.mp hstep
    have he : b = f n := Part.mem_unique hb (hF n).1
    exact (next_mem K D (he ▸ hnext)).1

def HasClassDescent (P : OrderCode) : Prop :=
  ∃ f : Tape, InClass f ∧ ∀ n, P.Rel (f (n+1)) (f n)

/-- The exact raw least-name theorem in the existing reserve class. -/
theorem class_least {P : OrderCode} (hP : EffectiveOrder P) (hL : P.StrictLinear)
    (hNo : ¬ HasClassDescent P) {D : Tape} (hD : InClass D)
    (hAccepted : ∀ n, D n = 1 → P.accepts n = true)
    (hNonempty : ∃ n, D n = 1) :
    ∃ a : ℕ, D a = 1 ∧ ∀ b, D b = 1 → a = b ∨ P.Rel a b := by
  classical
  by_contra hLeast
  have hLower (n : ℕ) (hn : D n = 1) : ∃ b, P.Rel b n ∧ D b = 1 := by
    by_contra h
    apply hLeast
    refine ⟨n,hn,fun b hb => ?_⟩
    by_cases he : n = b
    · exact Or.inl he
    · rcases hL.total (hAccepted n hn) (hAccepted b hb) he with ht | ht
      · exact Or.inr ht
      · exact (h ⟨b,ht,hb⟩).elim
  obtain ⟨K⟩ := inputs_exist P id hP.accepts hP.before Computable.id
  obtain ⟨seed,hseed⟩ := hNonempty
  obtain ⟨f,hf,hd⟩ := relativeDescent K D hseed hLower
  obtain ⟨w⟩ := hD
  exact hNo ⟨f,⟨w.lower hf⟩,fun n => (hd n).2⟩

open AFChurchKleene AFHarrisonBlockLength

/-- A set of points of the given actual presentation has a
reserve-computable Boolean membership tape on accepted raw names. -/
def ClassSet {α : Type} [LinearOrder α] (M : Presentation α) (S : Set α) : Prop :=
  ∃ D : Tape, InClass D ∧
    (∀ n, D n = 1 → M.code.accepts n = true) ∧
    (∀ a : α, D (M.names a).val = 1 ↔ a ∈ S)

theorem presentation_strictLinear {α : Type} [LinearOrder α] (M : Presentation α) :
    M.code.StrictLinear where
  irrefl a h := by
    let u : Point M.code := ⟨a,h.1⟩
    exact (lt_irrefl (M.names.symm u)) (M.names.symm.map_rel_iff.mpr
      (show PointLT M.code u u from h))
  trans {a b c} hab hbc := by
    let u : Point M.code := ⟨a,hab.1⟩
    let v : Point M.code := ⟨b,hab.2.1⟩
    let w : Point M.code := ⟨c,hbc.2.1⟩
    have h₀ : M.names.symm u < M.names.symm v := M.names.symm.map_rel_iff.mpr
      (show PointLT M.code u v from hab)
    have h₁ : M.names.symm v < M.names.symm w := M.names.symm.map_rel_iff.mpr
      (show PointLT M.code v w from hbc)
    exact (show PointLT M.code u w from M.names.symm.map_rel_iff.mp (h₀.trans h₁))
  total {a b} ha hb hne := by
    let u : Point M.code := ⟨a,ha⟩
    let v : Point M.code := ⟨b,hb⟩
    obtain h | h | h := lt_trichotomy (M.names.symm u) (M.names.symm v)
    · exact Or.inl (show PointLT M.code u v from M.names.symm.map_rel_iff.mp h)
    · exact (hne (congrArg Subtype.val (M.names.symm.injective h))).elim
    · exact Or.inr (show PointLT M.code v u from M.names.symm.map_rel_iff.mp h)

/-- Exact EffectiveLeast interface used in the Harrison block lemmas. -/
theorem effectiveLeast_of_noClassDescent {α : Type} [LinearOrder α] (M : Presentation α)
    (hNo : ¬ HasClassDescent M.code) : EffectiveLeast (ClassSet M) := by
  rintro S ⟨D,hD,hAcc,hExact⟩ ⟨s,hs⟩
  obtain ⟨n,hn,hMin⟩ := class_least ⟨M.accepts,M.before⟩ (presentation_strictLinear M)
    hNo hD hAcc ⟨(M.names s).val,(hExact s).mpr hs⟩
  let p : Point M.code := ⟨n,hAcc n hn⟩
  let a : α := M.names.symm p
  have ea : M.names a = p := M.names.apply_symm_apply p
  refine ⟨a,⟨(hExact a).mp (by rw [ea]; exact hn),fun b hb => ?_⟩⟩
  obtain h | h := hMin (M.names b).val ((hExact b).mpr hb)
  · exact le_of_eq (M.names.injective (ea.trans (Subtype.ext h)))
  · exact (M.names.symm.map_rel_iff.mpr
      (show PointLT M.code p (M.names b) from h)).le.trans_eq (M.names.symm_apply_apply b)

end AFReserveLeast

#print axioms AFReserveLeast.next_recursive
#print axioms AFReserveLeast.next_mem
#print axioms AFReserveLeast.relativeDescent
#print axioms AFReserveLeast.class_least

#print axioms AFReserveLeast.effectiveLeast_of_noClassDescent
