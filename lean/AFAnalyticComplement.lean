import AFNumericSkolem
import AFHierarchyEasyAtoms
import AFDecisionTableAuth

/-!
# Countable coanalytic definitions and their complement witnesses

The class has countably many indices, each describing at most one total
function, and one universal real quantifier per index over a finite
arithmetic formula. A counterexample real and its numeric Skolem strategy
are separate tracks. The final tests are indexed only by natural numbers.
-/

namespace AFAnalyticComplement

open AFNumericSkolem

abbrev Oracle := Nat → Nat

def AtIndex (A : NumberFormula) (f : Oracle) (n : Nat) : Prop :=
  ∀ w : Oracle, A.eval (join f w) [n]

def InClass (A : NumberFormula) (f : Oracle) : Prop :=
  ∃ n, AtIndex A f n

def IndexUnique (A : NumberFormula) : Prop :=
  ∀ n f g, AtIndex A f n → AtIndex A g n → f = g

/-- Countably many partial singleton descriptions cannot cover Baire space. -/
theorem exists_off_countable_unique (R : Nat → Oracle → Prop)
    (h : ∀ n f g, R n f → R n g → f = g) :
    ∃ f : Oracle, ∀ n, ¬ R n f := by
  classical
  let pick (n : Nat) : Oracle :=
    if hn : ∃ f : Oracle, R n f then Classical.choose hn else fun _ => 0
  let f (n : Nat) : Nat := (pick n n).succ
  refine ⟨f, ?_⟩
  intro n hn
  have hExists : ∃ g : Oracle, R n g := ⟨f, hn⟩
  have hPick : R n (pick n) := by
    simpa only [pick, dite_eq_left hExists] using Classical.choose_spec hExists
  have he : f = pick n := h n f (pick n) hn hPick
  exact Nat.succ_ne_self _ (congrFun he n)

theorem exists_off_class (A : NumberFormula) (h : IndexUnique A) :
    ∃ f : Oracle, ¬ InClass A f := by
  obtain ⟨f, hf⟩ := exists_off_countable_unique (fun n f => AtIndex A f n) h
  exact ⟨f, fun ⟨n, hn⟩ => hf n hn⟩

def source (z : Oracle) : Oracle := track z 0

def realCounterexample (z : Oracle) (n : Nat) : Oracle :=
  track (track (track z 1) 0) n

def skolemChoices (z : Oracle) (n : Nat) : Oracle :=
  track (track (track z 1) 1) n

def localOracle (z : Oracle) (n : Nat) : Oracle :=
  join (join (source z) (realCounterexample z n)) (skolemChoices z n)

/-- The pair-indexed, quantifier-free matrix after prenex and Skolem normalization. -/
def test (A : NumberFormula) (z : Oracle) (k : Nat) : Prop :=
  (NumberFormula.not A).test [k.unpair.1] (localOracle z k.unpair.1) k.unpair.2

private theorem not_index_iff (A : NumberFormula) (f : Oracle) (n : Nat) :
    ¬ AtIndex A f n ↔
      ∃ w s : Oracle, ∀ q, (NumberFormula.not A).test [n] (join (join f w) s) q := by
  unfold AtIndex
  rw [not_forall]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, ha, hTest⟩ :=
      (NumberFormula.eval_iff_joined_tests (NumberFormula.not A) (join f w) [n]).1 hw
    refine ⟨w, track a 1, fun q => ?_⟩
    have hOracle : join (join f w) (track a 1) = join (track a 0) (track a 1) := by
      rw [ha]
    rw [hOracle]
    simpa only [NumberFormula.test, track_join_zero, track_join_one] using hTest q
  · rintro ⟨w, s, hTest⟩
    exact ⟨w, (NumberFormula.eval_iff_joined_tests (NumberFormula.not A) (join f w) [n]).2
      ⟨join (join f w) s, track_join_zero _ _, hTest⟩⟩

/-- Complementing the countable class uses genuine real witnesses; arithmetic
numeric witnesses are separately Skolemized and packed in another track. -/
theorem not_class_iff_test (A : NumberFormula) (f : Oracle) :
    ¬ InClass A f ↔ ∃ z : Oracle, source z = f ∧ ∀ k : Nat, test A z k := by
  classical
  constructor
  · intro hf
    have hEach (n : Nat) := (not_index_iff A f n).1 (fun hn => hf ⟨n, hn⟩)
    let W (n : Nat) : Oracle := Classical.choose (hEach n)
    let S (n : Nat) : Oracle := Classical.choose (Classical.choose_spec (hEach n))
    have hTest (n q : Nat) :
        (NumberFormula.not A).test [n] (join (join f (W n)) (S n)) q :=
      Classical.choose_spec (Classical.choose_spec (hEach n)) q
    let w : Oracle := fun k => W k.unpair.1 k.unpair.2
    let s : Oracle := fun k => S k.unpair.1 k.unpair.2
    let z : Oracle := join f (join w s)
    have hW (n : Nat) : realCounterexample z n = W n := by
      change track (track (track (join f (join w s)) 1) 0) n = W n
      simp only [track_join_one, track_join_zero]
      funext q
      exact congrArg (fun p : Nat × Nat => W p.1 p.2) (Nat.unpair_pair n q)
    have hS (n : Nat) : skolemChoices z n = S n := by
      change track (track (track (join f (join w s)) 1) 1) n = S n
      simp only [track_join_one]
      funext q
      exact congrArg (fun p : Nat × Nat => S p.1 p.2) (Nat.unpair_pair n q)
    have hSource : source z = f := track_join_zero f (join w s)
    refine ⟨z, hSource, fun k => ?_⟩
    simpa only [test, localOracle, hSource, hW, hS] using hTest k.unpair.1 k.unpair.2
  · rintro ⟨z, hz, h⟩ ⟨n, hn⟩
    apply (not_index_iff A f n).2 ⟨realCounterexample z n, skolemChoices z n, ?_⟩ hn
    intro q
    simpa only [test, localOracle, Nat.unpair_pair, hz] using h (Nat.pair n q)

/-- The exact remaining realization interface: an arithmetic circuit must
realize the normalized complement matrix on every oracle and numeric index. -/
def Realizes (A : NumberFormula) (matrix : AFOracleArithmetic.Formula) : Prop :=
  ∀ z k, matrix.eval z k = true ↔ test A z k

def Branches (matrix : AFOracleArithmetic.Formula) (z : Oracle) : Prop :=
  AFAnalyticPrefix.Branch (AFOracleCircuit.reject matrix.code) z

theorem not_class_iff_projected_branch (A : NumberFormula) (matrix : AFOracleArithmetic.Formula)
    (h : Realizes A matrix) (f : Oracle) :
    ¬ InClass A f ↔ ∃ z : Oracle, source z = f ∧ Branches matrix z := by
  rw [not_class_iff_test]
  refine exists_congr (fun z => and_congr_right (fun _ => ?_))
  exact (forall_congr' (h z)).symm.trans (AFOracleArithmetic.Formula.branch_iff_forall matrix z).symm

/-- Nonemptiness and exclusion are both checked. This conclusion is
conditional on the precise circuit realization, not a supplied tree theorem. -/
theorem branches_nonempty_no_class (A : NumberFormula) (matrix : AFOracleArithmetic.Formula)
    (h : Realizes A matrix) (hu : IndexUnique A) :
    (∃ z, Branches matrix z) ∧ ∀ z, Branches matrix z → ¬ InClass A (source z) := by
  obtain ⟨f, hf⟩ := exists_off_class A hu
  obtain ⟨z, _, hz⟩ := (not_class_iff_projected_branch A matrix h f).1 hf
  exact ⟨⟨z, hz⟩, fun w hw => (not_class_iff_projected_branch A matrix h (source w)).2
    ⟨w, rfl, hw⟩⟩

def ReindexClosed (C : Oracle → Prop) : Prop :=
  ∀ z p : Oracle, Primrec p → C z → C (z ∘ p)

theorem source_index_prim : Primrec (Nat.pair 0) :=
  Primrec₂.natPair.comp (Primrec.const 0) Primrec.id

theorem source_closed {C : Oracle → Prop} (h : ReindexClosed C) {z : Oracle} (hz : C z) :
    C (source z) :=
  h z (Nat.pair 0) source_index_prim hz

/-- Exclusion applies to the entire coded branch when the class is closed
under primitive-recursive oracle reindexing. -/
theorem branches_nonempty_no_class_path (A : NumberFormula) (matrix : AFOracleArithmetic.Formula)
    (h : Realizes A matrix) (hu : IndexUnique A) (hc : ReindexClosed (InClass A)) :
    (∃ z, Branches matrix z) ∧ ∀ z, Branches matrix z → ¬ InClass A z := by
  obtain ⟨he, hn⟩ := branches_nonempty_no_class A matrix h hu
  exact ⟨he, fun z hb hz => hn z hb (source_closed hc hz)⟩

theorem tree_computable (matrix : AFOracleArithmetic.Formula) :
    Computable (AFAnalyticPrefix.accept (AFOracleCircuit.reject matrix.code)) :=
  AFOracleArithmetic.Formula.accept_computable matrix

/-- Track agreement is exactly what the already-checked table authentication
tree preserves when it appends computation-budget witnesses. -/
def AgreeFirstFour (w z : Oracle) : Prop :=
  ∀ tag input, tag < 4 → AFDecisionTableAuth.atTrack w tag input = AFDecisionTableAuth.atTrack z tag input

theorem presentation_eq {w z : Oracle} (h : AgreeFirstFour w z) :
    AFHierarchyEasyAtoms.presentation w = AFHierarchyEasyAtoms.presentation z := by
  unfold AFHierarchyEasyAtoms.presentation
  have hDom : (fun x => AFHierarchyEasyAtoms.isSet (AFHierarchyEasyAtoms.access w 0 x)) =
      (fun x => AFHierarchyEasyAtoms.isSet (AFHierarchyEasyAtoms.access z 0 x)) :=
    funext fun x => congrArg AFHierarchyEasyAtoms.isSet (h 0 x (by decide))
  have hBefore : (fun x y => AFHierarchyEasyAtoms.isSet (AFHierarchyEasyAtoms.access w 1 (Nat.pair x y))) =
      (fun x y => AFHierarchyEasyAtoms.isSet (AFHierarchyEasyAtoms.access z 1 (Nat.pair x y))) :=
    funext fun x => funext fun y => congrArg AFHierarchyEasyAtoms.isSet (h 1 (Nat.pair x y) (by decide))
  rw [hDom, hBefore, show AFHierarchyEasyAtoms.access w 3 0 = AFHierarchyEasyAtoms.access z 3 0 from
    h 3 0 (by decide)]

theorem history_eq {w z : Oracle} (h : AgreeFirstFour w z) :
    AFHierarchyEasyAtoms.history w = AFHierarchyEasyAtoms.history z :=
  funext fun x => h 2 x (by decide)

/-- An existential presentation/hierarchy witness can gain authenticated
computation-budget tracks without changing its actual order or rows. -/
theorem table_witness_iff_branch (e : Nat) (Q : AFHierarchyRows.Presentation → Oracle → Prop) :
    (∃ z, AFDecisionTableAuth.Authenticated e z ∧
      Q (AFHierarchyEasyAtoms.presentation z) (AFHierarchyEasyAtoms.history z)) ↔
    ∃ w, AFAnalyticPrefix.Branch (AFDecisionTableAuth.reject e) w ∧
      Q (AFHierarchyEasyAtoms.presentation w) (AFHierarchyEasyAtoms.history w) := by
  constructor
  · rintro ⟨z, hAuth, hQ⟩
    obtain ⟨w, hKeep, hBranch⟩ := (AFDecisionTableAuth.authenticated_iff_exists_branch e z).1 hAuth
    refine ⟨w, hBranch, ?_⟩
    rwa [presentation_eq hKeep, history_eq hKeep]
  · rintro ⟨w, hBranch, hQ⟩
    exact ⟨w, AFDecisionTableAuth.authenticated_of_branch e w hBranch, hQ⟩

/-- Semantic shape of a recursive-order/reserve-hierarchy description.
The numeric index can package the order, selected row, and computing code. -/
structure ReserveSemantics where
  good : Nat → Prop
  descending : Nat → Oracle → Prop
  hierarchy : Nat → Oracle → Prop
  computes : Nat → Oracle → Oracle → Prop

def ReserveAtIndex (R : ReserveSemantics) (f : Oracle) (n : Nat) : Prop :=
  R.good n ∧ (∀ d, ¬ R.descending n d) ∧
    ∀ H, R.hierarchy n H → R.computes n H f

def InReserveClass (R : ReserveSemantics) (f : Oracle) : Prop :=
  ∃ n, ReserveAtIndex R f n

/-- One universally quantified function suffices: the tracks range independently. -/
def reserveSentence (R : ReserveSemantics) (f w : Oracle) (n : Nat) : Prop :=
  R.good n ∧ ¬ R.descending n (track w 0) ∧
    (R.hierarchy n (track w 1) → R.computes n (track w 1) f)

theorem reserveAtIndex_iff_forall (R : ReserveSemantics) (f : Oracle) (n : Nat) :
    ReserveAtIndex R f n ↔ ∀ w, reserveSentence R f w n := by
  constructor
  · rintro ⟨hGood, hDesc, hComp⟩ w
    exact ⟨hGood, hDesc _, hComp _⟩
  · intro h
    refine ⟨(h (fun _ => 0)).1, ?_, ?_⟩
    · intro d
      simpa only [track_join_zero] using (h (join d (fun _ => 0))).2.1
    · intro H
      simpa only [track_join_one] using (h (join (fun _ => 0) H)).2.2

/-- Existence of one hierarchy on good well-orders and determinism of the
selected computation suffice for singleton descriptions; hierarchy uniqueness
is not needed for this particular step. -/
theorem reserveAtIndex_unique (R : ReserveSemantics)
    (existsHierarchy : ∀ n, R.good n → (∀ d, ¬ R.descending n d) → ∃ H, R.hierarchy n H)
    (compUnique : ∀ n H f g, R.computes n H f → R.computes n H g → f = g) :
    ∀ n f g, ReserveAtIndex R f n → ReserveAtIndex R g n → f = g := by
  intro n f g hf hg
  obtain ⟨H, hH⟩ := existsHierarchy n hf.1 hf.2.1
  exact compUnique n H f g (hf.2.2 H hH) (hg.2.2 H hH)

def ImplementsReserve (R : ReserveSemantics) (A : NumberFormula) : Prop :=
  ∀ f w n, A.eval (join f w) [n] ↔ reserveSentence R f w n

theorem atIndex_iff_reserve (R : ReserveSemantics) (A : NumberFormula)
    (h : ImplementsReserve R A) (f : Oracle) (n : Nat) :
    AtIndex A f n ↔ ReserveAtIndex R f n :=
  (forall_congr' (fun w => h f w n)).trans (reserveAtIndex_iff_forall R f n).symm

theorem not_reserve_iff_test (R : ReserveSemantics) (A : NumberFormula)
    (h : ImplementsReserve R A) (f : Oracle) :
    ¬ InReserveClass R f ↔ ∃ z : Oracle, source z = f ∧ ∀ k : Nat, test A z k :=
  (not_congr (exists_congr (atIndex_iff_reserve R A h f)).symm).trans
    (not_class_iff_test A f)

/-- Precise conditional terminal for this semantic reserve interface. -/
theorem reserve_branches_nonempty_off_class (R : ReserveSemantics) (A : NumberFormula)
    (matrix : AFOracleArithmetic.Formula) (hA : ImplementsReserve R A) (hM : Realizes A matrix)
    (existsHierarchy : ∀ n, R.good n → (∀ d, ¬ R.descending n d) → ∃ H, R.hierarchy n H)
    (compUnique : ∀ n H f g, R.computes n H f → R.computes n H g → f = g) :
    (∃ z, Branches matrix z) ∧ ∀ z, Branches matrix z → ¬ InReserveClass R (source z) := by
  have hu : IndexUnique A :=
    fun n f g hf hg => reserveAtIndex_unique R existsHierarchy compUnique n f g
      ((atIndex_iff_reserve R A hA f n).1 hf) ((atIndex_iff_reserve R A hA g n).1 hg)
  obtain ⟨hExist, hExclude⟩ := branches_nonempty_no_class A matrix hM hu
  refine ⟨hExist, fun z hz ⟨n, hn⟩ => ?_⟩
  exact hExclude z hz ⟨n, (atIndex_iff_reserve R A hA (source z) n).2 hn⟩

theorem reserve_branches_nonempty_no_class_path (R : ReserveSemantics) (A : NumberFormula)
    (matrix : AFOracleArithmetic.Formula) (hA : ImplementsReserve R A) (hM : Realizes A matrix)
    (existsHierarchy : ∀ n, R.good n → (∀ d, ¬ R.descending n d) → ∃ H, R.hierarchy n H)
    (compUnique : ∀ n H f g, R.computes n H f → R.computes n H g → f = g)
    (hc : ReindexClosed (InReserveClass R)) :
    (∃ z, Branches matrix z) ∧ ∀ z, Branches matrix z → ¬ InReserveClass R z := by
  obtain ⟨he, hn⟩ := reserve_branches_nonempty_off_class R A matrix hA hM existsHierarchy compUnique
  exact ⟨he, fun z hb hz => hn z hb (source_closed hc hz)⟩

end AFAnalyticComplement
