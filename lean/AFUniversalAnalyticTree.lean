import AFOracleTracePacketAccess
import AFAnalyticPrefix
import KleeneBrouwer

/-! One universal primitive-recursive tree family for accepting runs of one
uniform oracle code per predicate, with authenticated finite oracle replies. -/
namespace AFUniversalAnalyticTree

set_option maxHeartbeats 300000

open AFRelativeJump AFOracleTraceMachine AFOracleTraceAggregate AFOracleTracePacketAccess

abbrev Tape := ℕ → ℕ
abbrev Packet := ℕ × ℕ × ℕ
abbrev Word := List ℕ

def oracleSlot (a : ℕ) : ℕ := Nat.pair 0 a
def packetSlot (n : ℕ) : ℕ := Nat.pair 1 n

def oracleTrack (W : Tape) : Tape := fun a => W (oracleSlot a)

def pack (D C : Tape) (i : ℕ) : ℕ :=
  if i.unpair.1 = 0 then D i.unpair.2 else C i.unpair.2

@[simp] theorem pack_oracle (D C : Tape) (a : ℕ) :
    pack D C (oracleSlot a) = D a := by simp [pack, oracleSlot]
@[simp] theorem pack_packet (D C : Tape) (n : ℕ) :
    pack D C (packetSlot n) = C n := by simp [pack, packetSlot]

def packetCode (p : Packet) : ℕ := Nat.pair p.1 (Nat.pair p.2.1 p.2.2)
def decodePacket (p : ℕ) : Packet := (p.unpair.1, p.unpair.2.unpair)
@[simp] theorem decodePacket_code (p : Packet) : decodePacket (packetCode p) = p := by
  rcases p with ⟨k,z,w⟩
  simp [decodePacket, packetCode]

def query (i n : ℕ) : ℕ := Nat.pair i.unpair.1 (Nat.pair i.unpair.2 n)

def suppliedAt (s : Word) (a v : ℕ) : Bool :=
  (s[oracleSlot a]?).casesOn true (fun u => decide (u = v))

def checkAsk (s : Word) (ask : Option (Option ℕ)) (v : ℕ) : Bool :=
  ask.casesOn false (fun a => a.casesOn (decide (v = 0)) (fun j => suppliedAt s j v))

def checkStep (s : Word) (p : Packet) (j : ℕ) : Bool :=
  (answerAt (p.2.2,j)).casesOn false (checkAsk s (requestAt (p.1,p.2.1,j)))

def checkPacket (i : ℕ) (s : Word) (n : ℕ) (p : Packet) : Bool :=
  encodedCheck (query i n,p.1,1,p.2.1,p.2.2) &&
    (List.range p.1).all (checkStep s p)

def rejected (i : ℕ) (_k : ℕ) (s : Word) (n : ℕ) : Bool :=
  ((s[packetSlot n]?).map (fun p => !checkPacket i s n (decodePacket p))).getD false

def universalFamily (i : ℕ) : AFKleeneBrouwer.Tree where
  accepts := AFAnalyticPrefix.accept (rejected i)
  prefix_closed s t h := by
    simpa using AFAnalyticPrefix.accept_take (rejected i) h s.length

private theorem initial_lookup (W : Tape) (k j : ℕ) :
    (AFAnalyticPrefix.initial W k)[j]? = if j < k then some (W j) else none := by
  by_cases h : j < k
  · simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_range h,
      Option.map_some, ite_eq_left h]
  · have hl : (List.range k).length ≤ j := by
      simpa only [List.length_range] using Nat.le_of_not_gt h
    simp only [AFAnalyticPrefix.initial, List.getElem?_map, List.getElem?_eq_none hl,
      Option.map_none, ite_eq_right h]

private theorem unpair_pr : Primrec (fun n : ℕ => n.unpair) := Primrec.unpair
private theorem oracleSlot_pr : Primrec oracleSlot := Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
private theorem packetSlot_pr : Primrec packetSlot := Primrec₂.natPair.comp (Primrec.const 1) Primrec.id
private theorem decodePacket_pr : Primrec decodePacket :=
  (Primrec.fst.comp unpair_pr).pair (unpair_pr.comp (Primrec.snd.comp unpair_pr))

private theorem query_pr : Primrec₂ query :=
  Primrec₂.natPair.comp (Primrec.fst.comp (unpair_pr.comp Primrec.fst))
    (Primrec₂.natPair.comp (Primrec.snd.comp (unpair_pr.comp Primrec.fst)) Primrec.snd)

private theorem suppliedAt_pr : Primrec (fun (x : Word × ℕ × ℕ) => suppliedAt x.1 x.2.1 x.2.2) := by
  unfold suppliedAt
  have hg : Primrec (fun (x : Word × ℕ × ℕ) => x.1[oracleSlot x.2.1]?) :=
    Primrec.list_getElem?.comp Primrec.fst (oracleSlot_pr.comp (Primrec.fst.comp Primrec.snd))
  exact Primrec.option_casesOn hg (Primrec.const true)
    ((Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).decide.to₂)

private theorem checkAsk_pr :
    Primrec (fun (x : Word × Option (Option ℕ) × ℕ) => checkAsk x.1 x.2.1 x.2.2) := by
  unfold checkAsk
  have ha : Primrec (fun (x : Word × Option (Option ℕ) × ℕ) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  refine Primrec.option_casesOn ha (Primrec.const false) ?_
  let Y := (Word × Option (Option ℕ) × ℕ) × Option ℕ
  have hmid : Primrec (fun (y : Y) =>
    @Option.casesOn ℕ (fun _ => Bool) y.2 (decide (y.1.2.2 = 0))
      (fun j => suppliedAt y.1.1 j y.1.2.2)) := by
    have ho : Primrec (fun (y : Y) => y.2) := Primrec.snd
    refine Primrec.option_casesOn ho
      ((Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)).decide) ?_
    have hf : Primrec (fun (z : Y × ℕ) => suppliedAt z.1.1.1 z.2 z.1.1.2.2) :=
      suppliedAt_pr.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
    exact hf.to₂
  exact hmid.to₂

private theorem checkStep_pr :
    Primrec (fun (x : Word × Packet × ℕ) => checkStep x.1 x.2.1 x.2.2) := by
  let X := Word × Packet × ℕ
  have hp : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hw := Primrec.snd.comp (Primrec.snd.comp hp)
  have hk := Primrec.fst.comp hp
  have hz := Primrec.fst.comp (Primrec.snd.comp hp)
  have ha := answerAt_primrec.comp (hw.pair hj)
  have hq := requestAt_primrec.comp (hk.pair (hz.pair hj))
  unfold checkStep
  exact Primrec.option_casesOn ha (Primrec.const false)
    ((checkAsk_pr.comp ((Primrec.fst.comp Primrec.fst).pair
      ((hq.comp Primrec.fst).pair Primrec.snd))).to₂)

private theorem checkPacket_pr :
    Primrec (fun (x : ℕ × Word × ℕ × Packet) => checkPacket x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let X := ℕ × Word × ℕ × Packet
  have hi : Primrec (fun x : X => x.1) := Primrec.fst
  have hs : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk := Primrec.fst.comp hp
  have hz := Primrec.fst.comp (Primrec.snd.comp hp)
  have hw := Primrec.snd.comp (Primrec.snd.comp hp)
  unfold checkPacket
  apply Primrec.and.comp
  · exact encodedCheck_primrec.comp ((query_pr.comp hi hn).pair
      (hk.pair ((Primrec.const 1).pair (hz.pair hw))))
  · exact Primrec.list_all (Primrec.list_range.comp hk)
      ((checkStep_pr.comp ((hs.comp Primrec.fst).pair
        ((hp.comp Primrec.fst).pair Primrec.snd))).to₂)

section
attribute [local irreducible] Nat.pair Nat.unpair Nat.sqrt checkPacket decodePacket query packetSlot


private abbrev X := ℕ × Word × ℕ
private theorem packetLookup_pr : Primrec (fun (x : X) => x.2.1[packetSlot x.2.2]?) :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd)
      (packetSlot_pr.comp (Primrec.snd.comp Primrec.snd))

private abbrev Z := X × ℕ
private theorem packetArgs_pr :
    Primrec (fun (z : Z) => (z.1.1, z.1.2.1, z.1.2.2, decodePacket z.2)) := by
  have hi : Primrec (fun (z : Z) => z.1.1) := Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun (z : Z) => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec (fun (z : Z) => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hp : Primrec (fun (z : Z) => decodePacket z.2) := decodePacket_pr.comp Primrec.snd
  exact hi.pair (hs.pair (hn.pair hp))

private theorem packetNeg_pr :
    Primrec₂ (fun (x : X) p => !checkPacket x.1 x.2.1 x.2.2 (decodePacket p)) :=
  (Primrec.not.comp (checkPacket_pr.comp packetArgs_pr)).to₂

private theorem packetOption_pr : Primrec
    (fun (x : X) => (x.2.1[packetSlot x.2.2]?).map
      (fun p => !checkPacket x.1 x.2.1 x.2.2 (decodePacket p))) :=
    Primrec.option_map packetLookup_pr packetNeg_pr

private theorem rejected_pr : Primrec (fun (x : X) => rejected x.1 0 x.2.1 x.2.2) := by
  unfold rejected
  exact Primrec.option_getD.comp packetOption_pr (Primrec.const false)

private abbrev Cut := (ℕ × Word) × ℕ
private abbrev Step := Cut × ℕ

private theorem cutoffArgs_pr :
    Primrec (fun (z : Step) => (z.1.1.1, z.1.1.2.take z.1.2, z.2)) := by
  have ht : Primrec (fun (z : Step) => z.1.1.2.take z.1.2) :=
    Primrec.list_take.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hf : Primrec (fun (z : Step) => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hq : Primrec (fun (z : Step) => z.2) := Primrec.snd
  exact hf.pair (ht.pair hq)

private theorem cutoffStep0_pr :
    Primrec (fun (z : Step) => !rejected z.1.1.1 0 (z.1.1.2.take z.1.2) z.2) :=
  Primrec.not.comp (rejected_pr.comp cutoffArgs_pr)

private theorem rejected_ignore (i k : ℕ) (s : Word) (n : ℕ) :
    rejected i k s n = rejected i 0 s n := rfl

private theorem cutoffStep_pr :
    Primrec₂ (fun (y : Cut) q => !rejected y.1.1 y.2 (y.1.2.take y.2) q) := by
  simpa only [rejected_ignore] using cutoffStep0_pr.to₂

private theorem cutoffRange_pr : Primrec (fun (y : Cut) => List.range y.2) :=
  Primrec.list_range.comp Primrec.snd

private theorem cutoff_pr :
    Primrec₂ (fun (x : ℕ × Word) k =>
      (List.range k).all (fun q => !rejected x.1 k (x.2.take k) q)) :=
  (Primrec.list_all cutoffRange_pr cutoffStep_pr).to₂

private theorem prefixRange_pr : Primrec (fun (x : ℕ × Word) => List.range (x.2.length + 1)) :=
  Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))

theorem uniform_primrec : Primrec₂ (fun i s => (universalFamily i).accepts s) :=
  (Primrec.list_all prefixRange_pr cutoff_pr).to₂

end

@[simp] theorem oracleTrack_pack (D C : Tape) :
    oracleTrack (pack D C) = D := by
  funext a
  exact pack_oracle D C a

theorem checkStep_of_match (W : Tape) (p : Packet) (k j : ℕ)
    (hm : AnswersMatch (oracleTrack W) p.1 p.2.1 p.2.2) (hj : j < p.1) :
    checkStep (AFAnalyticPrefix.initial W k) p j = true := by
  rcases hm.2 j hj with ⟨hr,hv⟩ | ⟨a,v,hr,hv,hav⟩
  · have hr' : requestAt (p.1,p.2.1,j) = some none := of_decide_eq_true hr
    have hv' : answerAt (p.2.2,j) = some 0 := of_decide_eq_true hv
    simp [checkStep, hr', hv', checkAsk]
  · have hr' : requestAt (p.1,p.2.1,j) = some (some a) := of_decide_eq_true hr
    have hv' : answerAt (p.2.2,j) = some v := of_decide_eq_true hv
    by_cases h : oracleSlot a < k
    · simpa [checkStep, hr', hv', checkAsk, suppliedAt, initial_lookup, h, oracleTrack] using hav
    · simp [checkStep, hr', hv', checkAsk, suppliedAt, initial_lookup, h]

theorem matches_of_eventual_check (W : Tape) (p : Packet) (m : ℕ)
    (hlen : answerLengthEq (p.2.2,p.1) = true)
    (h : ∀ k, m ≤ k → ∀ j, j < p.1 →
      checkStep (AFAnalyticPrefix.initial W k) p j = true) :
    AnswersMatch (oracleTrack W) p.1 p.2.1 p.2.2 := by
  refine ⟨hlen, fun j hj => ?_⟩
  cases hv : answerAt (p.2.2,j) with
  | none =>
    have hw := h m (Nat.le_refl _) j hj
    simp [checkStep,hv] at hw
  | some v =>
    cases hr : requestAt (p.1,p.2.1,j) with
    | none =>
      have hw := h m (Nat.le_refl _) j hj
      simp [checkStep,hv,hr,checkAsk] at hw
    | some request =>
      cases request with
      | none =>
        have hw := h m (Nat.le_refl _) j hj
        have hv0 : v = 0 := by simpa [checkStep,hv,hr,checkAsk] using hw
        exact Or.inl ⟨by simp [requestNone,hr], by simp [answerAtEq,hv,hv0]⟩
      | some a =>
        let k := max m (oracleSlot a + 1)
        have hak : oracleSlot a < k := Nat.lt_of_succ_le (le_max_right _ _)
        have hw := h k (le_max_left _ _) j hj
        have he : oracleTrack W a = v := by
          simpa [checkStep,hv,hr,checkAsk,suppliedAt,initial_lookup,hak,oracleTrack] using hw
        exact Or.inr ⟨a,v,by simp [requestSome,hr],by simp [answerAtEq,hv],he⟩

private theorem encoded_answerLength {q v : ℕ} {p : Packet}
    (h : encodedCheck (q,p.1,v,p.2.1,p.2.2) = true) :
    answerLengthEq (p.2.2,p.1) = true := by
  simp only [encodedCheck, suppliedCheck, Bool.and_eq_true] at h
  exact h.2.2.1

theorem branch_iff_authenticated (i : ℕ) :
    AFKleeneBrouwer.HasBranch (universalFamily i) ↔
      ∃ D : Tape, ∀ n, ∃ k z w,
        AnswersMatch D k z w ∧ encodedCheck (query i n,k,1,z,w) = true := by
  classical
  change (∃ W, AFAnalyticPrefix.Branch (rejected i) W) ↔ _
  constructor
  · rintro ⟨W,hW⟩
    have hb := (AFAnalyticPrefix.branch_iff_bounded (rejected i) W).mp hW
    refine ⟨oracleTrack W, fun n => ?_⟩
    let p := decodePacket (W (packetSlot n))
    let m := max (n + 1) (packetSlot n + 1)
    have pass : ∀ k, m ≤ k → checkPacket i (AFAnalyticPrefix.initial W k) n p = true := by
      intro k hk
      have hn : n < k := Nat.lt_of_succ_le ((le_max_left _ _).trans hk)
      have hp : packetSlot n < k := Nat.lt_of_succ_le ((le_max_right _ _).trans hk)
      have hh := hb k n hn
      rw [rejected, initial_lookup, ite_eq_left hp] at hh
      change (!checkPacket i (AFAnalyticPrefix.initial W k) n p) = false at hh
      cases hcp : checkPacket i (AFAnalyticPrefix.initial W k) n p with
      | false => simp [hcp] at hh
      | true => rfl
    have he := (Bool.and_eq_true_iff.mp (pass m (Nat.le_refl _))).1
    refine ⟨p.1,p.2.1,p.2.2, matches_of_eventual_check W p m (encoded_answerLength he) ?_,he⟩
    intro k hk j hj
    exact (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (pass k hk)).2) _ (List.mem_range.mpr hj)
  · rintro ⟨D,h⟩
    choose k z w hm he using h
    let C : Tape := fun n => packetCode (k n,z n,w n)
    let W := pack D C
    refine ⟨W,(AFAnalyticPrefix.branch_iff_bounded (rejected i) W).mpr ?_⟩
    intro N n _
    by_cases hn : packetSlot n < N
    · have hp : checkPacket i (AFAnalyticPrefix.initial W N) n (k n,z n,w n) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨he n,List.all_eq_true.mpr ?_⟩
        intro j hj
        have hmatch : AnswersMatch (oracleTrack W) (k n) (z n) (w n) := by
          simpa only [W,oracleTrack_pack] using hm n
        exact checkStep_of_match W (k n,z n,w n) N j hmatch (List.mem_range.mp hj)
      rw [rejected, initial_lookup, ite_eq_left hn]
      change (!checkPacket i (AFAnalyticPrefix.initial W N) n
        (decodePacket (W (packetSlot n)))) = false
      have hc : W (packetSlot n) = packetCode (k n,z n,w n) := pack_packet D C n
      rw [hc, decodePacket_code, hp]
      rfl
    · rw [rejected, initial_lookup, ite_eq_right hn]
      rfl

private theorem exact_output_iff_authenticated (D : Tape) (c : Code) (a : ℕ) :
    1 ∈ eval (AFKBQueryComputability.asOracle D) c a ↔
      ∃ k z w, AnswersMatch D k z w ∧
        encodedCheck (Nat.pair (index c) a,k,1,z,w) = true := by
  rw [eval_iff_trace]
  constructor
  · rintro ⟨k,r,hr⟩
    obtain ⟨z,hz⟩ := (exists_numeric_iff D k (.call c a []) (.ret 1 [])).mpr ⟨r,hr⟩
    have hc : numericQueryCheck D (Nat.pair (index c) a) k 1 z = true := by
      simpa [numericQueryCheck] using hz
    obtain ⟨w,hw,he⟩ := (numericQueryCheck_iff_authenticated D _ _ _ _).mp hc
    exact ⟨k,z,w,hw,he⟩
  · rintro ⟨k,z,w,hw,he⟩
    have hc := (numericQueryCheck_iff_authenticated D _ _ _ _).mpr ⟨w,hw,he⟩
    have hz : numericCheck D k (.call c a []) (.ret 1 []) z = true := by
      simpa [numericQueryCheck] using hc
    obtain ⟨r,hr⟩ := (exists_numeric_iff D k (.call c a []) (.ret 1 [])).mp ⟨z,hz⟩
    exact ⟨k,r,hr⟩

theorem branch_iff_code (c : Code) (e : ℕ) :
    AFKleeneBrouwer.HasBranch (universalFamily (Nat.pair (index c) e)) ↔
      ∃ Z : Tape, ∀ n, 1 ∈ eval (AFKBQueryComputability.asOracle Z) c (Nat.pair e n) := by
  rw [branch_iff_authenticated]
  simp only [query,Nat.unpair_pair]
  constructor
  · rintro ⟨Z,hZ⟩
    exact ⟨Z,fun n => (exact_output_iff_authenticated Z c _).mpr (hZ n)⟩
  · rintro ⟨Z,hZ⟩
    exact ⟨Z,fun n => (exact_output_iff_authenticated Z c _).mp (hZ n)⟩

theorem primitive_recursive_many_one (c : Code) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e,
      ((∃ Z : Tape, ∀ n, 1 ∈ eval (AFKBQueryComputability.asOracle Z) c (Nat.pair e n)) ↔
        AFKleeneBrouwer.HasBranch (universalFamily (f e))) :=
  ⟨fun e => Nat.pair (index c) e,
    Primrec₂.natPair.comp (Primrec.const _) Primrec.id, fun e => (branch_iff_code c e).symm⟩

#print axioms AFUniversalAnalyticTree.uniform_primrec
#print axioms AFUniversalAnalyticTree.branch_iff_authenticated
#print axioms AFUniversalAnalyticTree.branch_iff_code
#print axioms AFUniversalAnalyticTree.primitive_recursive_many_one

end AFUniversalAnalyticTree
