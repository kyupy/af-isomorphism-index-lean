import AFHarrisonPlateauClosure
import AFHarrisonPlateauWitness

/-! Interpretation of the concrete word checker as the semantic selected
plateau chain, with no oracle for membership in a well-ordered class. -/

open Set
universe u

namespace AFHarrisonPlateauWitness

open AFReserveJumpHierarchy AFHarrisonPlateauRanks

variable {L : Type u} [LinearOrder L]

abbrev Names (P : OrderCode) := {q : ℕ // P.accepts q = true}

def NameRel (P : OrderCode) (a b : Names P) : Prop := P.Rel a.val b.val

variable {P : OrderCode} (E : ((· < ·) : L → L → Prop) ≃r NameRel P)

private def encode (x : L) : ℕ := (E x).val

private def decode (u : ℕ) (hu : P.accepts u = true) : L := E.symm ⟨u, hu⟩

@[simp] private theorem encode_decode (u : ℕ) (hu : P.accepts u = true) :
    encode E (decode E u hu) = u := congrArg Subtype.val (E.apply_symm_apply ⟨u, hu⟩)

private theorem encode_accepts (x : L) : P.accepts (encode E x) = true := (E x).property

private theorem encode_injective : Function.Injective (encode E) := fun _ _ h =>
  E.injective (Subtype.ext h)

private theorem cmp {x y : L} : P.before (encode E x) (encode E y) = true ↔ x < y :=
  ⟨fun h => E.map_rel_iff.mp ⟨encode_accepts E x, encode_accepts E y, h⟩,
    fun h => (E.map_rel_iff.mpr h).2.2⟩

private theorem inClip_true {b x u : L} :
    inClip P (encode E b) (encode E x) (encode E u) = true ↔ u ∈ Icc x b := by
  simp only [inClip, Bool.and_eq_true, encode_accepts, true_and, Bool.not_eq_true',
    mem_Icc]
  exact and_congr (Bool.eq_false_iff.trans ((not_congr (cmp E)).trans not_lt))
    (Bool.eq_false_iff.trans ((not_congr (cmp E)).trans not_lt))

private theorem clip_accepts {b x u : ℕ} (h : inClip P b x u = true) :
    P.accepts u = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1

private def pointIn (b x : L) (u : ℕ)
    (h : inClip P (encode E b) (encode E x) u = true) : Icc x b :=
  ⟨decode E u (clip_accepts h), (inClip_true E).mp (by simpa using h)⟩

@[simp] private theorem encode_pointIn {b x : L} {u : ℕ}
    (h : inClip P (encode E b) (encode E x) u = true) :
    encode E (pointIn E b x u h).val = u := encode_decode E _ _

private theorem headChecks {b e : ℕ} {w : ℕ → ℕ}
    (h : ∀ i c u v, totalCheck P b e w i c u v = true) (i : ℕ) :
    P.accepts b = true ∧ P.accepts (chain w i) = true ∧
    P.before (chain w i) (if i = 0 then b else chain w (i - 1)) = true ∧
    chain w (chosenIndex w) = e := by
  have hh := h i 0 0 0
  simp only [totalCheck, Bool.and_eq_true, beq_iff_eq] at hh
  exact ⟨hh.1.1.1.1, hh.1.1.1.2, hh.1.1.2, hh.1.2⟩

private theorem middleChecks {b e : ℕ} {w : ℕ → ℕ}
    (h : ∀ i c u v, totalCheck P b e w i c u v = true)
    {i c : ℕ}
    (hc : P.accepts c = true)
    (hcx : P.before c (chain w i) = false)
    (hca : P.before c (if i = 0 then b else chain w (i - 1)) = true) :
    let A := inClip P b (chain w i)
    let B := inClip P b c
    let f := forward w i c
    let g := backward w i c
    (∀ u, A u = true → B (f u) = true ∧ g (f u) = u) ∧
    (∀ u, B u = true → A (g u) = true ∧ f (g u) = u) ∧
    (∀ u v, A u = true → A v = true → P.before (f u) (f v) = P.before u v) := by
  have hh (u v : ℕ) := h i c u v
  simp only [totalCheck, hc, hcx, hca, Bool.not_false, Bool.true_and, ite_true,
    Bool.and_eq_true] at hh
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    simpa [hu] using (hh u u).2.1.1
  · intro u hu
    simpa [hu] using (hh u u).2.1.2
  · intro u v hu hv
    simpa [hu, hv] using (hh u v).2.2

private theorem leftChecks {b e : ℕ} {w : ℕ → ℕ}
    (h : ∀ i c u v, totalCheck P b e w i c u v = true)
    {i c : ℕ}
    (hc : P.accepts c = true) (hcx : P.before c (chain w i) = true) :
    let A := inClip P b (chain w i)
    let B := inClip P b c
    let z := target w i c
    let d := descending w i c
    let k := strictForward w i c
    (∀ u, B (d u) = true ∧ P.before (d (u + 1)) (d u) = true) ∨
    (B z = true ∧
      (∀ u, A u = true → B (k u) = true ∧ P.before (k u) z = true) ∧
      (∀ u v, A u = true → A v = true →
        P.before (k u) (k v) = P.before u v ∧ (k u = k v → u = v))) := by
  have hh (u v : ℕ) := h i c u v
  by_cases hd : choice w i c = 0
  · simp only [totalCheck, hc, hcx, hd, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false,
      beq_self_eq_true, ite_true, Bool.and_eq_true] at hh
    exact Or.inl (fun u => ⟨(hh u u).2.1.1, (hh u u).2.2⟩)
  · simp only [totalCheck, hc, hcx, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, beq_eq_false_iff_ne.mpr hd] at hh
    refine Or.inr ⟨(hh 0 0).2.1.1, ?_, ?_⟩
    · intro u hu
      simpa [hu] using (hh u u).2.1.2
    · intro u v hu hv
      simpa [hu, hv, Bool.or_eq_true, or_iff_not_imp_left] using (hh u v).2.2

/-- With the exact named order, every accepted tape determines an actual
selected chain and identifies the requested endpoint as one of its points. -/
theorem selectedChain_of_all_checks (b : L) (e : ℕ) (w : ℕ → ℕ)
    (h : ∀ i c u v, totalCheck P (encode E b) e w i c u v = true) :
    ∃ x : ℕ → L, SelectedChain b x ∧ ∃ i, encode E (x i) = e := by
  let x (i : ℕ) := decode E (chain w i) (headChecks h i).2.1
  have hx (i : ℕ) : encode E (x i) = chain w i := encode_decode E _ _
  have hs (i : ℕ) : Step (if i = 0 then b else x (i - 1)) b (x i) := by
    let a := if i = 0 then b else x (i - 1)
    have ha : encode E a = (if i = 0 then encode E b else chain w (i - 1)) := by
      by_cases hi : i = 0 <;> simp [a, hi, hx]
    have hxa : x i < a := (cmp E).mp (by rw [hx, ha]; exact (headChecks h i).2.2.1)
    refine ⟨hxa, ?_, ?_⟩
    · intro c hxc hca
      obtain ⟨hf, hg, hrel⟩ := middleChecks h (i := i) (c := encode E c)
        (encode_accepts E c)
        (by rw [← hx]; exact Bool.eq_false_iff.mpr (fun hb => (not_lt_of_ge hxc) ((cmp E).mp hb)))
        (by rw [← ha]; exact (cmp E).mpr hca)
      let f (u : Icc (x i) b) : Icc c b :=
        pointIn E b c (forward w i (encode E c) (encode E u.val))
          ((hf _ (by rw [← hx]; exact (inClip_true E).mpr u.property)).1)
      let g (v : Icc c b) : Icc (x i) b :=
        pointIn E b (x i) (backward w i (encode E c) (encode E v.val))
          (by rw [hx]; exact (hg _ ((inClip_true E).mpr v.property)).1)
      refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_⟩⟩
      · intro u
        apply Subtype.ext
        apply encode_injective E
        simp only [g, f, encode_pointIn]
        exact (hf _ (by rw [← hx]; exact (inClip_true E).mpr u.property)).2
      · intro v
        apply Subtype.ext
        apply encode_injective E
        simp only [g, f, encode_pointIn]
        exact (hg _ ((inClip_true E).mpr v.property)).2
      · intro u v
        change (f u).val < (f v).val ↔ u.val < v.val
        rw [← cmp E, ← cmp E]
        simp only [f, encode_pointIn]
        rw [hrel _ _ (by rw [← hx]; exact (inClip_true E).mpr u.property)
          (by rw [← hx]; exact (inClip_true E).mpr v.property)]
    · intro c hcx
      obtain hd | ⟨hz, hk, hrel⟩ := leftChecks h (i := i) (c := encode E c)
        (encode_accepts E c) (by rw [← hx]; exact (cmp E).mpr hcx)
      · apply Or.inl
        intro hWF
        let : WellFoundedLT (Icc c b) := hWF
        let d (n : ℕ) : Icc c b :=
          pointIn E b c (descending w i (encode E c) n) (hd n).1
        have hdesc (n : ℕ) : d (n + 1) < d n := by
          apply (cmp E).mp
          simpa only [d, encode_pointIn] using (hd n).2
        exact (wellFounded_iff_isEmpty_descending_chain.mp wellFounded_lt).false ⟨d, hdesc⟩
      · apply Or.inr
        let z := pointIn E b c _ hz
        let k (u : Icc (x i) b) : Iio z :=
          ⟨pointIn E b c (strictForward w i (encode E c) (encode E u.val))
            (hk _ (by rw [← hx]; exact (inClip_true E).mpr u.property)).1, by
            apply (cmp E).mp
            simpa only [z, encode_pointIn] using
              (hk _ (by rw [← hx]; exact (inClip_true E).mpr u.property)).2⟩
        refine ⟨z, ⟨⟨⟨k, ?_⟩, ?_⟩⟩⟩
        · intro u v huv
          apply Subtype.ext
          apply encode_injective E
          exact (hrel _ _ (by rw [← hx]; exact (inClip_true E).mpr u.property)
            (by rw [← hx]; exact (inClip_true E).mpr v.property)).2
              (by simpa only [k, encode_pointIn] using
                (congrArg (fun y : Iio z => encode E y.val.val) huv))
        · intro u v
          change (k u).val.val < (k v).val.val ↔ u.val < v.val
          rw [← cmp E, ← cmp E]
          simp only [k, encode_pointIn]
          rw [(hrel _ _ (by rw [← hx]; exact (inClip_true E).mpr u.property)
            (by rw [← hx]; exact (inClip_true E).mpr v.property)).1]
  refine ⟨x, ⟨?_, ?_⟩, chosenIndex w, ?_⟩
  · simpa using hs 0
  · intro n
    simpa using hs (n + 1)
  · rw [hx]
    exact (headChecks h 0).2.2.2

private def extendMap (b x : L) (f : Icc x b → L) (u : ℕ) : ℕ :=
  if h : inClip P (encode E b) (encode E x) u = true then
    encode E (f (pointIn E b x u h))
  else 0

private theorem pointIn_encode (b x : L) (u : Icc x b) :
    pointIn E b x (encode E u.val) ((inClip_true E).mpr u.property) = u := by
  apply Subtype.ext
  apply encode_injective E
  exact encode_pointIn E _

private theorem extendMap_encode (b x : L) (f : Icc x b → L) (u : Icc x b) :
    extendMap E b x f (encode E u.val) = encode E (f u) := by
  rw [extendMap, dite_eq_left ((inClip_true E).mpr u.property), pointIn_encode]

private theorem boolEq_of_iff (p q : Bool) (h : p = true ↔ q = true) : p = q := by
  cases p <;> cases q <;> simp_all

private theorem middle_witness (b x c : L)
    (F : ((· < ·) : Icc x b → Icc x b → Prop) ≃r ((· < ·) : Icc c b → Icc c b → Prop)) :
    ∃ f g : ℕ → ℕ,
      (∀ u, inClip P (encode E b) (encode E x) u = true →
        inClip P (encode E b) (encode E c) (f u) = true ∧ g (f u) = u) ∧
      (∀ u, inClip P (encode E b) (encode E c) u = true →
        inClip P (encode E b) (encode E x) (g u) = true ∧ f (g u) = u) ∧
      (∀ u v, inClip P (encode E b) (encode E x) u = true →
        inClip P (encode E b) (encode E x) v = true →
        P.before (f u) (f v) = P.before u v) := by
  let f := extendMap E b x (fun u => (F u).val)
  let g := extendMap E b c (fun v => (F.symm v).val)
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro u hu
    rw [show f u = encode E (F (pointIn E b x u hu)).val from dite_eq_left hu]
    refine ⟨(inClip_true E).mpr (F _).property, ?_⟩
    rw [show g (encode E (F (pointIn E b x u hu)).val) =
      encode E (F.symm (F (pointIn E b x u hu))).val from extendMap_encode E _ _ _ _,
      F.symm_apply_apply, encode_pointIn]
  · intro u hu
    rw [show g u = encode E (F.symm (pointIn E b c u hu)).val from dite_eq_left hu]
    refine ⟨(inClip_true E).mpr (F.symm _).property, ?_⟩
    rw [show f (encode E (F.symm (pointIn E b c u hu)).val) =
      encode E (F (F.symm (pointIn E b c u hu))).val from extendMap_encode E _ _ _ _,
      F.apply_symm_apply, encode_pointIn]
  · intro u v hu hv
    rw [show f u = encode E (F (pointIn E b x u hu)).val from dite_eq_left hu,
      show f v = encode E (F (pointIn E b x v hv)).val from dite_eq_left hv]
    apply boolEq_of_iff
    nth_rw 2 [← encode_pointIn E hu]
    nth_rw 2 [← encode_pointIn E hv]
    rw [cmp E, cmp E]
    exact F.map_rel_iff

private theorem descent_witness (b c : L) (hw : ¬ (Icc c b).IsWF) :
    ∃ d : ℕ → ℕ, ∀ u, inClip P (encode E b) (encode E c) (d u) = true ∧
      P.before (d (u+1)) (d u) = true := by
  classical
  change ¬ WellFounded ((· < ·) : Icc c b → Icc c b → Prop) at hw
  rw [wellFounded_iff_isEmpty_descending_chain, ← not_nonempty_iff] at hw
  obtain ⟨d⟩ := not_not.mp hw
  exact ⟨fun i => encode E (d.val i).val,
    fun u => ⟨(inClip_true E).mpr (d.val u).property, (cmp E).mpr (d.property u)⟩⟩

private theorem strict_witness (b x c : L) (hs : StrictCompare x c b) :
    ∃ (z : ℕ) (k : ℕ → ℕ), inClip P (encode E b) (encode E c) z = true ∧
      (∀ u, inClip P (encode E b) (encode E x) u = true →
        inClip P (encode E b) (encode E c) (k u) = true ∧ P.before (k u) z = true) ∧
      (∀ u v, inClip P (encode E b) (encode E x) u = true →
        inClip P (encode E b) (encode E x) v = true →
        P.before (k u) (k v) = P.before u v ∧ (k u = k v → u = v)) := by
  obtain ⟨z, ⟨F⟩⟩ := hs
  let k := extendMap E b x (fun u => (F u).val.val)
  refine ⟨encode E z.val, k, (inClip_true E).mpr z.property, ?_, ?_⟩
  · intro u hu
    rw [show k u = encode E (F (pointIn E b x u hu)).val.val from dite_eq_left hu]
    exact ⟨(inClip_true E).mpr (F _).val.property, (cmp E).mpr (F _).property⟩
  · intro u v hu hv
    have hku : k u = encode E (F (pointIn E b x u hu)).val.val := dite_eq_left hu
    have hkv : k v = encode E (F (pointIn E b x v hv)).val.val := dite_eq_left hv
    refine ⟨?_, ?_⟩
    · rw [hku, hkv]
      apply boolEq_of_iff
      nth_rw 2 [← encode_pointIn E hu]
      nth_rw 2 [← encode_pointIn E hv]
      rw [cmp E, cmp E]
      exact F.map_rel_iff
    · rw [hku, hkv]
      intro hh
      have heq : pointIn E b x u hu = pointIn E b x v hv :=
        F.injective (Subtype.ext (Subtype.ext (encode_injective E hh)))
      simpa only [encode_pointIn] using congrArg (fun p : Icc x b => encode E p.val) heq

private structure LocalData where
  f : ℕ → ℕ := fun _ => 0
  g : ℕ → ℕ := fun _ => 0
  side : ℕ := 0
  d : ℕ → ℕ := fun _ => 0
  z : ℕ := 0
  k : ℕ → ℕ := fun _ => 0

private def localCheck (P : OrderCode) (b x a c : ℕ) (D : LocalData)
    (u v : ℕ) : Bool :=
  let A := inClip P b x
  let B := inClip P b c
  if P.accepts c && !P.before c x && P.before c a then
    (!A u || (B (D.f u) && (D.g (D.f u) == u))) &&
    (!B u || (A (D.g u) && (D.f (D.g u) == u))) &&
    (!(A u && A v) || (P.before (D.f u) (D.f v) == P.before u v))
  else if P.accepts c && P.before c x then
    if D.side == 0 then B (D.d u) && B (D.d (u + 1)) && P.before (D.d (u + 1)) (D.d u)
    else
      B D.z &&
      (!A u || (B (D.k u) && P.before (D.k u) D.z)) &&
      (!(A u && A v) ||
        ((P.before (D.k u) (D.k v) == P.before u v) && (!(D.k u == D.k v) || (u == v))))
  else true

private theorem local_witness (b x a : L) (hs : Step a b x) (c : ℕ) :
    ∃ D : LocalData, ∀ u v, localCheck P (encode E b) (encode E x) (encode E a) c D u v = true := by
  let A := inClip P (encode E b) (encode E x)
  let B := inClip P (encode E b) c
  let mid := P.accepts c && !P.before c (encode E x) && P.before c (encode E a)
  let left := P.accepts c && P.before c (encode E x)
  by_cases hm : mid = true
  · obtain ⟨⟨hca, hcx⟩, hclt⟩ := (Bool.and_eq_true _ _).mp hm
      |>.imp (Bool.and_eq_true _ _).mp id
    let y := decode E c hca
    have hy : encode E y = c := encode_decode E _ _
    have hxy : x ≤ y := by
      apply le_of_not_gt
      intro h
      have hb := (cmp E).mpr h
      rw [hy] at hb
      simp [hb] at hcx
    have hya : y < a := (cmp E).mp (by rwa [hy])
    obtain ⟨F⟩ := hs.2.1 y hxy hya
    obtain ⟨f, g, hf, hg, hmap⟩ := middle_witness E b x y F
    rw [hy] at hf hg
    refine ⟨{f := f, g := g}, ?_⟩
    intro u v
    have h₁ : (!A u || (B (f u) && (g (f u) == u))) = true := by
      by_cases hh : A u = true
      · obtain ⟨hB, hG⟩ := hf u hh
        change B (f u) = true at hB
        simp [hh, hB, hG]
      · simp [Bool.eq_false_iff.mpr hh]
    have h₂ : (!B u || (A (g u) && (f (g u) == u))) = true := by
      by_cases hh : B u = true
      · obtain ⟨hA, hF⟩ := hg u hh
        change A (g u) = true at hA
        simp [hh, hA, hF]
      · simp [Bool.eq_false_iff.mpr hh]
    have h₃ : (!(A u && A v) || (P.before (f u) (f v) == P.before u v)) = true := by
      by_cases hu : A u = true
      · by_cases hv : A v = true
        · simp [hu, hv, hmap u v hu hv]
        · simp [Bool.eq_false_iff.mpr hv]
      · simp [Bool.eq_false_iff.mpr hu]
    change (if mid then _ else _) = true
    rw [ite_eq_left hm]
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h₁, h₂⟩, h₃⟩
  · by_cases hl : left = true
    · obtain ⟨hc, hcx⟩ := (Bool.and_eq_true _ _).mp hl
      let y := decode E c hc
      have hy : encode E y = c := encode_decode E _ _
      have hyx : y < x := (cmp E).mp (by rwa [hy])
      rcases hs.2.2 y hyx with hdf | hef
      · obtain ⟨d, hd⟩ := descent_witness E b y hdf
        rw [hy] at hd
        refine ⟨{d := d}, fun u v => ?_⟩
        change (if mid then _ else if left then _ else _) = true
        rw [ite_eq_right hm, ite_eq_left hl]
        change (B (d u) && B (d (u + 1)) && P.before (d (u + 1)) (d u)) = true
        have h₁ : B (d u) = true := (hd u).1
        have h₂ : B (d (u + 1)) = true := (hd (u + 1)).1
        simp only [h₁, h₂, (hd u).2, Bool.and_self]
      · obtain ⟨z, k, hz, hk, hmap⟩ := strict_witness E b x y hef
        rw [hy] at hz hk
        refine ⟨{side := 1, z := z, k := k}, fun u v => ?_⟩
        have h₁ : (!A u || (B (k u) && P.before (k u) z)) = true := by
          by_cases hh : A u = true
          · obtain ⟨hB, hZ⟩ := hk u hh
            change B (k u) = true at hB
            simp [hh, hB, hZ]
          · simp [Bool.eq_false_iff.mpr hh]
        have h₂ : (!(A u && A v) ||
            ((P.before (k u) (k v) == P.before u v) && (!(k u == k v) || (u == v)))) = true := by
          by_cases hu : A u = true
          · by_cases hv : A v = true
            · obtain ⟨hP, hI⟩ := hmap u v hu hv
              rw [hu, hv, hP]
              by_cases he : k u = k v
              · rw [hI he]; simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.or_true]
              · simp [he]
            · simp [Bool.eq_false_iff.mpr hv]
          · simp [Bool.eq_false_iff.mpr hu]
        change (if mid then _ else if left then _ else _) = true
        rw [ite_eq_right hm, ite_eq_left hl]
        change (B z && (!A u || (B (k u) && P.before (k u) z)) &&
          (!(A u && A v) || ((P.before (k u) (k v) == P.before u v) &&
          (!(k u == k v) || (u == v))))) = true
        have hz' : B z = true := hz
        simp only [hz', h₁, h₂, Bool.and_self]
    · refine ⟨{}, fun u v => ?_⟩
      change (if mid then _ else if left then _ else _) = true
      rw [ite_eq_right hm, ite_eq_right hl]

@[irreducible] private def oracleOfLocal (x : ℕ → ℕ) (j : ℕ) (D : ℕ → ℕ → LocalData) (t : ℕ) : ℕ :=
  let (tag, rest) := Nat.unpair t
  let (i, rest) := Nat.unpair rest
  let (c, u) := Nat.unpair rest
  match tag with
  | 0 => x i
  | 1 => j
  | 2 => (D i c).f u
  | 3 => (D i c).g u
  | 4 => (D i c).side
  | 5 => (D i c).d u
  | 6 => (D i c).z
  | _ => (D i c).k u

/-- Conversely, every selected chain point has a valid tape in the exact
computable-prefix presentation. Function witnesses are paired by track and indices. -/
theorem all_checks_of_selectedChain (b : L) (x : ℕ → L)
    (hx : SelectedChain b x) (j : ℕ) :
    ∃ w, ∀ i c u v, totalCheck P (encode E b) (encode E (x j)) w i c u v = true := by
  let prev (i : ℕ) := if i = 0 then b else x (i - 1)
  have hs (i : ℕ) : Step (prev i) b (x i) := by
    cases i with
    | zero => exact hx.1
    | succ i => exact hx.2 i
  choose D hD using fun i c => local_witness E b (x i) (prev i) (hs i) c
  let w := oracleOfLocal (fun i => encode E (x i)) j D
  have hw (tag i c u : ℕ) : w (Nat.pair tag (Nat.pair i (Nat.pair c u))) =
      match tag with
      | 0 => encode E (x i)
      | 1 => j
      | 2 => (D i c).f u
      | 3 => (D i c).g u
      | 4 => (D i c).side
      | 5 => (D i c).d u
      | 6 => (D i c).z
      | _ => (D i c).k u := by
    rw [show w = oracleOfLocal (fun i => encode E (x i)) j D from rfl, oracleOfLocal]
    simp only [Nat.unpair_pair]
  have hw0 (i) : chain w i = encode E (x i) := by
    exact hw 0 i 0 0
  have hw1 : chosenIndex w = j := by
    exact hw 1 0 0 0
  have hw2 (i c u) : forward w i c u = (D i c).f u := by
    exact hw 2 i c u
  have hw3 (i c u) : backward w i c u = (D i c).g u := by
    exact hw 3 i c u
  have hw4 (i c) : choice w i c = (D i c).side := by
    exact hw 4 i c 0
  have hw5 (i c u) : descending w i c u = (D i c).d u := by
    exact hw 5 i c u
  have hw6 (i c) : target w i c = (D i c).z := by
    exact hw 6 i c 0
  have hw7 (i c u) : strictForward w i c u = (D i c).k u := by
    exact hw 7 i c u
  refine ⟨w, fun i c u v => ?_⟩
  have hprev : (if i = 0 then encode E b else encode E (x (i - 1))) = encode E (prev i) := by
    by_cases hi : i = 0 <;> simp [hi, prev]
  simp only [totalCheck, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hprev, beq_self_eq_true,
    encode_accepts, (cmp E).mpr (hs i).1, Bool.and_self]
  exact hD i c u v

theorem verify_iff_selected_endpoint (b : L) (e : ℕ) :
    (∃ w, ∀ n, verify P (encode E b) e (AFAnalyticPrefix.initial w n) = true) ↔
      ∃ x : ℕ → L, SelectedChain b x ∧ ∃ i, encode E (x i) = e := by
  constructor
  · rintro ⟨w, hw⟩
    exact selectedChain_of_all_checks E b e w ((branch_iff_all_checks P _ _ w).mp hw)
  · rintro ⟨x, hx, i, rfl⟩
    obtain ⟨w, hw⟩ := all_checks_of_selectedChain E b x hx i
    exact ⟨w, (branch_iff_all_checks P _ _ w).mpr hw⟩

#print axioms verify_iff_selected_endpoint
#print axioms selectedChain_of_all_checks

end AFHarrisonPlateauWitness
