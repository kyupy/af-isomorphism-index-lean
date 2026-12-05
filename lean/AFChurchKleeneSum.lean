import AFChurchKleene
import HarrisonOrderAssembly
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Primitive computable tagged sums for the Church–Kleene add-closure guard. -/
namespace AFChurchKleeneSum

open AFChurchKleene AFReserveJumpHierarchy

/-- Even natural names come from the left summand; odd names come from the right. -/
def sumCode (P Q : OrderCode) : OrderCode where
  accepts n := if n.bodd then Q.accepts n.div2 else P.accepts n.div2
  before m n :=
    if m.bodd then
      if n.bodd then Q.before m.div2 n.div2 else false
    else
      if n.bodd then true else P.before m.div2 n.div2

theorem accepts_computable (P Q : ComputableWellOrder) :
    Computable (sumCode P.code Q.code).accepts := by
  simpa [sumCode, Bool.cond_eq_ite] using
    (Computable.cond Computable.nat_bodd (Q.accepts_computable.comp Computable.nat_div2)
      (P.accepts_computable.comp Computable.nat_div2))

theorem before_computable (P Q : ComputableWellOrder) :
    Computable₂ (sumCode P.code Q.code).before := by
  change Computable (fun p : ℕ × ℕ => (sumCode P.code Q.code).before p.1 p.2)
  let h₁ := Computable.nat_bodd.comp (@Computable.fst ℕ ℕ _ _)
  let h₂ := Computable.nat_bodd.comp (@Computable.snd ℕ ℕ _ _)
  let d₁ := Computable.nat_div2.comp (@Computable.fst ℕ ℕ _ _)
  let d₂ := Computable.nat_div2.comp (@Computable.snd ℕ ℕ _ _)
  simpa [sumCode, Bool.cond_eq_ite, h₁, h₂, d₁, d₂] using
    (Computable.cond h₁ (Computable.cond h₂ (Q.before_computable.comp d₁ d₂) (Computable.const false))
      (Computable.cond h₂ (Computable.const true) (P.before_computable.comp d₁ d₂)))

private def inlName (P Q : OrderCode) (a : Point P) : Point (sumCode P Q) :=
  ⟨Nat.bit false a.1, by simpa [sumCode, Nat.bodd_bit, Nat.div2_bit] using a.2⟩

private def inrName (P Q : OrderCode) (b : Point Q) : Point (sumCode P Q) :=
  ⟨Nat.bit true b.1, by simpa [sumCode, Nat.bodd_bit, Nat.div2_bit] using b.2⟩

private def pointEquiv (P Q : OrderCode) : Point P ⊕ Point Q ≃ Point (sumCode P Q) where
  toFun := Sum.elim (inlName P Q) (inrName P Q)
  invFun c :=
    if h : c.1.bodd = true then Sum.inr ⟨c.1.div2, by simpa [sumCode, h] using c.2⟩
    else Sum.inl ⟨c.1.div2, by simpa [sumCode, h] using c.2⟩
  left_inv := by
    intro c
    cases c <;> simp [inlName, inrName]
  right_inv c := by
    apply Subtype.ext
    by_cases h : c.1.bodd = true
    · simpa [h, inrName] using (Nat.bit_bodd_div2 c.1)
    · have h₀ : c.1.bodd = false := Bool.eq_false_of_not_eq_true h
      simpa [h, h₀, inlName] using (Nat.bit_bodd_div2 c.1)


/-- Correct comparison on the parity-tagged accepted names. -/
def pointSumRawIso (P Q : OrderCode) :
    Sum.Lex (PointLT P) (PointLT Q) ≃r PointLT (sumCode P Q) where
  toEquiv := pointEquiv P Q
  map_rel_iff' := by
    intro a b
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        change (sumCode P Q).Rel (Nat.bit false x.1) (Nat.bit false y.1) ↔ _
        constructor
        · intro h
          exact Sum.Lex.inl (by simpa [sumCode, OrderCode.Rel, PointLT] using h)
        · intro h
          cases h with
          | inl h => simpa [sumCode, OrderCode.Rel, PointLT] using h
      | inr y =>
        change (sumCode P Q).Rel (Nat.bit false x.1) (Nat.bit true y.1) ↔ _
        have h := Sum.Lex.sep (r := PointLT P) (s := PointLT Q) x y
        simp [sumCode, OrderCode.Rel, x.2, y.2, h]
    | inr x =>
      cases b with
      | inl y =>
        change (sumCode P Q).Rel (Nat.bit true x.1) (Nat.bit false y.1) ↔ _
        have h : ¬ Sum.Lex (PointLT P) (PointLT Q) (Sum.inr x) (Sum.inl y) := by
          intro h
          cases h
        simp [sumCode, OrderCode.Rel, h]
      | inr y =>
        change (sumCode P Q).Rel (Nat.bit true x.1) (Nat.bit true y.1) ↔ _
        constructor
        · intro h
          exact Sum.Lex.inr (by simpa [sumCode, OrderCode.Rel, PointLT] using h)
        · intro h
          cases h with
          | inr h => simpa [sumCode, OrderCode.Rel, PointLT] using h

private def rawSumCongr {A B C D : Type*} {r : A → A → Prop} {s : B → B → Prop}
    {t : C → C → Prop} {u : D → D → Prop} (e : r ≃r t) (f : s ≃r u) :
    Sum.Lex r s ≃r Sum.Lex t u where
  toEquiv := e.toEquiv.sumCongr f.toEquiv
  map_rel_iff' := by
    intro a b
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        constructor
        · rintro (_ | _ | _)
          exact Sum.Lex.inl (e.map_rel_iff.mp ‹_›)
        · rintro (_ | _ | _)
          exact Sum.Lex.inl (e.map_rel_iff.mpr ‹_›)
      | inr y => exact ⟨fun _ => Sum.Lex.sep _ _, fun _ => Sum.Lex.sep _ _⟩
    | inr x =>
      cases b with
      | inl y => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
      | inr y =>
        constructor
        · rintro (_ | _ | _)
          exact Sum.Lex.inr (f.map_rel_iff.mp ‹_›)
        · rintro (_ | _ | _)
          exact Sum.Lex.inr (f.map_rel_iff.mpr ‹_›)

private noncomputable def pointOrdinalIso (P : ComputableWellOrder) :
    PointLT P.code ≃r ((· < ·) : (orderType P).ToType → _ → Prop) :=
  (Ordinal.type_eq.mp (Ordinal.type_toType (orderType P)).symm).some

/-- Canonical ordinal witnesses give an order model for the tagged raw code. -/
noncomputable def pointSumIso (P Q : ComputableWellOrder) :
    ((· < ·) : ((orderType P).ToType ⊕ₗ (orderType Q).ToType) → _ → Prop) ≃r
      PointLT (sumCode P.code Q.code) :=
  (⟨ofLex, Iff.rfl⟩ : _ ≃r Sum.Lex ((· < ·) : (orderType P).ToType → _ → Prop)
    ((· < ·) : (orderType Q).ToType → _ → Prop)).trans
      ((rawSumCongr (pointOrdinalIso P).symm (pointOrdinalIso Q).symm).trans
        (pointSumRawIso P.code Q.code))

/-- Assemble the actual two computable Boolean tests, not merely an ordinal-sum existence witness. -/
noncomputable def sumWellOrder (P Q : ComputableWellOrder) : ComputableWellOrder := by
  let e := pointSumIso P Q
  have hs : (sumCode P.code Q.code).StrictLinear := by
    refine ⟨?_, ?_, ?_⟩
    · intro a haa
      exact lt_irrefl (e.symm ⟨a, haa.1⟩) (e.symm.map_rel_iff.mpr haa)
    · intro a b c hab hbc
      have hab' : e.symm ⟨a, hab.1⟩ < e.symm ⟨b, hab.2.1⟩ := e.symm.map_rel_iff.mpr hab
      have hbc' : e.symm ⟨b, hab.2.1⟩ < e.symm ⟨c, hbc.2.1⟩ := e.symm.map_rel_iff.mpr hbc
      exact e.symm.map_rel_iff.mp (hab'.trans hbc')
    · intro a b ha hb hne
      rcases lt_trichotomy (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb⟩) with h | h | h
      · exact Or.inl (e.symm.map_rel_iff.mp h)
      · exact (hne (congrArg Subtype.val (e.symm.injective h))).elim
      · exact Or.inr (e.symm.map_rel_iff.mp h)
  have hsource : WellFounded ((· < ·) : ((orderType P).ToType ⊕ₗ (orderType Q).ToType) → _ → Prop) :=
    AFPrimeObstruction.HarrisonOrderAssembly.wfSumLex wellFounded_lt wellFounded_lt
  let D : Set ℕ := {a | (sumCode P.code Q.code).accepts a = true}
  let raw : ℕ → ℕ → Prop := fun a b => (sumCode P.code Q.code).before a b = true
  have hD : D.WellFoundedOn raw := (hsource.onFun (f := e.symm)).mono fun a b h =>
    e.symm.map_rel_iff.mpr ⟨a.property,b.property,h⟩
  have hw : WellFounded (sumCode P.code Q.code).Rel :=
    (Set.wellFoundedOn_iff.mp hD).mono fun _ _ h => ⟨h.2.2,h.1,h.2.1⟩
  exact ⟨sumCode P.code Q.code, accepts_computable P Q, before_computable P Q, hs, hw⟩

theorem sum_orderType (P Q : ComputableWellOrder) :
    orderType (sumWellOrder P Q) = orderType P + orderType Q := by
  let : IsWellOrder (Point (sumCode P.code Q.code)) (PointLT (sumCode P.code Q.code)) :=
    pointIsWellOrder (sumWellOrder P Q)
  let : WellFoundedLT ((orderType P).ToType ⊕ₗ (orderType Q).ToType) :=
    AFPrimeObstruction.HarrisonOrderAssembly.wfSumLex wellFounded_lt wellFounded_lt
  calc
    orderType (sumWellOrder P Q) =
        Ordinal.type ((· < ·) : ((orderType P).ToType ⊕ₗ (orderType Q).ToType) → _ → Prop) :=
      (pointSumIso P Q).ordinalType_congr.symm
    _ = orderType P + orderType Q := by
      rw [Ordinal.type_lt_sum_lex, Ordinal.type_toType, Ordinal.type_toType]

theorem add_lt_omegaCK {α β : Ordinal.{0}} (ha : α < omegaCK) (hb : β < omegaCK) :
    α + β < omegaCK := by
  obtain ⟨P, hP⟩ := (lt_omegaCK_iff α).mp ha
  obtain ⟨Q, hQ⟩ := (lt_omegaCK_iff β).mp hb
  exact (lt_omegaCK_iff (α + β)).mpr ⟨sumWellOrder P Q, by rw [sum_orderType, hP, hQ]⟩

end AFChurchKleeneSum

#print axioms AFChurchKleeneSum.add_lt_omegaCK
