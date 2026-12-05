import HarrisonReference
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Countable
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

namespace AFPrimeObstruction
namespace HarrisonOrderAssembly

open scoped Ordinal
noncomputable section

private theorem fibre_apply_eq {L Q C : Type*} [LinearOrder L] [LinearOrder C]
    (p : L → Q) (f : ∀ q, {x : L // p x = q} ≃o C)
    {q r : Q} (h : q = r) (x : L) (hx : p x = q) :
    f q ⟨x, hx⟩ = f r ⟨x, hx.trans h⟩ := by
  subst r
  rfl

/-- A monotone quotient with uniform fibres is its lexicographic sum. -/
def uniformLex {L Q C : Type*} [LinearOrder L] [LinearOrder Q] [LinearOrder C]
    (p : L → Q) (hp : Monotone p)
    (f : ∀ q, {x : L // p x = q} ≃o C) : L ≃o Q ×ₗ C := by
  let forward (x : L) : Q ×ₗ C := toLex (p x, f (p x) ⟨x, rfl⟩)
  let backward (y : Q ×ₗ C) : L := ((f (ofLex y).1).symm (ofLex y).2).1
  have left : Function.LeftInverse backward forward := by
    intro x
    change ((f (p x)).symm (f (p x) ⟨x, rfl⟩)).1 = x
    rw [(f (p x)).symm_apply_apply]
  have right : Function.RightInverse backward forward := by
    intro y
    obtain ⟨q, c, rfl⟩ : ∃ (q : Q) (c : C), toLex (q, c) = y :=
      ⟨(ofLex y).1, (ofLex y).2, by simp⟩
    let x : {x : L // p x = q} := (f q).symm c
    change toLex (p x.1, f (p x.1) ⟨x.1, rfl⟩) = toLex (q, c)
    apply toLex.injective
    apply Prod.ext
    · exact x.2
    · exact (fibre_apply_eq p f x.2 x.1 rfl).trans ((f q).apply_symm_apply c)
  have hmono : StrictMono forward := by
    intro x y h
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases lt_or_eq_of_le (hp h.le) with h' | h'
    · exact Or.inl h'
    · apply Or.inr
      refine ⟨h', ?_⟩
      have hlt : f (p x) ⟨x, rfl⟩ < f (p x) ⟨y, h'.symm⟩ :=
        (f (p x)).strictMono h
      exact hlt.trans_le (fibre_apply_eq p f h' y h'.symm).le
  exact ⟨{ toFun := forward, invFun := backward, left_inv := left, right_inv := right },
    hmono.le_iff_le⟩

private def isoFromStrictMono {A B : Type*} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictMono g) (hs : Function.Surjective g) : A ≃o B :=
  ⟨Equiv.ofBijective g ⟨hg.injective, hs⟩, hg.le_iff_le⟩

/-- Lexicographic product respects order isomorphisms on both factors. -/
def lexProductCongr {A B C D : Type*} [LinearOrder A] [LinearOrder B]
    [LinearOrder C] [LinearOrder D] (e : A ≃o C) (f : B ≃o D) :
    A ×ₗ B ≃o C ×ₗ D := by
  refine ⟨ofLex.trans ((e.toEquiv.prodCongr f.toEquiv).trans toLex), ?_⟩
  intro u v
  obtain ⟨u, rfl⟩ := toLex.surjective u
  obtain ⟨v, rfl⟩ := toLex.surjective v
  change toLex (e u.1, f u.2) ≤ toLex (e v.1, f v.2) ↔ toLex u ≤ toLex v
  simp [Prod.Lex.toLex_le_toLex]

/-- A lower piece followed by an upper piece, with both carrying the inherited order. -/
def splitOrder {L : Type*} [LinearOrder L] (A B : L → Prop)
    (cover : ∀ x, A x ∨ B x) (cross : ∀ x y, A x → B y → x < y) :
    ({x : L // A x} ⊕ₗ {x : L // B x}) ≃o L := by
  let g (s : {x : L // A x} ⊕ₗ {x : L // B x}) : L :=
    Sum.elim Subtype.val Subtype.val (ofLex s)
  refine isoFromStrictMono g ?_ ?_
  · intro u v h
    obtain ⟨u, rfl⟩ := toLex.surjective u
    obtain ⟨v, rfl⟩ := toLex.surjective v
    cases u with
    | inl x =>
      cases v with
      | inl y => exact (Sum.Lex.inl_lt_inl_iff (α := {x : L // A x}) (β := {x : L // B x})).mp h
      | inr y => exact cross x.1 y.1 x.2 y.2
    | inr x =>
      cases v with
      | inl y => exact (not_lt_of_gt (Sum.Lex.inl_lt_inr y x) h).elim
      | inr y => exact (Sum.Lex.inr_lt_inr_iff (α := {x : L // A x}) (β := {x : L // B x})).mp h
  · intro x
    rcases cover x with h | h
    · exact ⟨toLex (Sum.inl ⟨x, h⟩), rfl⟩
    · exact ⟨toLex (Sum.inr ⟨x, h⟩), rfl⟩

/-- A least element followed by the strictly higher part. -/
def splitLeast {Q : Type*} [LinearOrder Q] (q₀ : Q) (h₀ : ∀ q, q₀ ≤ q) :
    (PUnit.{1} ⊕ₗ {q : Q // q₀ < q}) ≃o Q := by
  let e : PUnit.{1} ≃o {q : Q // q = q₀} := by
    refine isoFromStrictMono (fun _ => ⟨q₀, rfl⟩) ?_ ?_
    · intro u v h
      exact (not_lt_of_ge (show v ≤ u from trivial) h).elim
    · intro q
      exact ⟨PUnit.unit, Subtype.ext q.2.symm⟩
  exact (OrderIso.sumLexCongr e (OrderIso.refl _)).trans
    (splitOrder (fun q => q = q₀) (fun q => q₀ < q)
      (fun q => (lt_or_eq_of_le (h₀ q)).elim Or.inr fun h => Or.inl h.symm)
      (fun x y hx hy => hx.symm ▸ hy))

/-- The inherited fibre after restricting the quotient to points below a terminal class. -/
def lowerFibre {L Q : Type*} [LinearOrder L] [LinearOrder Q]
    (p : L → Q) (t : Q) (q : {z : Q // z < t}) :
    {x : {y : L // p y < t} // (⟨p x.1, x.2⟩ : {z : Q // z < t}) = q} ≃o
      {x : L // p x = q.1} where
  toFun x := ⟨x.1.1, congrArg Subtype.val x.2⟩
  invFun x := ⟨⟨x.1, x.2.symm ▸ q.2⟩, Subtype.ext x.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Final assembly without a terminal class. -/
def assembleNoTerminal {L Q : Type*} [LinearOrder L] [LinearOrder Q]
    {κ : Ordinal.{0}} (p : L → Q) (hp : Monotone p)
    (base : Q ≃o (PUnit.{1} ⊕ₗ ℚ))
    (f : ∀ q, {x : L // p x = q} ≃o κ.ToType) :
    L ≃o HarrisonReference.OrderModel κ :=
  (uniformLex p hp f).trans (lexProductCongr base (OrderIso.refl _))

/-- Final assembly with a terminal class. The upstream shortness proof supplies `γ < κ`;
the proof of this order isomorphism does not require that inequality. -/
def assembleTerminal {L Q : Type*} [LinearOrder L] [LinearOrder Q]
    {κ γ : Ordinal.{0}} (p : L → Q) (hp : Monotone p)
    (t : Q) (ht : ∀ q, q ≤ t) (base : {q : Q // q < t} ≃o (PUnit.{1} ⊕ₗ ℚ))
    (f : ∀ q, q < t → {x : L // p x = q} ≃o κ.ToType)
    (tail : {x : L // p x = t} ≃o γ.ToType) :
    L ≃o (HarrisonReference.OrderModel κ ⊕ₗ γ.ToType) := by
  let p' (x : {x : L // p x < t}) : {q : Q // q < t} := ⟨p x.1, x.2⟩
  have hp' : Monotone p' := fun _ _ h => hp h
  let body := assembleNoTerminal p' hp' base
    (fun q => (lowerFibre p t q).trans (f q.1 q.2))
  let spl := splitOrder (fun x : L => p x < t) (fun x : L => p x = t)
    (fun x => lt_or_eq_of_le (ht (p x)))
    (fun x y hxy hy => lt_of_not_ge (fun h => not_le_of_gt (hy.symm ▸ hxy) (hp h)))
  exact spl.symm.trans (OrderIso.sumLexCongr body tail)

/-- Two well-orders concatenate to a well-order. -/
theorem wfSumLex {A B : Type*} [LinearOrder A] [LinearOrder B]
    (wa : WellFounded ((· < ·) : A → A → Prop)) (wb : WellFounded ((· < ·) : B → B → Prop)) :
    WellFounded ((· < ·) : (A ⊕ₗ B) → (A ⊕ₗ B) → Prop) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hS
  let left : Set A := {a | toLex (Sum.inl a : A ⊕ B) ∈ S}
  let right : Set B := {b | toLex (Sum.inr b : A ⊕ B) ∈ S}
  by_cases hl : left.Nonempty
  · obtain ⟨m, hm, hmin⟩ := wa.has_min left hl
    refine ⟨toLex (Sum.inl m), hm, ?_⟩
    rintro x hx hxm
    obtain ⟨x, rfl⟩ := toLex.surjective x
    cases x with
    | inl a => exact hmin a hx (Sum.Lex.inl_lt_inl_iff.mp hxm)
    | inr b => exact (not_lt_of_gt (Sum.Lex.inl_lt_inr m b)) hxm
  · have hr : right.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      obtain ⟨x, rfl⟩ := toLex.surjective x
      cases x with
      | inl a => exact (hl ⟨a, hx⟩).elim
      | inr b => exact ⟨b, hx⟩
    obtain ⟨m, hm, hmin⟩ := wb.has_min right hr
    refine ⟨toLex (Sum.inr m), hm, ?_⟩
    rintro x hx hxm
    obtain ⟨x, rfl⟩ := toLex.surjective x
    cases x with
    | inl a => exact hl ⟨a, hx⟩
    | inr b => exact hmin b hx (Sum.Lex.inr_lt_inr_iff.mp hxm)

/-- If an adjacent quotient pair existed, its two fibre pieces would form
a well-founded closed interval, violating the quotient's interval criterion. -/
theorem quotientDense {L Q : Type*} [LinearOrder L] [LinearOrder Q]
    (p : L → Q) (hp : Monotone p) (hsurj : Function.Surjective p)
    (wf : ∀ q, WellFounded ((· < ·) : {x : L // p x = q} → _ → Prop))
    (collapse : ∀ {x y : L}, x ≤ y →
      WellFounded ((· < ·) : Set.Icc x y → Set.Icc x y → Prop) → p x = p y) :
    DenselyOrdered Q := by
  refine ⟨?_⟩
  intro q r hqr
  by_contra h
  obtain ⟨x, hx⟩ := hsurj q
  obtain ⟨y, hy⟩ := hsurj r
  have hxy : x < y := lt_of_not_ge (fun hle => (not_le_of_gt hqr) (by simpa [hx, hy] using hp hle))
  let I := Set.Icc x y
  let A := fun z : I => p z.1 = q
  let B := fun z : I => p z.1 = r
  have cover (z : I) : A z ∨ B z := by
    have hq : q ≤ p z.1 := hx ▸ hp z.2.1
    have hr : p z.1 ≤ r := hy ▸ hp z.2.2
    rcases lt_or_eq_of_le hq with hq' | hq'
    · rcases lt_or_eq_of_le hr with hr' | hr'
      · exact (h ⟨p z.1, hq', hr'⟩).elim
      · exact Or.inr hr'
    · exact Or.inl hq'.symm
  have cross (u v : I) (ha : A u) (hb : B v) : u < v := by
    change p u.1 = q at ha
    change p v.1 = r at hb
    exact lt_of_not_ge (fun hle => (not_le_of_gt hqr) (by simpa [ha, hb] using hp hle))
  let split := splitOrder A B cover cross
  have wa : WellFounded ((· < ·) : {z : I // A z} → _ → Prop) :=
    (wf q).onFun (f := fun z : {z : I // A z} => (⟨z.1.1, z.2⟩ : {z : L // p z = q}))
  have wb : WellFounded ((· < ·) : {z : I // B z} → _ → Prop) :=
    (wf r).onFun (f := fun z : {z : I // B z} => (⟨z.1.1, z.2⟩ : {z : L // p z = r}))
  have wi : WellFounded ((· < ·) : I → I → Prop) :=
    ((wfSumLex wa wb).onFun (f := split.symm)).mono (fun _ _ hlt => split.symm.strictMono hlt)
  exact hqr.ne (hx ▸ hy ▸ collapse hxy.le wi)

/-- A well-ordered fibre with the supplied ordinal type can provide the order isomorphism
consumed by the two assembly definitions. -/
theorem ordinalFibreIso {A : Type} [LinearOrder A] [WellFoundedLT A] {κ : Ordinal.{0}}
    (h : Ordinal.type ((· < ·) : A → A → Prop) = κ) : Nonempty (A ≃o κ.ToType) := by
  obtain ⟨e⟩ := Ordinal.type_eq.mp (h.trans (Ordinal.type_toType κ).symm)
  exact ⟨OrderIso.ofRelIsoLT e⟩

/-- A countable dense order with a least point and no last point has type `1+ℚ`. -/
def cantorBase {Q : Type*} [LinearOrder Q] [Countable Q] [DenselyOrdered Q] [NoMaxOrder Q]
    (q₀ : Q) (h₀ : ∀ q, q₀ ≤ q) : Q ≃o (PUnit.{1} ⊕ₗ ℚ) := by
  let I := {q : Q // q₀ < q}
  letI : Countable I := Subtype.val_injective.countable
  letI : Nonempty I := by
    obtain ⟨a, ha⟩ := exists_gt q₀
    exact ⟨⟨a, ha⟩⟩
  letI : DenselyOrdered I := ⟨fun a b hab => by
    obtain ⟨c, hac, hcb⟩ := exists_between (show a.1 < b.1 from hab)
    exact ⟨⟨c, a.2.trans hac⟩, hac, hcb⟩⟩
  letI : NoMinOrder I := ⟨fun a => by
    obtain ⟨c, h₁, h₂⟩ := exists_between a.2
    exact ⟨⟨c, h₁⟩, h₂⟩⟩
  letI : NoMaxOrder I := ⟨fun a => by
    obtain ⟨c, h⟩ := exists_gt a.1
    exact ⟨⟨c, a.2.trans h⟩, h⟩⟩
  exact (splitLeast q₀ h₀).symm.trans
    (OrderIso.sumLexCongr (OrderIso.refl _) (Order.iso_of_countable_dense I ℚ).some)

/-- Below a proper terminal class, the quotient has a least point and no last point. -/
def cantorBaseBelow {Q : Type*} [LinearOrder Q] [Countable Q] [DenselyOrdered Q]
    (q₀ t : Q) (h₀ : ∀ q, q₀ ≤ q) (h₀t : q₀ < t) :
    {q : Q // q < t} ≃o (PUnit.{1} ⊕ₗ ℚ) := by
  let I := {q : Q // q < t}
  letI : Countable I := Subtype.val_injective.countable
  letI : DenselyOrdered I := ⟨fun a b hab => by
    obtain ⟨c, hac, hcb⟩ := exists_between (show a.1 < b.1 from hab)
    exact ⟨⟨c, hcb.trans b.2⟩, hac, hcb⟩⟩
  letI : NoMaxOrder I := ⟨fun a => by
    obtain ⟨c, hac, hct⟩ := exists_between a.2
    exact ⟨⟨c, hct⟩, hac⟩⟩
  exact cantorBase (⟨q₀, h₀t⟩ : I) (fun q => h₀ q.1)

/-- Appending the zero ordinal changes no linear order. -/
def appendZero {A : Type*} [LinearOrder A] : A ≃o A ⊕ₗ (0 : Ordinal.{0}).ToType := by
  refine isoFromStrictMono (fun a => toLex (Sum.inl a)) ?_ ?_
  · intro a b h
    exact Sum.Lex.inl_lt_inl_iff.mpr h
  · intro z
    obtain ⟨z, rfl⟩ := toLex.surjective z
    cases z with
    | inl a => exact ⟨a, rfl⟩
    | inr b => exact ((not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ (Ordinal.ToType.toOrd b).1)) (Ordinal.ToType.toOrd b).2).elim

/-- One-sided Harrison shape from convex-class inputs. The collapse condition is the
forward direction “a well-founded closed interval lies in one class”; the fibre
well-foundedness, lengths, and least class are supplied separately. -/
theorem rawHarrisonShape {L Q : Type*} [LinearOrder L] [LinearOrder Q] [Countable L]
    {κ : Ordinal.{0}} (hκ : 0 < κ)
    (p : L → Q) (hp : Monotone p) (hs : Function.Surjective p)
    (wf : ∀ q, WellFounded ((· < ·) : {x : L // p x = q} → _ → Prop))
    (collapse : ∀ {x y : L}, x ≤ y →
      WellFounded ((· < ·) : Set.Icc x y → Set.Icc x y → Prop) → p x = p y)
    (q₀ : Q) (h₀ : ∀ q, q₀ ≤ q)
    (ill : ¬ WellFounded ((· < ·) : L → L → Prop))
    (nonterminal : ∀ q, (∃ r, q < r) → Nonempty ({x : L // p x = q} ≃o κ.ToType))
    (terminal : ∀ t, (∀ q, q ≤ t) →
      ∃ γ : Ordinal.{0}, γ < κ ∧ Nonempty ({x : L // p x = t} ≃o γ.ToType)) :
    ∃ γ : Ordinal.{0}, γ < κ ∧ Nonempty
      (L ≃o (HarrisonReference.OrderModel κ ⊕ₗ γ.ToType)) := by
  let : Countable Q := hs.countable
  let : DenselyOrdered Q := quotientDense p hp hs wf collapse
  have above : ∃ q, q₀ < q := by
    by_contra h
    have peq (x : L) : p x = q₀ :=
      ((lt_or_eq_of_le (h₀ (p x))).resolve_left (fun hh => h ⟨p x, hh⟩)).symm
    exact ill ((wf q₀).onFun (f := fun x : L => (⟨x, peq x⟩ : {z : L // p z = q₀})))
  by_cases hasLast : ∃ t : Q, ∀ q, q ≤ t
  · obtain ⟨t, ht⟩ := hasLast
    obtain ⟨q, hq⟩ := above
    obtain ⟨γ, hγκ, htail⟩ := terminal t ht
    exact ⟨γ, hγκ, ⟨assembleTerminal p hp t ht (cantorBaseBelow q₀ t h₀ (hq.trans_le (ht q)))
      (fun q' hq' => (nonterminal q' ⟨t, hq'⟩).some) htail.some⟩⟩
  · let : NoMaxOrder Q := ⟨fun q => by
      by_contra h
      exact hasLast ⟨q, fun r => le_of_not_gt (fun hr => h ⟨r, hr⟩)⟩⟩
    exact ⟨0, hκ, ⟨(assembleNoTerminal p hp (cantorBase q₀ h₀)
      (fun q => (nonterminal q (exists_gt q)).some)).trans appendZero⟩⟩

section ConvexQuotient
variable {L : Type*} [LinearOrder L] (s : Setoid L)

abbrev BlockFibre (q : Quotient s) := {x : L // Quotient.mk s x = q}


/-- The quotient fibre over a representative is the usual class predicate
with its inherited order. This is a thin bridge from class-wise providers. -/
def fibreAtRepresentative (b : L) :
    BlockFibre s (Quotient.mk s b) ≃o {x : L // s.r b x} where
  toFun x := ⟨x.1, s.symm (Quotient.exact x.2)⟩
  invFun x := ⟨x.1, Quotient.sound (s.symm x.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

theorem wellFoundedBlockFibres
    (hwf : ∀ b, WellFounded ((· < ·) : {x : L // s.r b x} → _ → Prop))
    (q : Quotient s) :
    WellFounded ((· < ·) : BlockFibre s q → BlockFibre s q → Prop) := by
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective q
  exact ((hwf b).onFun (f := fibreAtRepresentative s b)).mono
    (fun _ _ h => (fibreAtRepresentative s b).strictMono h)

theorem convexInQuotient
    (hc : ∀ {x y z : L}, x ≤ y → y ≤ z → s.r x z → s.r x y)
    (q : Quotient s) (x y z : L)
    (hx : Quotient.mk s x = q) (hz : Quotient.mk s z = q) (hxy : x ≤ y) (hyz : y ≤ z) :
    Quotient.mk s y = q :=
  (Quotient.sound (hc hxy hyz (Quotient.exact (hx.trans hz.symm)))).symm.trans hx

variable (wf : ∀ q, WellFounded ((· < ·) : BlockFibre s q → BlockFibre s q → Prop))

include wf in
theorem leastBlockRepresentative_exists (q : Quotient s) :
    ∃ x : BlockFibre s q, ∀ y : BlockFibre s q, x.1 ≤ y.1 := by
  have hne : (Set.univ : Set (BlockFibre s q)).Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective q
    exact ⟨⟨x, hx⟩, Set.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := (wf q).has_min Set.univ hne
  exact ⟨x, fun y => le_of_not_gt (hx y (Set.mem_univ y))⟩

def leastBlockRepresentative (q : Quotient s) : BlockFibre s q :=
  (leastBlockRepresentative_exists s wf q).choose

theorem leastBlockRepresentative_le (q : Quotient s) (x : BlockFibre s q) :
    (leastBlockRepresentative s wf q).1 ≤ x.1 :=
  (leastBlockRepresentative_exists s wf q).choose_spec x

/-- Order the quotient by the least representatives, possible because every block is WF.
Convexity is used separately to show that the quotient map preserves order. -/
@[instance_reducible] def blockOrder : LinearOrder (Quotient s) :=
  LinearOrder.lift' (fun q => (leastBlockRepresentative s wf q).1) (by
    intro q r h
    have he := congrArg (Quotient.mk s) h
    exact (leastBlockRepresentative s wf q).2.symm.trans
      (he.trans (leastBlockRepresentative s wf r).2))

/-- Intervals between members of one convex block stay in that block, so the
quotient order induced by least representatives is the actual block order. -/
theorem projection_monotone
    (convex : ∀ (q : Quotient s) (x y z : L),
      Quotient.mk s x = q → Quotient.mk s z = q → x ≤ y → y ≤ z → Quotient.mk s y = q) :
    letI : LinearOrder (Quotient s) := blockOrder s wf
    Monotone (Quotient.mk s) := by
  let : LinearOrder (Quotient s) := blockOrder s wf
  intro x y hxy
  let rx := leastBlockRepresentative s wf (Quotient.mk s x)
  let ry := leastBlockRepresentative s wf (Quotient.mk s y)
  change rx.1 ≤ ry.1
  by_contra! h
  have hx : rx.1 ≤ x := leastBlockRepresentative_le s wf _ ⟨x, rfl⟩
  have he : Quotient.mk s rx.1 = Quotient.mk s y :=
    convex _ ry.1 rx.1 y ry.2 rfl h.le (hx.trans hxy)
  exact (ne_of_gt h) (congrArg (fun q => (leastBlockRepresentative s wf q).1) (rx.2.symm.trans he))

/-- The least class is supplied by a least element of the original order. -/
theorem projection_least
    (convex : ∀ (q : Quotient s) (x y z : L),
      Quotient.mk s x = q → Quotient.mk s z = q → x ≤ y → y ≤ z → Quotient.mk s y = q)
    (a : L) (ha : ∀ x, a ≤ x) :
    letI : LinearOrder (Quotient s) := blockOrder s wf
    ∀ q, Quotient.mk s a ≤ q := by
  let : LinearOrder (Quotient s) := blockOrder s wf
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact projection_monotone s wf convex (ha x)

/-- Direct assembly from a convex block setoid, its WF fibres, and the ordinal
types of nonterminal and terminal fibres. No quotient order is an extra hypothesis. -/
theorem rawHarrisonShapeOfBlocks [Countable L] {κ : Ordinal.{0}} (hκ : 0 < κ)
    (convex : ∀ (q : Quotient s) (x y z : L),
      Quotient.mk s x = q → Quotient.mk s z = q → x ≤ y → y ≤ z → Quotient.mk s y = q)
    (collapse : ∀ {x y : L}, x ≤ y →
      WellFounded ((· < ·) : Set.Icc x y → Set.Icc x y → Prop) → s.r x y)
    (a : L) (ha : ∀ x, a ≤ x)
    (ill : ¬ WellFounded ((· < ·) : L → L → Prop))
    (nonterminal : letI : LinearOrder (Quotient s) := blockOrder s wf
      ∀ q, (∃ r, q < r) → Nonempty (BlockFibre s q ≃o κ.ToType))
    (terminal : letI : LinearOrder (Quotient s) := blockOrder s wf
      ∀ t, (∀ q, q ≤ t) → ∃ γ : Ordinal.{0}, γ < κ ∧ Nonempty (BlockFibre s t ≃o γ.ToType)) :
    ∃ γ : Ordinal.{0}, γ < κ ∧ Nonempty
      (L ≃o (HarrisonReference.OrderModel κ ⊕ₗ γ.ToType)) := by
  let : LinearOrder (Quotient s) := blockOrder s wf
  exact rawHarrisonShape hκ (Quotient.mk s) (projection_monotone s wf convex)
    Quotient.mk_surjective wf (fun h w => Quotient.sound (collapse h w))
    (Quotient.mk s a) (projection_least s wf convex a ha) ill nonterminal terminal

end ConvexQuotient

end
end HarrisonOrderAssembly
end AFPrimeObstruction
