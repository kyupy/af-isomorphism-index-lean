import AFDenseNameValidity

/-! The exact previously checked validity test implements the syntax
convention's existing Gaussian decoder with zero fallback. No new scalar
encoding or arithmetic is introduced. -/
namespace AFDenseScalarSyntax

open Encodable Denumerable AFDenseNameValidity

private abbrev RatWire := Σ z : ℤ, { d : ℕ // 0 < d ∧ z.natAbs.Coprime d }

private def ratWire : ℚ ≃ RatWire :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,Nat.pos_of_ne_zero c,d⟩,
   fun ⟨a,b,c,d⟩ => ⟨a,b,Nat.pos_iff_ne_zero.mp c,d⟩,
   fun _ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩

private theorem wire_exact {n : ℕ} {x : RatWire} (h : decode n = some x) :
    encode x = n := by
  rcases x with ⟨a,d⟩
  rw [decode_sigma_val, decode_eq_ofNat ℤ, Option.bind_some] at h
  obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  have hw' : w.val = n.unpair.2 := by
    change Encodable.decodeSubtype (Nat.unpair n).2 = some w at hw
    unfold Encodable.decodeSubtype at hw
    simp only [decode_nat, Option.bind_some] at hw
    split at hw
    · exact congrArg Subtype.val (Option.some.inj hw).symm
    · contradiction
  simp only [encode_sigma_val, encode_ofNat, Subtype.encode_eq, hw', encode_nat, Nat.pair_unpair]

theorem rat_decode_exact {n : ℕ} {q : ℚ} (h : decode n = some q) : encode q = n := by
  have hh : (decode (α := ℚ) n) = (decode (α := RatWire) n).map ratWire.symm :=
    decode_ofEquiv ratWire n
  rw [hh] at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  change encode (ratWire (ratWire.symm w)) = n
  rw [Equiv.apply_symm_apply]
  exact wire_exact hw

theorem gaussian_decode_exact {n : ℕ} {q : ℚ × ℚ} (h : decode n = some q) :
    encode q = n := by
  rw [decode_prod_val] at h
  cases hx : decode (α := ℚ) n.unpair.1 with
  | none => simp [hx] at h
  | some a =>
    simp only [hx, Option.bind_some] at h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [encode_prod_val,rat_decode_exact hx,rat_decode_exact hb,Nat.pair_unpair]

def canon (k : ℕ) : ℕ := bif scalarOK k then k else encode ((0,0) : ℚ × ℚ)

theorem canon_primrec : Primrec canon :=
  Primrec.cond scalarOK_primrec Primrec.id (Primrec.const _)

theorem canon_exact (k : ℕ) :
    canon k = encode ((decode (α := ℚ × ℚ) k).getD (0,0)) := by
  cases h : decode (α := ℚ × ℚ) k with
  | none =>
    have hk : scalarOK k = false := by
      cases ht : scalarOK k
      · rfl
      · obtain ⟨z,hz⟩ := (scalarOK_iff k).mp ht
        rw [← hz, encodek] at h
        contradiction
    simp [canon,hk]
  | some z =>
    have hz := gaussian_decode_exact h
    have hk : scalarOK k = true := (scalarOK_iff k).mpr ⟨z,hz⟩
    simp [canon,hk,hz]

end AFDenseScalarSyntax

#print axioms AFDenseScalarSyntax.gaussian_decode_exact
#print axioms AFDenseScalarSyntax.canon_primrec
#print axioms AFDenseScalarSyntax.canon_exact
