import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.Sequences
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.Instances.RealVectorSpace

import AFProgramIndex


namespace AFProtocolNormUpper
open Nat.Partrec

abbrev Code := Nat.Partrec.Code

def run (e arg fuel : ℕ) : Option ℕ := Code.evaln fuel (Denumerable.ofNat Code e) arg

theorem run_iff_eval {e arg out : ℕ} :
    (∃ fuel, run e arg fuel = some out) ↔ out ∈ (Denumerable.ofNat Code e).eval arg :=
  Code.evaln_complete.symm

theorem run_primrec : Primrec (fun p : (ℕ × ℕ) × ℕ => run p.1.1 p.1.2 p.2) := by
  let f (p : (ℕ × ℕ) × ℕ) : (ℕ × Code) × ℕ :=
    ((p.2, Denumerable.ofNat Code p.1.1), p.1.2)
  have hf : Primrec f :=
    (Primrec.snd.pair ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.snd.comp Primrec.fst)
  exact Code.primrec_evaln.comp hf

def enclosure (e i p s : ℕ) : Option (ℚ × ℚ) := do
  let token ← run e (Nat.pair i p) s
  let n ← AFProgramIndex.replyDecode token
  Encodable.decode n

def eps (p : ℕ) : ℚ := (1/2 : ℚ)^p

/-- Totality/correctness only for the promised index, not an index recognizer. -/
structure Valid (e : ℕ) (value : ℕ → ℝ) : Prop where
  total : ∀ i p, ∃ s b, enclosure e i p s = some b
  sound : ∀ i p s b, enclosure e i p s = some b →
    (b.1 : ℝ) ≤ value i ∧ value i ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ eps p

def op (r i j : ℕ) : ℕ := Nat.pair (r+1) (Nat.pair i j)
def difference (i j : ℕ) : ℕ := op 5 i j

/-- A purely natural-witness formula: the rational pair is decoded internally
from a bounded computation, rather than quantified as an oracle. -/
def upperBelow (e i f j p s t : ℕ) (q : ℚ) : Bool :=
  match enclosure e i p s, enclosure f j p t with
  | some u, some v => decide (u.2 < v.1 + q)
  | _, _ => false

def comparison (e i f j : ℕ) (q : ℚ) : Prop :=
  ∃ p s t, upperBelow e i f j p s t q = true

theorem comparison_iff {e f : ℕ} {x y : ℕ → ℝ} (E : Valid e x) (F : Valid f y)
    (i j : ℕ) (q : ℚ) : comparison e i f j q ↔ x i < y j + (q : ℝ) := by
  constructor
  · rintro ⟨p,s,t,h⟩
    cases he : enclosure e i p s with
    | none => simp [upperBelow,he] at h
    | some a =>
      cases hf : enclosure f j p t with
      | none => simp [upperBelow,he,hf] at h
      | some b =>
        have hq : a.2 < b.1 + q := by simpa [upperBelow,he,hf] using h
        have hp : (a.2 : ℝ) < (b.1 : ℝ) + q := by exact_mod_cast hq
        linarith [(E.sound _ _ _ _ he).2.1,(F.sound _ _ _ _ hf).1]
  · intro h
    obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one
      (show 0 < (y j + (q : ℝ) - x i) / 2 by linarith)
      (show (1/2 : ℝ) < 1 by norm_num)
    obtain ⟨s,a,ha⟩ := E.total i p
    obtain ⟨t,b,hb⟩ := F.total j p
    obtain ⟨hal,_,haw⟩ := E.sound _ _ _ _ ha
    obtain ⟨_,hbu,hbw⟩ := F.sound _ _ _ _ hb
    have ep : (eps p : ℝ) = (1/2 : ℝ)^p := by simp [eps]
    have wa : (a.2 : ℝ) - a.1 ≤ (1/2 : ℝ)^p := by rw [← ep]; exact_mod_cast haw
    have wb : (b.2 : ℝ) - b.1 ≤ (1/2 : ℝ)^p := by rw [← ep]; exact_mod_cast hbw
    have hq : a.2 < b.1 + q := by
      exact_mod_cast (show (a.2 : ℝ) < (b.1 : ℝ) + q by linarith)
    exact ⟨p,s,t,by simp [upperBelow,ha,hb,hq]⟩

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.comparison_iff

namespace AFProtocolNormUpper

/-- Indices always name polynomials. Variables have tag 0. The binary syntax
uses operation tags for constants, addition, multiplication, star, subtraction
and the Gaussian rational scalar operations; irrelevant arguments are ignored. -/
def root (e f : ℕ) : Bool → ℕ | false => e | true => f

abbrev Atom := Bool → ℕ → ℕ → Bool → ℕ → ℕ → ℚ → Prop
def numAtom (e f : ℕ) : Atom := fun a i j b v w q =>
  comparison (root e f a) (difference i j) (root e f b) (difference v w) q
def distAtom (d : Bool → ℕ → ℕ → ℝ) : Atom := fun a i j b v w q =>
  d a i j < d b v w + (q : ℝ)

theorem atoms_eq {e f : ℕ} {d : Bool → ℕ → ℕ → ℝ} {val : Bool → ℕ → ℝ}
    (valid : ∀ a, Valid (root e f a) (val a))
    (metric : ∀ a i j, val a (difference i j) = d a i j) :
    numAtom e f = distAtom d := by
  funext a i j b v w q
  apply propext
  simpa [numAtom, distAtom, metric] using
    (comparison_iff (valid a) (valid b) (difference i j) (difference v w) q)

theorem norm_difference {X : Type*} [SeminormedAddCommGroup X] (point : ℕ → X)
    (sub : ∀ i j, point (difference i j) = point i - point j) (i j : ℕ) :
    ‖point (difference i j)‖ = dist (point i) (point j) := by rw [sub,dist_eq_norm]

def imageAt (W : ℕ → ℕ) (i n : ℕ) : ℕ := W (Nat.pair i n)

/-- All variables bound below the one existential W are natural numbers.
The strict predicates compare two real distances only in the semantic interpretation. -/
def matrix (R : Atom) (W : ℕ → ℕ) : Prop :=
  let g := imageAt W
  (∀ i k, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
    R true (g i m) (g i n) true 0 0 (eps k)) ∧
  (∀ i j k, ∃ N, ∀ n ≥ N,
    R false i j true (g i n) (g j n) (eps k) ∧
    R true (g i n) (g j n) false i j (eps k)) ∧
  (∀ r i j k, ∃ N, ∀ n ≥ N,
    R true (g (op r i j) n) (op r (g i n) (g j n)) true 0 0 (eps k)) ∧
  (∀ j k, ∃ i N, ∀ n ≥ N, R true (g i n) j true 0 0 (eps k))

theorem oneFunctionMatrix_iff {e f : ℕ} {d : Bool → ℕ → ℕ → ℝ} {val : Bool → ℕ → ℝ}
    (valid : ∀ a, Valid (root e f a) (val a))
    (metric : ∀ a i j, val a (difference i j) = d a i j) :
    (∃ W : ℕ → ℕ, matrix (numAtom e f) W) ↔ ∃ W : ℕ → ℕ, matrix (distAtom d) W := by
  rw [atoms_eq valid metric]

end AFProtocolNormUpper

#print axioms AFProtocolNormUpper.norm_difference
#print axioms AFProtocolNormUpper.oneFunctionMatrix_iff
namespace AFProtocolNormUpper
open Filter Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
structure Pres (X : Type*) [MetricSpace X] where
  pt : ℕ → X
  dense : DenseRange pt
  act : ℕ → X → X → X
  continuous_act : ∀ r, Continuous (fun z : X × X => act r z.1 z.2)
  name_act : ∀ r i j, pt (op r i j) = act r (pt i) (pt j)

def dists (P : Pres X) (Q : Pres Y) : Bool → ℕ → ℕ → ℝ
  | false,i,j => dist (P.pt i) (P.pt j)
  | true,i,j => dist (Q.pt i) (Q.pt j)

def matching (P : Pres X) (Q : Pres Y) (v : ℕ → Y) : Prop :=
  (∀ i j, dist (v i) (v j) = dist (P.pt i) (P.pt j)) ∧
  (∀ r i j, v (op r i j) = Q.act r (v i) (v j)) ∧ DenseRange v

private theorem epsPos (k : ℕ) : 0 < (eps k : ℝ) := by simp [eps]
private theorem epsSmall {t : ℝ} (ht : 0 < t) : ∃ k, (eps k : ℝ) < t := by
  simpa only [eps,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    (exists_pow_lt_of_lt_one ht (show (1/2 : ℝ) < 1 by norm_num))

private theorem le_of_all_eps {a b : ℝ} (h : ∀ k, a ≤ b + (eps k : ℝ)) : a ≤ b := by
  by_contra! hg
  obtain ⟨k,hk⟩ := epsSmall (sub_pos.mpr hg)
  linarith [h k]

theorem matches_of_matrix [CompleteSpace Y] (P : Pres X) (Q : Pres Y)
    (W : ℕ → ℕ) (h : matrix (distAtom (dists P Q)) W) :
    ∃ v, matching P Q v := by
  rcases h with ⟨hc, hd, ho, hs⟩
  simp only [distAtom,dists,dist_self,zero_add] at hc hd ho hs
  let b (i n : ℕ) := Q.pt (imageAt W i n)
  have hy (i : ℕ) : ∃ y, Tendsto (b i) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    obtain ⟨k,hk⟩ := epsSmall hδ
    obtain ⟨N,hN⟩ := hc i k
    exact ⟨N, fun m hm n hn => (hN m hm n hn).trans hk⟩
  choose v hv using hy
  refine ⟨v,?_,?_,?_⟩
  · intro i j
    have hl := (hv i).dist (hv j)
    apply le_antisymm <;> apply le_of_all_eps <;> intro k
    · obtain ⟨N,hN⟩ := hd i j k
      exact le_of_tendsto hl (eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).2.le⟩)
    · obtain ⟨N,hN⟩ := hd i j k
      apply ge_of_tendsto (hl.add (tendsto_const_nhds (x := (eps k : ℝ))))
      exact eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).1.le⟩
  · intro r i j
    have hvop := (Q.continuous_act r).continuousAt.tendsto.comp ((hv i).prodMk_nhds (hv j))
    have hl := (hv (op r i j)).dist hvop
    apply dist_le_zero.mp
    apply le_of_all_eps
    intro k
    obtain ⟨N,hN⟩ := ho r i j k
    apply le_of_tendsto hl
    apply eventually_atTop.mpr
    refine ⟨N,?_⟩
    intro n hn
    simpa only [Function.comp_apply, ← Q.name_act,zero_add,b] using (hN n hn).le
  · apply Metric.denseRange_iff.mpr
    intro y δ hδ
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp Q.dense y (δ/2) (by linarith)
    obtain ⟨k,hk⟩ := epsSmall (show 0 < δ/2 by linarith)
    obtain ⟨i,N,hN⟩ := hs j k
    have hx := le_of_tendsto ((hv i).dist (tendsto_const_nhds (x := Q.pt j)))
      (eventually_atTop.mpr ⟨N,fun n hn => (hN n hn).le⟩)
    refine ⟨i,?_⟩
    linarith [dist_triangle y (Q.pt j) (v i), dist_comm (Q.pt j) (v i)]

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.matches_of_matrix
namespace AFProtocolNormUpper
open Filter Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem matrix_of_matches (P : Pres X) (Q : Pres Y) (v : ℕ → Y) (h : matching P Q v) :
    ∃ W : ℕ → ℕ, matrix (distAtom (dists P Q)) W := by
  rcases h with ⟨hd,ho,hs⟩
  have hb (i : ℕ) : ∃ b : ℕ → ℕ, Tendsto (fun n => Q.pt (b n)) atTop (𝓝 (v i)) := by
    obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp (Q.dense (v i))
    choose b hb using hs
    exact ⟨b, by simpa only [hb] using hl⟩
  choose b hb using hb
  let W := fun n : ℕ => b n.unpair.1 n.unpair.2
  refine ⟨W,?_⟩
  have hW (i n : ℕ) : imageAt W i n = b i n := by simp [imageAt,W]
  simp only [matrix,distAtom,dists,dist_self,zero_add,hW,Q.name_act]
  refine ⟨?_,?_,?_,?_⟩
  · intro i k
    exact Metric.cauchySeq_iff.mp ((hb i).cauchySeq) _ (epsPos k)
  · intro i j k
    have hl := (hb i).dist (hb j)
    rw [hd] at hl
    apply eventually_atTop.mp
    have hu := hl.eventually_lt_const (show dist (P.pt i) (P.pt j) <
      dist (P.pt i) (P.pt j) + (eps k : ℝ) by linarith [epsPos k])
    have hl' := hl.eventually_const_lt (show dist (P.pt i) (P.pt j) - (eps k : ℝ) <
      dist (P.pt i) (P.pt j) by linarith [epsPos k])
    exact (hl'.and hu).mono (fun n h => ⟨by linarith [h.1],h.2⟩)
  · intro r i j k
    have hT := (Q.continuous_act r).continuousAt.tendsto.comp ((hb i).prodMk_nhds (hb j))
    have hl := (hb (op r i j)).dist hT
    rw [ho,dist_self] at hl
    exact eventually_atTop.mp (hl.eventually_lt_const (epsPos k))
  · intro j k
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hs (Q.pt j) _ (epsPos k)
    refine ⟨i,?_⟩
    rw [dist_comm] at hi
    exact eventually_atTop.mp (((hb i).dist (tendsto_const_nhds (x := Q.pt j))).eventually_lt_const hi)

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.matrix_of_matches
namespace AFProtocolNormUpper
open Filter Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]

def IsIso (P : Pres X) (Q : Pres Y) : Prop :=
  ∃ H : X ≃ᵢ Y, ∀ r x y, H (P.act r x y) = Q.act r (H x) (H y)

theorem iso_of_matches (P : Pres X) (Q : Pres Y) (v : ℕ → Y) (h : matching P Q v) :
    IsIso P Q := by
  classical
  rcases h with ⟨hd,ho,hs⟩
  let D := Set.range P.pt
  let idx : D → ℕ := fun x => x.property.choose
  have hidx (x : D) : P.pt (idx x) = (x:X) := x.property.choose_spec
  let f : D → Y := fun x => v (idx x)
  have hi : Isometry f := Isometry.of_dist_eq (by
    intro x y
    change dist (v (idx x)) (v (idx y)) = dist (x:X) (y:X)
    rw [hd, hidx, hidx])
  have hu := (isometry_subtype_coe (s := D)).isUniformInducing
  have hD : DenseRange (Subtype.val : D → X) := denseRange_subtype_val.mpr P.dense
  let G := (hu.isDenseInducing hD).extend f
  have hGc : Continuous G := (uniformContinuous_uniformly_extend hu hD hi.uniformContinuous).continuous
  have hGd (i : ℕ) : G (P.pt i) = v i := by
    let z : D := ⟨P.pt i,⟨i,rfl⟩⟩
    calc G (P.pt i) = f z := uniformly_extend_of_ind hu hD hi.uniformContinuous z
         _ = v i := by
           apply dist_eq_zero.mp
           change dist (v (idx z)) (v i) = 0
           rw [hd,hidx]
           exact dist_self _
  have hGi : Isometry G := by
    apply Isometry.of_dist_eq
    intro x y
    refine P.dense.induction_on₂ (p := fun x y => dist (G x) (G y) = dist x y) ?_ ?_ x y
    · exact isClosed_eq ((hGc.comp continuous_fst).dist (hGc.comp continuous_snd))
        (continuous_fst.dist continuous_snd)
    · intro i j
      simp only [hGd,hd]
  have hGs : Function.Surjective G := by
    intro y
    have hy := hs y
    have incl : Set.range v ⊆ Set.range G := by
      rintro _ ⟨i,rfl⟩
      exact ⟨P.pt i,hGd i⟩
    have hz := closure_mono incl hy
    rwa [hGi.isClosedEmbedding.isClosed_range.closure_eq] at hz
  let H : X ≃ᵢ Y := ⟨Equiv.ofBijective G ⟨hGi.injective,hGs⟩,hGi⟩
  refine ⟨H,?_⟩
  intro r
  change ∀ x y, G (P.act r x y) = Q.act r (G x) (G y)
  intro x y
  refine P.dense.induction_on₂ (p := fun x y => G (P.act r x y) = Q.act r (G x) (G y)) ?_ ?_ x y
  · exact isClosed_eq (hGc.comp (P.continuous_act r))
      ((Q.continuous_act r).comp ((hGc.comp continuous_fst).prodMk (hGc.comp continuous_snd)))
  · intro i j
    rw [← P.name_act,hGd,hGd,hGd,ho]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem matches_of_iso (P : Pres X) (Q : Pres Y) (h : IsIso P Q) : ∃ v, matching P Q v := by
  obtain ⟨H,hH⟩ := h
  exact ⟨fun i => H (P.pt i),fun i j => H.dist_eq _ _,
    fun r i j => by simpa only [P.name_act] using hH r (P.pt i) (P.pt j),H.surjective.denseRange.comp P.dense H.continuous⟩

theorem iso_iff_machineMatrix {e f : ℕ} (P : Pres X) (Q : Pres Y) {val : Bool → ℕ → ℝ}
    (valid : ∀ a, Valid (root e f a) (val a))
    (metric : ∀ a i j, val a (difference i j) = dists P Q a i j) :
    IsIso P Q ↔ ∃ W : ℕ → ℕ, matrix (numAtom e f) W := by
  rw [oneFunctionMatrix_iff valid metric]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := matches_of_iso P Q h
    exact matrix_of_matches P Q v hv
  · rintro ⟨W,hW⟩
    obtain ⟨v,hv⟩ := matches_of_matrix P Q W hW
    exact iso_of_matches P Q v hv

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.iso_iff_machineMatrix
namespace AFProtocolNormUpper
open Filter Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

noncomputable def gaussian (n : ℕ) : ℂ :=
  let q := (Encodable.decode (α := ℚ × ℚ) n).getD (0,0)
  (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

noncomputable def algOp (A : Type*) [CStarAlgebra A] : ℕ → A → A → A
  | 0, _, _ => 0
  | 1, _, _ => 1
  | 2, x, y => x + y
  | 3, x, y => x * y
  | 4, x, _ => star x
  | 5, x, y => x - y
  | 6, x, _ => Complex.I • x
  | n+7, x, _ => gaussian n • x

private theorem algContinuous (r : ℕ) :
    Continuous (fun p : A × A => algOp A r p.1 p.2) := by
  match r with
  | 0 => exact continuous_const
  | 1 => exact continuous_const
  | 2 => exact continuous_fst.add continuous_snd
  | 3 => exact continuous_fst.mul continuous_snd
  | 4 => exact continuous_fst.star
  | 5 => exact continuous_fst.sub continuous_snd
  | 6 => exact continuous_fst.const_smul _
  | n+7 => exact continuous_fst.const_smul _

structure NormPresentation (A : Type*) [CStarAlgebra A] where
  point : ℕ → A
  dense : DenseRange point
  operation : ∀ r i j, point (op r i j) = algOp A r (point i) (point j)

noncomputable def NormPresentation.metric (P : NormPresentation A) : Pres A :=
  ⟨P.point,P.dense,algOp A,fun r => algContinuous r,P.operation⟩

theorem normPresentation_iso_iff (P : NormPresentation A) (Q : NormPresentation B) :
    IsIso P.metric Q.metric ↔ Nonempty (A ≃⋆ₐ[ℂ] B) := by
  constructor
  · rintro ⟨H,h⟩
    have ha : ∀ x y, H (x+y) = H x + H y := h 2
    have hm : ∀ x y, H (x*y) = H x * H y := h 3
    have hst (x : A) : H (star x) = star (H x) := h 4 x x
    have hI (x : A) : H (Complex.I • x) = Complex.I • H x := h 6 x x
    let g : A →+ B := ⟨⟨H,h 0 (0:A) 0⟩,ha⟩
    have hr (c : ℝ) (x : A) : H ((c:ℂ) • x) = (c:ℂ) • H x := by
      simp only [Complex.coe_smul]
      exact map_real_smul g H.continuous c x
    refine ⟨{ H.toEquiv with map_add' := ha, map_mul' := hm, map_star' := hst, map_smul' := ?_ }⟩
    intro z x
    change H (z • x) = z • H x
    rw [← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul,ha,hr,hr,hI]
  · rintro ⟨F⟩
    let H : A ≃ᵢ B := ⟨F.toEquiv,StarAlgEquiv.isometry F⟩
    refine ⟨H,?_⟩
    intro r x y
    change F (algOp A r x y) = algOp B r (F x) (F y)
    match r with
    | 0 => exact map_zero F
    | 1 => exact map_one F
    | 2 => exact map_add F x y
    | 3 => exact map_mul F x y
    | 4 => exact map_star F x
    | 5 => exact map_sub F x y
    | 6 => exact map_smul F _ x
    | n+7 => exact map_smul F _ x

/-- Promise theorem: numeric relation uses just the two program indices, and
the semantic validity and presentations occur only in hypotheses and the other side. -/
theorem starIso_iff_registerMatrix {e f : ℕ} (P : NormPresentation A) (Q : NormPresentation B)
    (he : Valid e (fun i => ‖P.point i‖)) (hf : Valid f (fun i => ‖Q.point i‖)) :
    Nonempty (A ≃⋆ₐ[ℂ] B) ↔ ∃ W : ℕ → ℕ, matrix (numAtom e f) W := by
  rw [← normPresentation_iso_iff P Q]
  let val : Bool → ℕ → ℝ := fun a i => match a with
    | false => ‖P.point i‖
    | true => ‖Q.point i‖
  apply iso_iff_machineMatrix P.metric Q.metric (val := val)
  · rintro ( _ | _ )
    · exact he
    · exact hf
  · rintro ( _ | _ ) i j
    · exact norm_difference P.point (P.operation 5) i j
    · exact norm_difference Q.point (Q.operation 5) i j

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.starIso_iff_registerMatrix

namespace AFProtocolNormUpper

/-- Every natural is a well-founded polynomial syntax tree, with tag zero
for variables. There are no malformed term codes. -/
def foldTerm {X : Type*} (gen : ℕ → X) (act : ℕ → X → X → X) (n : ℕ) : X :=
  if h : n.unpair.1 = 0 then gen n.unpair.2 else
    act (n.unpair.1 - 1)
      (foldTerm gen act n.unpair.2.unpair.1) (foldTerm gen act n.unpair.2.unpair.2)
termination_by n
decreasing_by
  all_goals
    have hp := Nat.unpair_add_le n
    have h1 := Nat.unpair_left_le n.unpair.2
    have h2 := Nat.unpair_right_le n.unpair.2
    omega

theorem foldTerm_var {X : Type*} (g : ℕ → X) (a : ℕ → X → X → X) (i : ℕ) :
    foldTerm g a (Nat.pair 0 i) = g i := by
  rw [foldTerm]
  simp

theorem foldTerm_op {X : Type*} (g : ℕ → X) (a : ℕ → X → X → X) (r i j : ℕ) :
    foldTerm g a (op r i j) = a r (foldTerm g a i) (foldTerm g a j) := by
  rw [foldTerm]
  simp [op]

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

noncomputable def ofGenerators (g : ℕ → A) (h : DenseRange (foldTerm g (algOp A))) :
    NormPresentation A := ⟨foldTerm g (algOp A), h, foldTerm_op g (algOp A)⟩

theorem starIso_iff_generatorPrograms {e f : ℕ} (g : ℕ → A) (u : ℕ → B)
    (hg : DenseRange (foldTerm g (algOp A))) (hu : DenseRange (foldTerm u (algOp B)))
    (he : Valid e (fun n => ‖foldTerm g (algOp A) n‖))
    (hf : Valid f (fun n => ‖foldTerm u (algOp B) n‖)) :
    Nonempty (A ≃⋆ₐ[ℂ] B) ↔ ∃ W : ℕ → ℕ, matrix (numAtom e f) W :=
  starIso_iff_registerMatrix (ofGenerators g hg) (ofGenerators u hu) he hf

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.starIso_iff_generatorPrograms
namespace AFProtocolNormUpper

/-- Decode three number witnesses for one strict atom. -/
def certAtom (e f : ℕ) (a : Bool) (i j : ℕ) (b : Bool) (x y : ℕ) (q : ℚ) (c : ℕ) : Bool :=
  upperBelow (root e f a) (difference i j) (root e f b) (difference x y)
    c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2 q

theorem certAtom_iff (e f : ℕ) (a : Bool) (i j : ℕ) (b : Bool) (x y : ℕ) (q : ℚ) :
    numAtom e f a i j b x y q ↔ ∃ c, certAtom e f a i j b x y q c = true := by
  constructor
  · rintro ⟨p,s,t,h⟩
    exact ⟨Nat.pair p (Nat.pair s t),by simpa only [certAtom,Nat.unpair_pair] using h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,_,_,h⟩

abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Challenge := Key × ℕ × ℕ

/-- First three tags are Cauchy, two-sided distance preservation, and operation
preservation. Every tag ≥ 3 checks density. Offsets replace restricted universal
quantifiers. All inputs and outputs other than the finite oracle reads are numeric. -/
def checkClause (e f : ℕ) (W : ℕ → ℕ) (u : Key) (v l n c : ℕ) : Bool :=
  let (tag,i,j,k,r) := u
  let g := imageAt W
  let N := v.unpair.2
  let m := N+l
  let t := N+n
  let ck := certAtom e f
  match tag with
  | 0 => ck true (g i m) (g i t) true 0 0 (eps k) c
  | 1 => ck false i j true (g i t) (g j t) (eps k) c.unpair.1 &&
      ck true (g i t) (g j t) false i j (eps k) c.unpair.2
  | 2 => ck true (g (op r i j) t) (op r (g i t) (g j t)) true 0 0 (eps k) c
  | _+3 => ck true (g v.unpair.1 t) j true 0 0 (eps k) c

theorem matrix_normal (e f : ℕ) (W : ℕ → ℕ) :
    matrix (numAtom e f) W ↔ ∀ u : Key, ∃ v, ∀ l n, ∃ c, checkClause e f W u v l n c = true := by
  constructor
  · rintro ⟨hC,hD,hO,hS⟩ ⟨tag,i,j,k,r⟩
    match tag with
    | 0 =>
      obtain ⟨N,h⟩ := hC i k
      refine ⟨Nat.pair 0 N,?_⟩
      intro l n
      simpa only [checkClause,Nat.unpair_pair] using
        (certAtom_iff ..).mp (h (N+l) (by omega) (N+n) (by omega))
    | 1 =>
      obtain ⟨N,h⟩ := hD i j k
      refine ⟨Nat.pair 0 N,?_⟩
      intro l n
      obtain ⟨c,hc⟩ := (certAtom_iff ..).mp (h (N+n) (by omega)).1
      obtain ⟨d,hd⟩ := (certAtom_iff ..).mp (h (N+n) (by omega)).2
      exact ⟨Nat.pair c d,by simp only [checkClause,Nat.unpair_pair,hc,hd,Bool.and_self]⟩
    | 2 =>
      obtain ⟨N,h⟩ := hO r i j k
      refine ⟨Nat.pair 0 N,?_⟩
      intro l n
      simpa only [checkClause,Nat.unpair_pair] using
        (certAtom_iff ..).mp (h (N+n) (by omega))
    | tag+3 =>
      obtain ⟨i',N,h⟩ := hS j k
      refine ⟨Nat.pair i' N,?_⟩
      intro l n
      simpa only [checkClause,Nat.unpair_pair] using
        (certAtom_iff ..).mp (h (N+n) (by omega))
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i k
      obtain ⟨v,hv⟩ := h (0,i,0,k,0)
      refine ⟨v.unpair.2,?_⟩
      intro l' hl n' hn
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (certAtom_iff ..).mpr (hv l n)
    · intro i j k
      obtain ⟨v,hv⟩ := h (1,i,j,k,0)
      refine ⟨v.unpair.2,?_⟩
      intro n' hn
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨c,hc⟩ := hv 0 n
      have both := Bool.and_eq_true_iff.mp hc
      exact ⟨(certAtom_iff ..).mpr ⟨c.unpair.1,both.1⟩,
        (certAtom_iff ..).mpr ⟨c.unpair.2,both.2⟩⟩
    · intro r i j k
      obtain ⟨v,hv⟩ := h (2,i,j,k,r)
      refine ⟨v.unpair.2,?_⟩
      intro n' hn
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (certAtom_iff ..).mpr (hv 0 n)
    · intro j k
      obtain ⟨v,hv⟩ := h (3,0,j,k,0)
      refine ⟨v.unpair.1,v.unpair.2,?_⟩
      intro n' hn
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (certAtom_iff ..).mpr (hv 0 n)

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.matrix_normal
namespace AFProtocolNormUpper

def bundle (W : ℕ → ℕ) (v : Key → ℕ) (c : Challenge → ℕ) (n : ℕ) : ℕ :=
  match n.unpair.1 with
  | 0 => W n.unpair.2
  | 1 => v ((Encodable.decode n.unpair.2).getD default)
  | _+2 => c ((Encodable.decode n.unpair.2).getD default)

def test (e f : ℕ) (Z : ℕ → ℕ) (q : Challenge) : Bool :=
  checkClause e f (fun i => Z (Nat.pair 0 i)) q.1
    (Z (Nat.pair 1 (Encodable.encode q.1))) q.2.1 q.2.2
    (Z (Nat.pair 2 (Encodable.encode q)))

def testAt (e f : ℕ) (Z : ℕ → ℕ) (n : ℕ) : Bool :=
  test e f Z ((Encodable.decode n).getD default)

theorem machineMatrix_iff_allTests (e f : ℕ) :
    (∃ W : ℕ → ℕ, matrix (numAtom e f) W) ↔ ∃ Z : ℕ → ℕ, ∀ n, testAt e f Z n = true := by
  constructor
  · rintro ⟨W,hW⟩
    choose v hv using (matrix_normal e f W).mp hW
    choose c hc using hv
    let Z := bundle W v (fun q => c q.1 q.2.1 q.2.2)
    have h (q : Challenge) : test e f Z q = true := by
      simpa only [test,Z,bundle,Nat.unpair_pair,Encodable.encodek,Option.getD_some]
        using hc q.1 q.2.1 q.2.2
    exact ⟨Z,fun n => h _⟩
  · rintro ⟨Z,hZ⟩
    refine ⟨fun i => Z (Nat.pair 0 i),(matrix_normal ..).mpr ?_⟩
    intro u
    refine ⟨Z (Nat.pair 1 (Encodable.encode u)),?_⟩
    intro l n
    let q : Challenge := (u,l,n)
    refine ⟨Z (Nat.pair 2 (Encodable.encode q)),?_⟩
    simpa only [testAt,Encodable.encodek,Option.getD_some,test] using hZ (Encodable.encode q)

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Lightface analytic normal form on the specified presentations: testAt
is a concrete total boolean computation with finitely many oracle queries.
It has no metric or algebra parameter. -/
theorem starIso_iff_oneFunctionAllNat {e f : ℕ} (g : ℕ → A) (u : ℕ → B)
    (hg : DenseRange (foldTerm g (algOp A))) (hu : DenseRange (foldTerm u (algOp B)))
    (he : Valid e (fun n => ‖foldTerm g (algOp A) n‖))
    (hf : Valid f (fun n => ‖foldTerm u (algOp B) n‖)) :
    Nonempty (A ≃⋆ₐ[ℂ] B) ↔ ∃ Z : ℕ → ℕ, ∀ n : ℕ, testAt e f Z n = true :=
  (starIso_iff_generatorPrograms g u hg hu he hf).trans (machineMatrix_iff_allTests e f)

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.starIso_iff_oneFunctionAllNat

namespace AFProtocolNormUpper
open Nat.Partrec AFProgramIndex Encodable Denumerable

/-- Finite code composition: lower a universal rational term to its dense
name, preserve the supplied precision, and call the existing tag 5. -/
def queryCode (lower : Code) : Code :=
  .pair (.const 5) (.pair (.comp lower .left) .right)

def normProgram (tagged lower : Code) : Code := .comp tagged (queryCode lower)

def normIndex (taggedIndex lowerIndex : ℕ) : ℕ :=
  encode (normProgram (ofNat Code taggedIndex) (ofNat Code lowerIndex))

theorem normIndex_primrec : Primrec₂ normIndex := by
  have hquery : Primrec queryCode :=
    (Code.primrec₂_pair.comp (Primrec.const (Code.const 5))
      (Code.primrec₂_pair.comp (Code.primrec₂_comp.comp Primrec.id (Primrec.const Code.left))
        (Primrec.const Code.right))).of_eq (fun _ => rfl)
  exact (Primrec.encode.comp (Code.primrec₂_comp.comp
    ((Primrec.ofNat Code).comp Primrec.fst)
    (hquery.comp ((Primrec.ofNat Code).comp Primrec.snd)))).to₂

theorem normProgram_eval (tagged lower : Code) (term p name : ℕ)
    (hl : lower.eval term = Part.some name) :
    (normProgram tagged lower).eval (Nat.pair term p) =
      tagged.eval (mkQuery 5 name p) := by
  have hpair (x y : Code) (arg u v : ℕ) (hu : x.eval arg = Part.some u)
      (hv : y.eval arg = Part.some v) :
      (Code.pair x y).eval arg = Part.some (Nat.pair u v) := by
    change (Nat.pair <$> (x.eval arg : Part ℕ) <*> (y.eval arg : Part ℕ)) = _
    rw [hu, hv]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
  have hc : (Code.comp lower Code.left).eval (Nat.pair term p) = Part.some name := by
    change (Part.some (Nat.pair term p).unpair.1).bind (fun n => lower.eval n) = _
    rw [Nat.unpair_pair, Part.bind_some, hl]
  have hr : Code.right.eval (Nat.pair term p) = Part.some p := by
    change Part.some (Nat.pair term p).unpair.2 = _
    rw [Nat.unpair_pair]
  have hq : (queryCode lower).eval (Nat.pair term p) = Part.some (mkQuery 5 name p) :=
    hpair _ _ _ _ _ (Code.eval_const _ _) (hpair _ _ _ _ _ hc hr)
  change ((queryCode lower).eval (Nat.pair term p)).bind (fun n => tagged.eval n) = _
  rw [hq, Part.bind_some]

theorem normIndex_eval (tagged lower : Code) (term p name : ℕ)
    (hl : lower.eval term = Part.some name) :
    (ofNat Code (normIndex (encode tagged) (encode lower))).eval (Nat.pair term p) =
      tagged.eval (mkQuery 5 name p) := by
  simpa only [normIndex, ofNat_encode] using normProgram_eval tagged lower term p name hl

/-- Feed the same source into the paired dispatcher and term-lowering program,
without running either one during index construction. -/
def uniformNormIndex (dispatch lower : Code) (e : ℕ) : ℕ :=
  normIndex (AFProgramIndex.index dispatch e) (AFProgramIndex.index lower e)

theorem uniformNormIndex_primrec (dispatch lower : Code) :
    Primrec (uniformNormIndex dispatch lower) :=
  normIndex_primrec.comp (index_primrec dispatch) (index_primrec lower)

theorem uniformNormIndex_eval (dispatch lower : Code) (e term p name : ℕ)
    (hl : lower.eval (input e term) = Part.some name) :
    (ofNat Code (uniformNormIndex dispatch lower e)).eval (Nat.pair term p) =
      dispatch.eval (input e (mkQuery 5 name p)) := by
  rw [uniformNormIndex, normIndex, ofNat_encode]
  rw [normProgram_eval _ _ _ _ _ ((index_eval lower e term).trans hl), index_eval]

/-- No assumptions on unsupported queries, or tagged outputs on names
which do not arise from the lowered terms, are necessary for this proof. -/
theorem valid_uniformNormIndex (dispatch lower : Code) (e : ℕ) (name : ℕ → ℕ)
    (val : ℕ → ℝ)
    (lower_ok : ∀ term, lower.eval (input e term) = Part.some (name term))
    (bracket_ok : ∀ term p, ∃ b : ℚ × ℚ,
      dispatch.eval (input e (mkQuery 5 (name term) p)) =
        Part.some (replyCode (some (encode b))) ∧
      (b.1 : ℝ) ≤ val term ∧ val term ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ eps p) :
    Valid (uniformNormIndex dispatch lower e) val := by
  have H (term p : ℕ) : ∃ b : ℚ × ℚ,
      (ofNat Code (uniformNormIndex dispatch lower e)).eval (Nat.pair term p) =
        Part.some (replyCode (some (encode b))) ∧
      (b.1 : ℝ) ≤ val term ∧ val term ≤ (b.2 : ℝ) ∧ b.2 - b.1 ≤ eps p := by
    simpa only [uniformNormIndex_eval _ _ _ term p (name term) (lower_ok term)]
      using bracket_ok term p
  refine ⟨?_, ?_⟩
  · intro term p
    obtain ⟨b,hb,-⟩ := H term p
    have hm : replyCode (some (encode b)) ∈
        (ofNat Code (uniformNormIndex dispatch lower e)).eval (Nat.pair term p) := by
      rw [hb]
      exact Part.mem_some_iff.mpr rfl
    obtain ⟨s,hs⟩ := run_iff_eval.mpr hm
    exact ⟨s,b,by simp only [enclosure,hs,Option.bind_eq_bind,Option.bind_some,replyDecode_code,Encodable.encodek]⟩
  · intro term p s a ha
    obtain ⟨b,hb,hs⟩ := H term p
    cases hx : run (uniformNormIndex dispatch lower e) (Nat.pair term p) s with
    | none => simp [enclosure,hx] at ha
    | some tok =>
      have ht := run_iff_eval.mp ⟨s,hx⟩
      rw [hb] at ht
      have ht' := Part.mem_some_iff.mp ht
      simp only [enclosure,hx,ht',Option.bind_eq_bind,Option.bind_some,replyDecode_code,Encodable.encodek,Option.some.injEq] at ha
      rwa [← ha]

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.normIndex_primrec
#print axioms AFProtocolNormUpper.uniformNormIndex_primrec
#print axioms AFProtocolNormUpper.uniformNormIndex_eval
#print axioms AFProtocolNormUpper.valid_uniformNormIndex
namespace AFProtocolNormUpper
open Nat.Partrec AFProgramIndex Encodable Denumerable

/-- A common norm index determines at most one isomorphism class.
No witness for semantic validity occurs in the numeric classifier. -/
theorem sameIndex_iso {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {e : ℕ} (g : ℕ → A) (u : ℕ → B)
    (hg : DenseRange (foldTerm g (algOp A))) (hu : DenseRange (foldTerm u (algOp B)))
    (he : Valid e (fun n => ‖foldTerm g (algOp A) n‖))
    (hf : Valid e (fun n => ‖foldTerm u (algOp B) n‖)) :
    Nonempty (A ≃⋆ₐ[ℂ] B) := by
  apply (starIso_iff_oneFunctionAllNat g u hg hu he hf).mpr
  exact (starIso_iff_oneFunctionAllNat g g hg hg he he).mp ⟨StarAlgEquiv.refl _ _⟩

/-- A fixed target is an actual subset of N for an everywhere-valid family.
The program producing the classifiers can be chosen primitive recursive
when the dispatcher and term lowering are supplied in the paired form. -/
theorem uniformlyValidFixedTarget (dispatch lower : Code) (A : ℕ → Type*)
    [∀ e, CStarAlgebra (A e)]
    (g : ∀ e, ℕ → A e)
    (dense : ∀ e, DenseRange (foldTerm (g e) (algOp (A e))))
    (name : ℕ → ℕ → ℕ)
    (lower_ok : ∀ e term, lower.eval (input e term) = Part.some (name e term))
    (norm_ok : ∀ e term p, ∃ b : ℚ × ℚ,
      dispatch.eval (input e (mkQuery 5 (name e term) p)) =
        Part.some (replyCode (some (encode b))) ∧
      (b.1 : ℝ) ≤ ‖foldTerm (g e) (algOp (A e)) term‖ ∧
      ‖foldTerm (g e) (algOp (A e)) term‖ ≤ (b.2 : ℝ) ∧
      b.2 - b.1 ≤ eps p)
    (target : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e,
      Nonempty (A e ≃⋆ₐ[ℂ] A target) ↔
        ∃ Z : ℕ → ℕ, ∀ n, testAt (f e) (f target) Z n = true := by
  let f := uniformNormIndex dispatch lower
  have valid (e : ℕ) : Valid (f e) (fun term => ‖foldTerm (g e) (algOp (A e)) term‖) :=
    valid_uniformNormIndex dispatch lower e (name e) _ (lower_ok e) (norm_ok e)
  exact ⟨f, uniformNormIndex_primrec dispatch lower, fun e =>
    starIso_iff_oneFunctionAllNat (g e) (g target) (dense e) (dense target) (valid e) (valid target)⟩

end AFProtocolNormUpper
#print axioms AFProtocolNormUpper.sameIndex_iso
#print axioms AFProtocolNormUpper.uniformlyValidFixedTarget
