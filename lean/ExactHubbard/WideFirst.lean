-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideInputs
public import FixedU.PlanarStrip
public import FixedU.ShellMeans
public import ExactHubbard.SurfaceRegister
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open ReadingMatch HotCubes MeasureTheory SquareTJ.WideStrip2D
open scoped Classical

def cap := activeCellsConst .d2 * 10

lemma cap_pos : 0 < cap := mul_pos (activeCellsConst_pos _) (by norm_num)

/-- At most a constant times the side length is needed even for an
atypical draw. Only the first region uses the cap. -/
lemma empty_cap (hq : 2 ≤ q) (hw : 1 ≤ w) (hr : 2 ≤ R)
    (hL : 2*q < L) (h6 : 6*w*R ≤ q)
    (hs : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O))
    (x : Placement L q p l) (hx : 0 < (section8JointLaw2D hq p l).weight x) :
    empty K θ O Q f x ≤ cap * ((q:ℝ)/R) := by
  let I := snap O x
  have hi : 0 < (Exterior.law hq p l O).weight I :=
    (Law.weight_map_pos_iff (section8JointLaw2D hq p l) (snap O) I).mpr ⟨x,hx,rfl⟩
  have ht := card_activeCells_cube_le (by omega : 1 ≤ q) (by omega) hL hr hw h6 K
    (hs.1 I hi).2.2.1 Q
  have hw' := zero_lt_one.trans_le hw
  let H := cap * ((q:ℝ)/R)
  have hH : 0 ≤ H := mul_nonneg cap_pos.le (div_nonneg (Nat.cast_nonneg _) (by linarith))
  unfold empty drawEmpty
  split
  · rename_i h
    let r := drawSide x.2 I f h
    let ν := readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 x.2 h.2.2.1 h.2.2.2.1).family
    have hv (a : Pair .d2 L) : emptySample K θ q I a Q ≤ H := by
      unfold emptySample
      have sub := (Finset.filter_subset (fun y => a.eEmpty θ Iᶜ (K.large y))
        (cubeEmptyShellCells K q I Q)).trans (cubeEmptyShellCells_subset_cubeActiveCells hw K q I Q)
      have hd := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card sub)).trans ht
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
      change w^1 * (cap * (((q:ℝ)/R)/w)^1) = cap * ((q:ℝ)/R)
      rw [pow_one,pow_one,mul_left_comm,mul_div_cancel₀ _ hw'.ne']
    change (∫ ω, r.mass ω * emptySample K θ q I (r.pair ω) Q ∂ν) ≤ H
    obtain ⟨hin,hunit⟩ := r.normal one_pos
    refine (integral_mono_of_nonneg
      (Eventually.of_forall fun ω => mul_nonneg (nsqSide_nonneg (r.f ω))
        (emptySample_nonneg hw'.le K θ q I (r.pair ω) Q)) (hin.mul_const H)
      (Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left (hv (r.pair ω))
        (nsqSide_nonneg (r.f ω)))).trans_eq ?_
    rw [integral_mul_const,hunit,one_mul]
  · exact hH


lemma labelBad_nonneg (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Family (Fin n) L) (Q : Sites .d2 L) : 0 ≤ labelBad p l q K τ η f Q := by
  unfold labelBad Planar.measured Planar.labelMean Law.mean
  refine Finset.sum_nonneg fun P _ => mul_nonneg (Law.nonnegative _ _) ?_
  refine integral_nonneg fun ω => mul_nonneg (Finset.sum_nonneg fun _ _ =>
    partSpinLabelWeight_nonneg _ _ _) ?_
  simp only [Bool.false_eq_true,ite_false,Outside.untruncBadCharge]
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · exact add_nonneg zero_le_one (Pair.localTrace_nonneg ..)
  exact le_rfl

lemma labelEmpty_nonneg (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Family (Fin n) L) (Q : Sites .d2 L) : 0 ≤ labelEmpty p l q K τ η f Q := by
  unfold labelEmpty Planar.measured Planar.labelMean Law.mean
  refine Finset.sum_nonneg fun P _ => mul_nonneg (Law.nonnegative _ _) ?_
  refine integral_nonneg fun ω => mul_nonneg (Finset.sum_nonneg fun _ _ =>
    partSpinLabelWeight_nonneg _ _ _) ?_
  simp only [ite_true,Outside.untruncEmptyVolume]
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · unfold vol
    exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  exact le_rfl

lemma familyExcess_nonneg (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (f : Family (Fin n) L) (Q : Sites .d2 L) : 0 ≤ familyExcess p l q W R f Q :=
  Finset.sum_nonneg fun _ _ => D_pos_physC_nonneg ..

lemma familyFive_eq (R : ℝ) (q : ℕ) (f : Family (Fin n) L) (Q : Sites .d2 L) :
    familyFive R q f Q = R^2 * kinetic .d2 (Absorb.fiveCube .d2 L q Q) f := by
  unfold familyFive cubeKineticC
  rw [← Finset.mul_sum,Coherent.kinetic_register]

def gamma (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (τ η C₂ : ℝ) (f : Family (Fin n) L) (Q : Sites .d2 L) :=
  labelBad p l q K τ η f Q + max 0 (familyFive R q f Q - C₂*((q:ℝ)/R)^2) +
    familyExcess p₁ l₁ q W R f Q

open PlanarStrip

def firstArea (a c C C₂ : ℝ) := Cube.area a c (2*C*(1+massCoeff)*(C₂+1))
def firstHigh (a c b C w c₀ F G : ℝ) :=
  Cube.excess a c b (2*C*(1+massCoeff)+C*w/c₀) F G cap

def hot (q p l kc : ℕ) [NeZero p] (K : Cells .d2 L R w) (ς ζ θ a c b : ℝ)
    (O : Region .d2 L) (Q : Sites .d2 L) (f : Family (Fin n) L) (x : Placement L q p l) :=
  hotCharge ((q:ℝ)/R) w a c b (strip ς ζ R kc O Q f x) (bad K θ O Q f x) (empty K θ O Q f x)

lemma first_mean (hq : 2 ≤ q) (hL : 5*q ≤ L) (hw : 24 ≤ w)
    (hr : 2 ≤ R) (hr' : CrudeApply.occR .d2 ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hz : ζ = c₀/w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (h₂ : 0 ≤ C₂) (hf : nsq f = 1)
    (hπ : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O))
    (hv : 0 ≤ labelEmpty p l q K τ η f Q)
    (ht : StripPrice hq p p₁ l l₁ kc W ς ζ R C O Q f)
    (hl : LabelPrice hq p l K τ η θ E F G O Q f) :
    let s := (q:ℝ)/R
    (section8JointLaw2D hq p l).mean (hot q p l kc K ς ζ θ a c b O Q f) ≤
      firstArea a c C C₂/w*s + (c*E)/s*labelEmpty p l q K τ η f Q +
      firstHigh a c b C w c₀ F G/s*min (gamma p p₁ l l₁ q W K τ η C₂ f Q) (s^2) := by
  intro s
  have hw0 : 0 < w := by linarith
  have hR : 0 < R := by linarith
  have hs1 : 1 ≤ s := by unfold s; linarith only [hs,hw]
  have h6 : 6*w*R ≤ q := by linarith only [(le_div_iff₀ hR).mp hs,mul_pos hw0 hR]
  have hz0 : 0 ≤ ζ := hz.symm ▸ (div_pos hc₀ hw0).le
  have hm : 0 ≤ massCoeff := by
    have := CrudeApply.occC_pos .d2
    unfold massCoeff
    positivity
  let X := max 0 (familyFive R q f Q - C₂*s^2) + familyExcess p₁ l₁ q W R f Q
  have hD := familyExcess_nonneg p₁ l₁ q W R f Q
  have hX : 0 ≤ X := add_nonneg (le_max_left _ _) hD
  have hx := first_bound (by omega : 0 < q) hL hr' hs1 (by linarith : 1 ≤ w)
    hc₀ hc₁ hz hz0 le_rfl hC h₂ Q (familyExcess p₁ l₁ q W R f Q) hf
  dsimp only at hx
  rw [max_eq_right hD,← familyFive_eq] at hx
  have hQ := ht.trans hx
  have hV := empty_cap (K := K) (θ := θ) (f := f) (Q := Q) hq (by linarith : 1 ≤ w)
    hr (by omega) h6 hπ
  have hβ := labelBad_nonneg p l q K τ η f Q
  have hy := Cube.mean_charge .d2 (section8JointLaw2D hq p l)
    (Q := strip ς ζ R kc O Q f) (B := bad K θ O Q f) (V := empty K θ O Q f)
    (zero_lt_one.trans_le hs1) hw0 ha hc hb
    (by positivity : 0 ≤ 2*C*(1+massCoeff)*(C₂+1)) hE cap_pos hv hβ hX
    (fun i _ => mul_nonneg (sq_nonneg _) (stripSum_nn ..))
    (fun i _ => nonneg_bad ..)
    (by simpa only [Dim.toNat,Nat.reduceSub,pow_one] using hV)
    (D := 2*C*(1+massCoeff)+C*w/c₀) (F := F) (G := G)
    (by simp only [Dim.toNat,Nat.reduceSub,pow_one]; exact hQ) hl.1 hl.2
  unfold hot
  simpa only [Cube.charge,hotCharge,Dim.toNat,Nat.reduceSub,pow_one,firstArea,firstHigh,
    gamma,X,add_assoc,s] using hy

end PlanarCost

end ExactHubbard.Coherent
