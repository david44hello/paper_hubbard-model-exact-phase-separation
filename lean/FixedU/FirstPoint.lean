-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CubeCharge
public import FixedU.ProjectedPrices
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open FullCharge GluePrice HotCubes CrudeApply.Strip MeasureTheory
open scoped Classical

namespace Marginal.Cube
variable {d : Dim} {L : ℕ} [NeZero L] {R w C₀ ε : ℝ}

/- Adapted from [J] HotBill. The removal cost now includes the energy
of each term of the perturbation touching the modified sites. -/
def slopeCap (d : Dim) := kappaConst d + 1
def interiorRate (d : Dim) (C₀ ε : ℝ) := JointHotCut.areaCost d (slopeCap d) + hotArea d C₀ ε
def hotRate (d : Dim) (C₀ : ℝ) := max 0 (interiorRate d C₀ 1 + ForcedFull.totalHotFactor d 24)
def coldRate (d : Dim) := max (max 1 (2 * nearConst d)) (max (totalAreaFactor d 24)
  (FullKeepMany.shellFactor d 24))

lemma coldRate_one : 1 ≤ coldRate d := (le_max_left _ _).trans (le_max_left _ _)
lemma coldRate_area : totalAreaFactor d 24 ≤ coldRate d :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma coldRate_empty : FullKeepMany.shellFactor d 24 ≤ coldRate d :=
  (le_max_right _ _).trans (le_max_right _ _)

def cellBill (d : Dim) (R w ς ζ : ℝ) (q : ℕ) (O : Region d L) (Q B V : Sites d L → ℝ) : ℝ :=
  let H := hotCubes d q R O Q B
  let s := (q:ℝ)/R
  (∑ z ∈ H, (ForcedFull.totalHotFactor d 24 * s^(d.toNat-1) +
        FullKeepMany.shellFactor d 24 * V z)) +
    ∑ z ∈ surfaceCubes d q O \ H,
      (totalAreaFactor d 24 / w * s^(d.toNat-1) +
        FullKeepMany.shellFactor d 24 * V z +
        totalBadFactor d w ς ζ 24 * B z)

def stripBill (d : Dim) (C₀ ε : ℝ) (R : ℝ) (q : ℕ) (O : Region d L) (Q B : Sites d L → ℝ) : ℝ :=
  interiorRate d C₀ ε * ((q:ℝ)/R)^(d.toNat-1) * (hotCubes d q R O Q B).card +
    R^2 * (2 * nearConst d * ∑ z ∈ coldCubes d q R O Q B, Q z)

lemma hot_bill (he : ε ≤ 1) (hR : 0 < R) (hw : 0 < w) (q : ℕ) (O : Region d L)
    (Q B V : Sites d L → ℝ) (hQ : ∀ z, 0 ≤ Q z) (hV : ∀ z, 0 ≤ V z)
    (ς ζ : ℝ) :
    stripBill d C₀ ε R q O Q B + cellBill d R w ς ζ q O Q B V ≤
      ∑ z ∈ surfaceCubes d q O, charge d ((q:ℝ)/R) w (hotRate d C₀) (coldRate d)
        (totalBadFactor d w ς ζ 24) (R^2 * Q z) (B z) (V z) := by
  let H := hotCubes d q R O Q B
  let X := surfaceCubes d q O
  let s := (q:ℝ)/R
  have hh : H ⊆ X := hotCubes_subset_surfaceCubes ..
  have hcold : coldCubes d q R O Q B = X \ H := by
    ext z
    simp [coldCubes,X,H,HotCubes.hotCubes]
    tauto
  have hot : interiorRate d C₀ ε*s^(d.toNat-1)*H.card = ∑ _ ∈ H, interiorRate d C₀ ε*s^(d.toNat-1) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  unfold stripBill cellBill
  dsimp only
  rw [hcold,hot,Finset.mul_sum,Finset.mul_sum,add_add_add_comm,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.sum_sdiff hh,add_comm]
  refine add_le_add (Finset.sum_le_sum fun z hz => ?_) (Finset.sum_le_sum fun z hz => ?_)
  · have ht : ((q:ℝ)/R)^(d.toNat-1) < R^2*Q z + B z := (Finset.mem_filter.mp hz).2
    rw [charge,ite_eq_left ht]
    have ha := mul_le_mul_of_nonneg_right (show interiorRate d C₀ ε + ForcedFull.totalHotFactor d 24 ≤
      hotRate d C₀ from (add_le_add (by
        unfold interiorRate hotArea
        have hn : 0 ≤ hotSlabVolConst d := by unfold hotSlabVolConst; positivity
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by unfold clipCost; linarith only [he]) hn) (by positivity))) le_rfl).trans (le_max_right _ _))
        (pow_nonneg (show 0 ≤ s by unfold s; positivity) (d.toNat-1))
    have hb := mul_le_mul_of_nonneg_right (coldRate_empty (d := d)) (hV z)
    have hn := mul_nonneg (div_nonneg (zero_le_one.trans (coldRate_one (d := d))) hw.le) (pow_nonneg (show 0 ≤ s by unfold s; positivity) (d.toNat-1))
    unfold s at *
    linarith only [ha,hb,hn]
  · obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp hz
    have ht : ¬ ((q:ℝ)/R)^(d.toNat-1) < R^2*Q z + B z :=
      fun h => hz' (Finset.mem_filter.mpr ⟨hz,h⟩)
    rw [charge,ite_eq_right ht]
    have ha := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (coldRate_area (d := d)) hw.le)
      (pow_nonneg (show 0 ≤ s by unfold s; positivity) (d.toNat-1))
    have hb := mul_le_mul_of_nonneg_right (coldRate_empty (d := d)) (hV z)
    have hc := mul_le_mul_of_nonneg_right (show 2 * nearConst d ≤ coldRate d from
      (le_max_right _ _).trans (le_max_left _ _)) (mul_nonneg (sq_nonneg R) (hQ z))
    unfold s at *
    linarith only [ha,hb,hc]


theorem first_point {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ℝ} {I : Region d L}
    {P : Finset (Region d L)} {n : ℕ} (s : Side I τ P ι (Fin n)) (K : Cells d L R w)
    (O : Region d L) (he : ε ≤ 1) (hr : 0 < R) (hw : 0 < w) (ς ζ η : ℝ) (q kc : ℕ) :
    firstCharge s K O C₀ ε ς ζ η q kc ≤
      ∑ z ∈ surfaceCubes d q O, charge d ((q:ℝ)/R) w (hotRate d C₀) (coldRate d)
        (totalBadFactor d w ς ζ 24) (R^2 * qCube s R ζ ς kc q z) (badCharge s K η q z)
        (cubeV (readMeasure I τ P ι) s.mass K η q I s.pair z) :=
  hot_bill he hr hw q O _ _ _ (fun _ => qCube_nn ..)
    (fun _ => cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw.le ..) ς ζ

end Marginal.Cube

end FixedU
