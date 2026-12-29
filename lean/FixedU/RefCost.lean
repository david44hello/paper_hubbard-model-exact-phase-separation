-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefDensity
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage
namespace Marginal.RefCells
variable {d : Dim} {L q m l k h : ℕ} [NeZero L] {R w τ η η' A ς ζ J b ξ : ℝ}
  {S O : Region d L} {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}


def tolerance (d : Dim) (w b η ς ζ : ℝ) :=
  min (b * rhoStarConst d) ((1/w)/(1 + fullBadRate d w η ς ζ 24))

lemma tolerance_pos (d : Dim) (hw : 0 < w) (hb : 0 < b) (he : 0 < η) (ς ζ : ℝ) :
    0 < tolerance d w b η ς ζ := by
  have := Sec1.rhoStarConst_pos d
  have := fullBadRate_nn (d := d) hw he (by norm_num : (0:ℝ) ≤ 24) ς ζ
  unfold tolerance
  positivity

def areaCharge (d : Dim) (w b : ℝ) :=
  FullCharge.totalAreaFactor d 24/w + emptyRate d 24 * (11*b) + 1/w

set_option maxHeartbeats 1000000 in
theorem price_bound (hq : 2 ≤ q) (D : Grid d L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners d L q) (K : Cells d L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hw : 8 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb' : 2*η' < rhoStarConst d)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 d w η')
    (hb : 0 < b) (hηb : η ≤ b * rhoStarConst d / 2)
    {G : Family d L k} (hg : ∀ t, nsq (G t) = 1) {n : ℝ}
    (ho : ∀ Y : Region d L, (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (G t)) =
      vol d R Y * n) (hn : (1-9*b) * rhoStarConst d ≤ n)
    (ς ζ : ℝ) :
    let O := S.biUnion (cube q)
    surfaceMean q O (badFraction hp hτ q K η G) ≤ tolerance d w b η ς ζ →
    ∀ hj : ∀ a : Draw d L q m l, (right (gap R w) O a).Nonempty,
      avg hq (fun a t =>
        let B := ExteriorBoxes.snapped hp (outerSet (gap R w) O) (shiftToSite a.1.1) a.2 (hj a)
        let r := B.side τ (hg t)
        ∑ z ∈ surfaceCubes d q O, FullCharge.cubePrice r K q η' ς ζ 24 z) ≤
      areaCharge d w b * area q R O := by
  intro O hbad hj
  have hw0 : 0 < w := by linarith
  have hr := zero_lt_one.trans_le hR
  have h24 : (0:ℝ) ≤ 24 := by norm_num
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hbad
  have hE := surface_empty (O := O) D hp K hk hoff hr hw hτ hc.le hg ho hb hηb hn h₁
  refine (mean_cubePrice_sum hq D hp hS K (by linarith) hR hl hs hτ ha hb' hc he hg
    h24 ς ζ hj).trans (mul_le_mul_of_nonneg_right ?_ (area_nonneg q hr O))
  have hc' : 0 ≤ emptyRate d 24 := by
    have := FullKeepMany.shellFactor_pos h24 d
    unfold emptyRate emptyScale
    positivity
  have hnn := fullBadRate_nn (d := d) hw0 hc h24 ς ζ
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hc')) ?_
  refine (mul_le_mul_of_nonneg_left h₂ hnn).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ 1/w by positivity]

end Marginal.RefCells

end FixedU
