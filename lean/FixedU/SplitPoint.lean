-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReferenceArea
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
namespace Marginal.Reference
variable {L m q l h T k j : ℕ} [NeZero L] {M R w C Cang ς ζ τ η ε C₀ μ : ℝ}
    {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
    {O : Region .d3 L}

def cellSum (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ ς ζ η : ℝ) (hg : ∀ η, g η * g η = 1)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)) (φ : Recorded .d3 L j)
    (hn : ∀ z : Draw .d3 L q m l, (right (gap R w) O z).Nonempty)
    (z : Draw .d3 L q m l) (t : Sites .d3 L) :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let B := outerSet (gap R w) O
  let r := primary hv B (SecondCrude.sample z) τ (amplitudes_unit hg (φ.shift hu t)) (hn z)
  ∑ x ∈ surfaceCubes .d3 q O, cubePrice r K q η ς ζ 24 x

set_option maxHeartbeats 1000000 in
lemma split_point (hτ : 0 < τ) (he : ε ≤ 1) (hq : 2 ≤ q)
    (hp : CellParams L m l) (K K' : Cells .d3 L R w)
    (D : DrawScales .d3 L q l R w ς ζ η μ (dyadicCutoff ς ζ R))
    {S : Region .d3 L} (hS : S ⊆ corners .d3 L q)
    (hg : ∀ η, g η * g η = 1) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (ψ : Recorded .d3 L k) (φ : Recorded .d3 L j) :
    let O := S.biUnion (cube q)
    let hv := validCellParams_iff_cellParams.mpr hp
    let F : Batch L j := fun t => amplitudes g (φ.shift hu t).ψ
    ∀ (hn : ∀ z : Draw .d3 L q m l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
    (z : Draw .d3 L q m l), 0 < (draws .d3 L hq m l).weight z → ∀ t,
    drawCharge hp K K' O C₀ ε ς ζ η τ hg ψ (φ.shift hu t) z (hn z).1 (hn z).2 ≤
      Cube.cost hv K O τ η ς ζ (Cube.hotRate .d3 C₀) (Cube.coldRate .d3)
          (totalBadFactor .d3 w ς ζ 24) (amplitudes_unit hg ψ) z t +
        (∑ x ∈ surfaceCubes .d3 q O, strip hv (gap R w) O x ς ζ R τ F (SecondCrude.sample z) t) +
        cellSum hp K' O τ ς ζ η hg hu φ (fun a => (hn a).2) z t := by
  intro O hv F hn z hz t
  obtain ⟨hl,hlR,_,hsize,_⟩ := D.geometry
  have hL : 2*l ≤ L := by omega
  have hr := zero_lt_one.trans_le D.spin.hR
  have hw := D.spin.hw
  have h₁ := Cube.first_cost_le (C₀ := C₀) (η := η) (τ := τ) hp K O hg ψ z (hn z).1 he hr
    (by linarith : 0 < w) hl hL (show 2^dyadicCutoff ς ζ R ∣ L from D.spin.divides)
    D.spin.hς D.spin.small t
  obtain ⟨_,_,hloc⟩ := (draw_surfaces hq hp D.divides D.spin.hR
    (by linarith only [hw]) hlR D.scale hS z hz).2
  let U := outerSet (gap R w) O
  let a := SecondCrude.sample z
  have hi : (inside U a).Nonempty := (hn z).2
  let hf := amplitudes_unit hg (φ.shift hu t)
  let r := primary hv U a τ hf hi
  have hc := primary_cell hv a τ hf hi
  have hpart := partition hv a.2 hL (boxes U a)
  have hstrip := CrudeApply.Strip.strip_average (by omega : 0 < q) D.divides hr
    (by nlinarith only [hw,D.spin.hR] : 1 ≤ 10*w*R)
    (by linarith only [D.spin.narrow,hw] : 4*ζ ≤ 10*w) hloc r hc (CrudeApply.exterior hv U a)
    hl hpart D.spin.divides D.spin.hς D.spin.small hτ
  rw [integral_const_mul] at hstrip
  rw [add_assoc]
  refine add_le_add h₁ (add_le_add (hstrip.trans_eq ?_) le_rfl)
  refine Finset.sum_congr rfl fun x _ => ?_
  exact CrudeApply.Strip.primary_q_eq hv hf a hi hl hL D.spin.divides D.spin.hς D.spin.small τ x

end Marginal.Reference

end FixedU
