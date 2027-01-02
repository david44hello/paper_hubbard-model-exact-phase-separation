-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SplitMean
public import FixedU.RefCost
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
namespace Marginal.Reference
variable {L m q l h T k j : ℕ} [NeZero L] {M R w C Cang ς ζ τ η η' ε C₀ μ : ℝ}
    {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
    {O : Region .d3 L}

open RefCells

def stripRate (ς C : ℝ) := SecondCrude.stripConstant 2 (referenceAngle ς) ς C

variable {b : ℝ}

set_option maxHeartbeats 2100000 in
/-- The second side contributes only an area price once we have
controlled its bad fraction. -/
theorem surface_bound (hb : 0 < b) (hηb : η ≤ b * rhoStarConst .d3 / 2) {C₂ : ℝ}
    (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 8 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂)
    (he : 0 < η') (he' : 2*η' < rhoStarConst .d3)
    (hη : 0 < η) (hη' : 2*η ≤ cellsEta0 .d3 w η')
    (hC : 0 ≤ C) (heps : ε ≤ 1) (C₀ : ℝ) :
    let a := Cube.hotRate .d3 C₀
    let c := Cube.coldRate .d3
    let H := totalBadFactor .d3 w ς ζ 24
    ∀ᶠ R : ℝ in atTop,
    let l := Exterior.side R
    ∀ {L q m k j : ℕ} [NeZero L] {S : Region .d3 L} {μ : ℝ}
      {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
      (hg : IsLocalGauge (torusGraph 3 L) g) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
      (ψ : Recorded .d3 L k) (φ : Recorded .d3 L j) (hq : 2 ≤ q) (hp : CellParams L m l)
      (K K' : Cells .d3 L R w) (_G : Grid .d3 L q),
      K'.k ∣ q → K'.offset = 0 →
      DrawScales .d3 L q l R w ς ζ η' μ (dyadicCutoff ς ζ R) →
      S ⊆ corners .d3 L q → CorrectPeriod R (ς*ζ) q →
      load R Finset.univ g φ ≤ C * vol .d3 R (Finset.univ : Region .d3 L) →
      let O := S.biUnion (cube q)
      let hv := validCellParams_iff_cellParams.mpr hp
      let f := amplitudes g ψ.ψ
      let F := ensemble g hu φ
      ∀ n : ℝ, (1-9*b) * rhoStarConst .d3 ≤ n →
      (∀ Y : Region .d3 L, (Outside.unifSiteLaw .d3 L).mean (fun t => occupation .d3 Y (F t)) =
        vol .d3 R Y * n) →
      surfaceMean q O (badFraction hv hτ q K' η F) ≤ RefCells.tolerance .d3 w b η ς ζ →
      O.Nonempty →
      ∀ hn : ∀ z : Draw .d3 L q m l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty,
      meanCharge hq hp K K' O C₀ ε ς ζ η' τ hg.sq_one hu ψ φ hn ≤
        firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
          (Cube.defectRate a c H ς w η) O (recordEmpty hv hτ q K η f)
          (fun z => recordBeta hv hτ q K η f z + Cube.surplus R C₂ q f z) +
        (stripRate ς C / w + areaCharge .d3 w b) * area q R O := by
  intro a c H
  filter_upwards [averaged hτ hς hpath hshell hz (by linarith : 4 ≤ w)
    hzw h₂ he he' hη hη' hC heps C₀] with R h
  intro l L q m k j _ S μ g u hg hu ψ φ hq hp K K' G hk hoff D hS hper hφ O hv f F n hn ho hB hne hj
  have h₁ := h hg hu ψ φ hq hp K K' G D hS hper hφ hne hj
  have hF : ∀ t, nsq (F t) = 1 := fun t => amplitudes_unit (d := .d3) (L := L) (g := g) hg.sq_one (φ.shift hu t)
  have h₂ := price_bound hq G hv hS K' hk hoff hw D.spin.hR D.geometry.2.1
    D.scale hτ he he' hη hη' hb hηb hF ho hn ς ζ hB (fun z => (hj z).2)
  rw [add_mul (stripRate ς C / w),← add_assoc]
  exact h₁.trans (add_le_add le_rfl h₂)

end Marginal.Reference

end FixedU
