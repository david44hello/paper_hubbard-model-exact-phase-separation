-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SplitPoint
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

lemma avg_add (hq : 2 ≤ q) (f k : Draw .d3 L q m l → Sites .d3 L → ℝ) :
    avg hq (fun z t => f z t + k z t) = avg hq f + avg hq k := by
  simp only [avg,Law.mean_add]

lemma avg_sum (hq : 2 ≤ q) (X : Region .d3 L)
    (f : Sites .d3 L → Draw .d3 L q m l → Sites .d3 L → ℝ) :
    avg hq (fun a t => ∑ x ∈ X, f x a t) = ∑ x ∈ X, avg hq (f x) := by
  simp only [avg,Law.mean_sum]

set_option maxHeartbeats 2100000 in
/-- On the cubic lattice, all first-side terms are now in the complete
reading and three-cube kinetic surplus. Only the reference cell prices
still use the second snapped measurement. -/
theorem averaged {C₂ : ℝ}
    (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 4 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂)
    (he : 0 < η') (he' : 2*η' < rhoStarConst .d3)
    (hη : 0 < η) (hη' : 2*η ≤ cellsEta0 .d3 w η')
    (hC : 0 ≤ C) (heps : ε ≤ 1) (C₀ : ℝ) :
    let a := Cube.hotRate .d3 C₀
    let c := Cube.coldRate .d3
    let b := totalBadFactor .d3 w ς ζ 24
    ∀ᶠ R : ℝ in atTop,
    let l := Exterior.side R
    ∀ {L q m k j : ℕ} [NeZero L] {S : Region .d3 L} {μ : ℝ}
      {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
      (hg : IsLocalGauge (torusGraph 3 L) g) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
      (ψ : Recorded .d3 L k) (φ : Recorded .d3 L j) (hq : 2 ≤ q) (hp : CellParams L m l)
      (K K' : Cells .d3 L R w) (_G : Grid .d3 L q),
      DrawScales .d3 L q l R w ς ζ η' μ (dyadicCutoff ς ζ R) →
      S ⊆ corners .d3 L q → CorrectPeriod R (ς*ζ) q →
      load R Finset.univ g φ ≤ C * vol .d3 R (Finset.univ : Region .d3 L) →
      let O := S.biUnion (cube q)
      let hv := validCellParams_iff_cellParams.mpr hp
      let f := amplitudes g ψ.ψ
      O.Nonempty →
      ∀ hn : ∀ z : Draw .d3 L q m l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty,
      meanCharge hq hp K K' O C₀ ε ς ζ η' τ hg.sq_one hu ψ φ hn ≤
        firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
          (Cube.defectRate a c b ς w η) O (recordEmpty hv hτ q K η f)
          (fun z => recordBeta hv hτ q K η f z + Cube.surplus R C₂ q f z) +
        SecondCrude.stripConstant 2 (referenceAngle ς) ς C / w * area q R O +
        avg hq (cellSum hp K' O τ ς ζ η' hg.sq_one hu φ (fun z => (hn z).2)) := by
  intro a c b
  have ha : 0 ≤ a := le_max_left _ _
  have hc : 0 ≤ c := zero_le_one.trans Cube.coldRate_one
  have hb : 0 ≤ b := (totalBadFactor_pos .d3 (by linarith : 0 < w) (by norm_num : (0:ℝ) ≤ 24) ς ζ).le
  filter_upwards [Cube.averaged hτ hς hpath hshell hz (by linarith) hzw h₂ he he' hη hη' ha hc hb,
    reference_strip hτ hς hpath hshell hz hw hzw hC] with R h₁ h₂'
  intro l L q m k j _ S μ g u hg hu ψ φ hq hp K K' G D hS hper hφ O hv f ho hn
  have hfirst := h₁ hq hv G K D.geometry.2.1 hS hper D.scale D.size (amplitudes_unit (d := .d3) (L := L) (g := g) hg.sq_one ψ) ho
  let F : Batch L j := fun t => amplitudes g (φ.shift hu t).ψ
  let X := Cube.cost (q := q) hv K O τ η' ς ζ a c b (amplitudes_unit (d := .d3) (L := L) (g := g) hg.sq_one ψ)
  let Y := fun x (z : Draw .d3 L q m l) => strip hv (gap R w) O x ς ζ R τ F (SecondCrude.sample z)
  let Z := cellSum hp K' O τ ς ζ η' hg.sq_one hu φ (fun z => (hn z).2)
  have hside : avg hq (fun z t => ∑ x ∈ surfaceCubes .d3 q O, Y x z t) ≤
      SecondCrude.stripConstant 2 (referenceAngle ς) ς C / w * area q R O := by
    rw [avg_sum hq _ Y]
    let A := SecondCrude.stripConstant 2 (referenceAngle ς) ς C / w
    refine (Finset.sum_le_sum (g := fun _ => A * ((q:ℝ)/R)^2) (fun x hx =>
      h₂' hg hu φ hq hp hS (Finset.mem_filter.mp hx).1 D.divides hper D.scale hφ)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,area]
    exact mul_left_comm ((surfaceCubes .d3 q O).card:ℝ) A (((q:ℝ)/R)^2)
  let V := fun z t => ∑ x ∈ surfaceCubes .d3 q O, Y x z t
  refine le_trans (b := avg hq (fun z t => X z t + V z t + Z z t)) ?_ ?_
  · exact Law.mean_le _ fun z hweight => Law.mean_le _ fun t _ =>
      split_point hτ heps hq hp K K' D hS hg.sq_one hu ψ φ hn z hweight t
  rw [avg_add,avg_add]
  exact add_le_add (add_le_add hfirst hside) le_rfl

end Marginal.Reference

end FixedU
