-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinRegions
public import ExactHubbard.CubicRates
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent.Thin

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open FixedU.Marginal FixedU.Marginal.Reference FixedU.Marginal.RefCells
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
open Join GluePrice Restore
variable {C C₀ b w ς ζ τ η η' C₂ U ε C₁ Cw : ℝ}
variable {L q m l n j : ℕ} [NeZero L] [NeZero m] {R : ℝ}
  (hp : CellParams L m l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
  (K : Cells .d3 L R w) (O : Region .d3 L) (hτ : 0 < τ) (η : ℝ)
  (g : TJConf (V .d3 L) → ℝ) {u : V .d3 L → Occupation .d3 L → ℝ}
  (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))

variable (F : Cubic.Selection L m l)

lemma chosenStat_nonneg (hR : 0 < R) (ψ : Recorded .d3 L n) (z : V .d3 L) (e : Bool) :
    0 ≤ chosenStat hp hl hq K O hτ η g F ψ z e := by
  rw [chosenStat_eq]
  cases e
  · exact Selected.recordBeta_nonneg _ _ _ _ _ _ _ _
  exact Selected.smooth_empty_nonneg _ _ _ _ _ _ _ _ hR

set_option maxHeartbeats 1400000 in
theorem cubic_rates (ht : IsEvenTorusSize L) (hg : IsLocalGauge (torusGraph 3 L) g)
    (hd : q ∣ L) (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (hw : 0 < w)
    (ha : flatRate C C₀ C₂ ς ≤ C₁) (hv : emptyRate .d3 24 ≤ C₁)
    (hx : Cube.coldRate .d3 * Cube.emptyRate .d3 ≤ C₁)
    (hy : varyingRate C₀ w ς ζ η ≤ Cw) (hz : fullBadRate .d3 w η ς ζ 24 ≤ Cw)
    (ψ : Recorded .d3 L n) (φ : Recorded .d3 L j) :
    let s := (q:ℝ)/R
    let X := surfaceCubes .d3 q O
    let Y := chosenStat hp hl hq K O hτ η g F ψ
    let γ := fun z => Y z false +
      max 0 (R^2 * (∑ i, kinetic .d3 (enlarged .d3 L q z) (ψ.waves g i)) - C₂*s^3)
    let ν := Cubic.meanRef hp hl hq O K hτ η g u φ
    physicalCost hp hl hq K O hτ η g hu F C C₀ C₂ ς ζ ψ φ ≤
      (C₁/w+C₁*ν true+Cw*ν false)*s^2*X.card +
      C₁/s*(∑ i ∈ X, Y i true) + Cw/s*(∑ i ∈ X, min (γ i) (s^3)) := by
  intro s X Y γ ν
  obtain ⟨D⟩ := grid_nonempty_of_dvd .d3 L q hd
  let T := translatedStat hp hl hq K O hτ η g hu φ
  have ht' (e : Bool) (i) (hi : i ∈ X) : T i e = ν e :=
    translated_origin ht φ hg hu D K hL hk hK hR hτ hp hl hq O (Finset.mem_filter.mp hi).1 e
  have hp' := chosenStat_nonneg hp hl hq K O hτ η g F hR ψ
  have hn := meanRef_nonneg hp hl hq K O hτ η g hu hR φ
  unfold flatRate at ha
  unfold varyingRate at hy
  exact combine_surface O (fun i => Y i true) γ (fun i => T i true) (fun i => T i false)
    hR hw (hn true) (hn false) (fun i => hp' i true)
    (fun i => add_nonneg (hp' i false) (le_max_left _ _)) (ht' true) (ht' false)
    ha hv hx hy hz

end ExactHubbard.Coherent.Thin
