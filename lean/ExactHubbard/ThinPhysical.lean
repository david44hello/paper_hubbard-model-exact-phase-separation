-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinReading
public import ExactHubbard.ThinCost
public import ExactHubbard.FullPrice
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
variable {C C₀ b w ς ζ τ η η' C₂ U ε : ℝ}

variable {L q m l n j : ℕ} [NeZero L] [NeZero m] {R : ℝ}
  (hp : CellParams L m l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
  (K : Cells .d3 L R w) (O : Region .d3 L) (hτ : 0 < τ) (η : ℝ)
  (g : TJConf (V .d3 L) → ℝ) {u : V .d3 L → Occupation .d3 L → ℝ}
  (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))

variable (F : Cubic.Selection L m l)

def chosenStat (ψ : Recorded .d3 L n) (z : V .d3 L) (e : Bool) :=
  Cubic.readMeanC hp hl hq O F K hτ η (ψ.waves g)
    (enlarged .d3 L q z) e

theorem chosenStat_eq (ψ : Recorded .d3 L n) (z : V .d3 L) (e : Bool) :
    chosenStat hp hl hq K O hτ η g F ψ z e =
    let hv := validCellParams_iff_cellParams.mpr hp
    let Y := amplitudes g (numbered ψ).ψ
    if e then Selected.recordEmpty (picked F) hv hτ q K η Y z else Selected.recordBeta (picked F) hv hτ q K η Y z := by
  rw [chosenStat,← read_resolution]
  exact read_selected F hp hl hq O K hτ η (amplitudes g (numbered ψ).ψ) z e

def physicalCost (C C₀ C₂ ς ζ : ℝ) (ψ : Recorded .d3 L n) (φ : Recorded .d3 L j) :=
  let ν := fun e => surfaceMean q O fun z => translatedStat hp hl hq K O hτ η g hu φ z e
  let Y := chosenStat hp hl hq K O hτ η g F ψ
  let γ := fun z => Y z false +
    max 0 (R^2 * (∑ i, kinetic .d3 (enlarged .d3 L q z) (ψ.waves g i)) - C₂*((q:ℝ)/R)^3)
  let a := Cube.hotRate .d3 C₀
  let c := Cube.coldRate .d3
  let H := totalBadFactor .d3 w ς ζ 24
  firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
    (Cube.defectRate a c H ς w η) O (fun z => Y z true) γ +
    stripRate ς C / w * area q R O +
    secondPrice q R w (totalAreaFactor .d3 24) (emptyRate .d3 24)
      (fullBadRate .d3 w η ς ζ 24) (ν true) (ν false) O + (1/w)*area q R O

lemma physicalCost_eq (C C₀ C₂ ς ζ : ℝ) (ψ : Recorded .d3 L n) (φ : Recorded .d3 L j) :
    physicalCost hp hl hq K O hτ η g hu F C C₀ C₂ ς ζ ψ φ =
      surfaceCost (picked F) C C₀ C₂ w ς ζ η R (validCellParams_iff_cellParams.mpr hp) hτ K O g hu ψ φ q := by
  simp only [physicalCost,surfaceCost,translatedStat_eq,chosenStat_eq,surplus_eq,
    Bool.false_eq_true,ite_false,ite_true]

end ExactHubbard.Coherent.Thin
