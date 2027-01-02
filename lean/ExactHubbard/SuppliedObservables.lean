-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PhysicalRead
public import ExactHubbard.SuppliedScales
public import ExactHubbard.EndRegions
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

open FixedU.Marginal FixedU.Marginal.Reference FixedU.Marginal.RefCells
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
open Join GluePrice Restore
variable {C C₀ b w ς ζ τ η η' C₂ U ε : ℝ}

variable {L q m l n j : ℕ} [NeZero L] [NeZero m] {R : ℝ}
  (hp : CellParams L m l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
  (K : Cells .d3 L R w) (O : Region .d3 L) (hτ : 0 < τ) (η : ℝ)
  (g : TJConf (V .d3 L) → ℝ) {u : V .d3 L → Occupation .d3 L → ℝ}
  (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))

def fullStat (ψ : Recorded .d3 L n) (z : V .d3 L) (e : Bool) :=
  Cubic.readMeanC hp hl hq O (fun _ => Finset.univ) K hτ η (ψ.waves g)
    (enlarged .d3 L q z) e

theorem fullStat_eq (ψ : Recorded .d3 L n) (z : V .d3 L) (e : Bool) :
    fullStat hp hl hq K O hτ η g ψ z e =
    let hv := validCellParams_iff_cellParams.mpr hp
    let Y := amplitudes g (numbered ψ).ψ
    if e then recordEmpty hv hτ q K η Y z else recordBeta hv hτ q K η Y z := by
  rw [fullStat,← read_resolution]
  exact read_all hp hl hq O K hτ η (amplitudes g (numbered ψ).ψ) z e

def translatedStat (φ : Recorded .d3 L j) (z : V .d3 L) (e : Bool) :=
  (Outside.unifSiteLaw .d3 L).mean fun t =>
    fullStat hp hl hq K O hτ η g (φ.shift hu t) z e / vol .d3 R (enlarged .d3 L q z)

lemma translatedStat_zero (φ : Recorded .d3 L j) (e : Bool) :
    translatedStat hp hl hq K O hτ η g hu φ 0 e =
      Cubic.meanRef hp hl hq O K hτ η g u φ e := rfl

lemma translatedStat_eq (φ : Recorded .d3 L j) (z : V .d3 L) (e : Bool) :
    translatedStat hp hl hq K O hτ η g hu φ z e =
    let hv := validCellParams_iff_cellParams.mpr hp
    let F := ensemble g hu (numbered φ)
    if e then emptyFraction hv hτ q K η F z else badFraction hv hτ q K η F z := by
  cases e <;>
    simp only [translatedStat,fullStat_eq,Recorded.shift,← numbered_moved, Bool.false_eq_true,
       ite_false,ite_true] <;> rfl

lemma surplus_eq (ψ : Recorded .d3 L n) (z : V .d3 L) (C₂ R : ℝ) (q : ℕ) :
    Cube.surplus R C₂ q (amplitudes g (numbered ψ).ψ) z =
      max 0 (R^2 * (∑ i, kinetic .d3 (enlarged .d3 L q z) (ψ.waves g i)) - C₂*((q:ℝ)/R)^3) := by
  rw [Cube.surplus,max_comm,← number_kinetic]
  rw [← kinetic_register]
  rfl

end ExactHubbard.Coherent
