-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SurfaceAverage
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange
open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory

variable {d : Dim} {L n k j q b l : ℕ} [NeZero L] {R w : ℝ}
    {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}

abbrev Recorded.shift (φ : Recorded d L n) (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (t : V d L) :=
  ExactHubbard.Coherent.movedRecord φ (hu t)

namespace Marginal

def amplitudes (g : TJConf (V d L) → ℝ) (ψ : Fin n → Vec d L)
    (η : TJConf (V d L)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => LocalGauge.gauged g (ψ i) η

lemma amplitudes_unit (hg : ∀ x, g x * g x = 1) (ψ : Recorded d L n) :
    nsq (amplitudes g ψ.ψ) = 1 :=
  ExactHubbard.Coherent.projected_unit hg ψ

export ExactHubbard.Coherent (hotArea clipCost clipRate firstCharge priceAfterCut
  kinetic_register occupation_register singlets_register surface_register)

def drawCharge (hp : CellParams L b l) (K K' : Cells d L R w) (O : Region d L)
    (C₀ ε ς ζ η τ : ℝ) (hg : ∀ η, g η * g η = 1) (ψ : Recorded d L k)
    (φ : Recorded d L j) (z : Draw d L q b l)
    (hi : (left O z).Nonempty) (hb : (right (gap R w) O z).Nonempty) :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let v : Sites d L := shiftToSite z.1.1
  let A := ExteriorBoxes.snapped hv O v z.1.2 hi
  let A' := ExteriorBoxes.snapped hv (outerSet (gap R w) O) v z.2 hb
  let s := A.side τ (amplitudes_unit hg ψ)
  let r := A'.side τ (amplitudes_unit hg φ)
  let kc := Crude.dyadicCutoff ς ζ R
  firstCharge s K O C₀ ε ς ζ η q kc + sideBudget r K' O ς ζ η 24 q kc

def meanCharge (hq : 2 ≤ q) (hp : CellParams L b l) (K K' : Cells d L R w)
    (O : Region d L) (C₀ ε ς ζ η τ : ℝ) (hg : ∀ η, g η * g η = 1)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (ψ : Recorded d L k) (φ : Recorded d L j)
    (hn : ∀ z : Draw d L q b l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) :=
  (draws d L hq b l).mean fun z =>
    (Outside.unifSiteLaw d L).mean fun t =>
      drawCharge hp K K' O C₀ ε ς ζ η τ hg ψ (φ.shift hu t) z (hn z).1 (hn z).2

end Marginal
end FixedU
