-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.FirstSum
public import ExactHubbard.ThinArea
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU.Selected

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open CellSurface FullCharge HotCubes CrudeApply WeakExchange.Geometry GlueAverage
open scoped Classical

open Marginal (amplitudes_unit firstCharge amplitudes)
open Marginal.Cube (first_point coldRate hotRate)
open ReadingMatch.Restricted
variable {L n j q m l : ℕ} [NeZero L] {R w η η' τ ς ζ C₀ ε : ℝ}
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}

def firstCost (T : Choice .d3 L m l) (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (C₀ ε ς ζ η τ : ℝ) (hg : ∀ η, g η * g η = 1) (ψ : Recorded .d3 L n)
    (z : Draw .d3 L q m l) (hi : (left O z).Nonempty) :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let s := thinSide (ExteriorBoxes.snapped hv O (shiftToSite z.1.1) z.1.2 hi) (T z.1.2) τ (amplitudes_unit hg ψ)
  firstCharge s K O C₀ ε ς ζ η q (Crude.dyadicCutoff ς ζ R)

theorem first_cost_le (T : Choice .d3 L m l) (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (hg : ∀ η, g η * g η = 1) (ψ : Recorded .d3 L n)
    (z : Draw .d3 L q m l) (hi : (left O z).Nonempty)
    (he : ε ≤ 1) (hr : 0 < R) (hw : 0 < w) (hl : 5 ≤ l) (hL : 2*l ≤ L)
    (hd : 2^Crude.dyadicCutoff ς ζ R ∣ L) (hς : 0 < ς) (hs : ς < 1) (t : V .d3 L) :
    firstCost T hp K O C₀ ε ς ζ η τ hg ψ z hi ≤
      cost T (validCellParams_iff_cellParams.mpr hp) K O τ η ς ζ (hotRate .d3 C₀)
        (coldRate .d3) (totalBadFactor .d3 w ς ζ 24) (amplitudes_unit hg ψ) z t := by
  let hv := validCellParams_iff_cellParams.mpr hp
  let hf := amplitudes_unit hg ψ
  let s := thinSide (ExteriorBoxes.snapped hv O (shiftToSite z.1.1) z.1.2 hi) (T z.1.2) τ hf
  refine (first_point (C₀ := C₀) s K O he hr hw ς ζ η q (Crude.dyadicCutoff ς ζ R)).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : R^2 * CrudeApply.Strip.qCube s R ζ ς (Crude.dyadicCutoff ς ζ R) q x =
      strip T hv O x ς ζ R τ (amplitudes g ψ.ψ) z.1 :=
    congrArg (R^2 * ·) (CrudeApply.Strip.qCube_eq s
      (side_index hv O z.1 hi) (exterior hv O z.1) _ hl (partition hv _ hL _) hd hς hs ζ R q x)
  rw [heq]
  unfold bad empty
  dsimp only
  rw [dite_eq_left (show (inside O z.1).Nonempty from hi),
      dite_eq_left (show (inside O z.1).Nonempty from hi)]
  rfl

end FixedU.Selected
