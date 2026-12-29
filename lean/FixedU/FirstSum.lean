-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.FirstArea
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open CellSurface FullCharge HotCubes CrudeApply WeakExchange.Geometry GlueAverage
open scoped Classical

namespace Marginal.Cube
variable {L n j q m l : ℕ} [NeZero L] {R w η η' τ ς ζ C₀ ε : ℝ}
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}

def firstCost (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (C₀ ε ς ζ η τ : ℝ) (hg : ∀ η, g η * g η = 1) (ψ : Recorded .d3 L n)
    (z : Draw .d3 L q m l) (hi : (left O z).Nonempty) :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let s := primary hv O z.1 τ (amplitudes_unit hg ψ) hi
  firstCharge s K O C₀ ε ς ζ η q (Crude.dyadicCutoff ς ζ R)

theorem first_cost_le (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (hg : ∀ η, g η * g η = 1) (ψ : Recorded .d3 L n)
    (z : Draw .d3 L q m l) (hi : (left O z).Nonempty)
    (he : ε ≤ 1) (hr : 0 < R) (hw : 0 < w) (hl : 5 ≤ l) (hL : 2*l ≤ L)
    (hd : 2^Crude.dyadicCutoff ς ζ R ∣ L) (hς : 0 < ς) (hs : ς < 1) (t : V .d3 L) :
    firstCost hp K O C₀ ε ς ζ η τ hg ψ z hi ≤
      cost (validCellParams_iff_cellParams.mpr hp) K O τ η ς ζ (hotRate .d3 C₀)
        (coldRate .d3) (totalBadFactor .d3 w ς ζ 24) (amplitudes_unit hg ψ) z t := by
  let hv := validCellParams_iff_cellParams.mpr hp
  let hf := amplitudes_unit hg ψ
  let s := primary hv O z.1 τ hf hi
  refine (first_point (C₀ := C₀) s K O he hr hw ς ζ η q (Crude.dyadicCutoff ς ζ R)).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq := CrudeApply.Strip.primary_q_eq hv hf z.1
    (show (inside O z.1).Nonempty from hi) hl hL hd hς hs τ x
  change R^2 * CrudeApply.Strip.qCube s R ζ ς (Crude.dyadicCutoff ς ζ R) q x = _ at heq
  rw [heq]
  unfold bad empty
  dsimp only
  rw [dite_eq_left (show (inside O z.1).Nonempty from hi),
      dite_eq_left (show (inside O z.1).Nonempty from hi)]
  rfl

end Marginal.Cube

end FixedU
