-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ChargeScale
public import FixedU.ScaleBound
public import FixedU.TestSide
public import FixedU.NearWindow
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

lemma spatial_mono {C D U ℓ : ℝ} (hle : C ≤ D) (hu : 0 < U) (hl : 0 < ℓ) :
    spatialError C U ℓ ≤ spatialError D U ℓ := by
  have : 0 < remainder U := Real.exp_pos _
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end FixedU
