-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarGain
public import ExactHubbard.SharpDipole
import Mathlib

@[expose] public section
noncomputable section

/-- A planar coefficient in the analytic interval.
The witness is supplied locally for each value in the interval. -/
class Turning where
  parameter : ℝ
  lower : 0.466 ≤ parameter
  upper : parameter < HubbardPlane.alphaSharp

namespace HubbardPlane
variable [Turning]
def turn : ℝ := Turning.parameter
def transverse : ℝ := 1 - turn
def reserve : ℝ := (alphaSharp-turn)/2
lemma turn_lo : 0.466 ≤ turn := Turning.lower
lemma turn_hi : turn < alphaSharp := Turning.upper
lemma turn_nn : 0 ≤ turn := by linarith only [turn_lo]
lemma sharp_bound : alphaSharp ≤ 0.467 := by
  rw [alphaSharp_eq,div_le_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi-1)]
  linarith only [Real.pi_gt_d4]
lemma turn_one : turn ≤ 1 := by linarith only [turn_hi,sharp_bound]
lemma transverse_nn : 0 ≤ transverse := sub_nonneg.mpr turn_one
lemma reserve_pos : 0 < reserve := half_pos (sub_pos.mpr turn_hi)
end HubbardPlane
