-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HConvex
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence WeakExchange

/-- The physical canonical Hubbard thermodynamic limit exists for every positive `U`
at all hole densities `δ ∈ [0, 1]` along every sequence of even tori. -/
theorem thermoH (d : Dim) (U : ℝ) (hU : 0 < U) :
    HasLimit d (hubExcess d U) (hubEnergy d U) := by
  have haux := hasLimit_hubLimitAux d hU.le
  intro δ hδ L h hle hL hd
  rw [hubEnergy_eq_aux d hU.le hδ]
  exact haux δ hδ L h hle hL hd

/-- Full canonical thermodynamic package for the repulsive Hubbard excess energy:
convergence along all sequences of even tori, convexity and continuity on `[0, 1]`,
and vanishing at half filling (`δ = 0`). -/
theorem thermodynamicH (d : Dim) {U : ℝ} (hU : 0 < U) :
    HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      ConvexOn ℝ (Set.Icc 0 1) (hubEnergy d U) ∧
      ContinuousOn (hubEnergy d U) (Set.Icc 0 1) ∧
      hubEnergy d U 0 = 0 := by
  have ht := thermoH d U hU
  exact ⟨ht, convexOn_hubEnergy d hU ht, continuousOn_hubEnergy ht, hubEnergy_zero d U⟩

end FixedU
