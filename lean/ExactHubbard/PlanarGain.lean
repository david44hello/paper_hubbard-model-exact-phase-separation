-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarStrips
public import FixedU.Crude55Final
public import FixedU.CrudeSinglet
public import FixedU.MeshMain
public import FixedU.GainZero
public import FixedU.GainFive
public import FixedU.GainRowJoin
public import FixedU.GainFromPoint
public import FixedU.GainEndpoints
public import FixedU.GainComparison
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

namespace PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.Large31

/-- The physical comparison at the one exponent needed by the contour proof. -/
theorem square_gain : PositiveGain alphaMin2D :=
  gain_of_internal (internal_of_endpoints
    (endpoints_of_directional (directional_of_two row_zero_verified row_rem_verified)))

/-- Both snapped surfaces for arbitrary finite registers. -/
theorem two_strips : TwoStrips alphaMin2D (1/100) := by
  have hα : alphaMin2D < 1/(Real.pi-1) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi - 1)]
    unfold alphaMin2D
    linarith only [Real.pi_lt_d4]
  exact strips hα (by norm_num) le_rfl
      (Crude55.prop_5_5_physical_of_grad_singlets_and_theorem_3_1 CrudeGrad.gradient
        CrudeSinglet.singletBound square_gain)


end PlanarCost

end ExactHubbard.Coherent
