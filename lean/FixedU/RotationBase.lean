-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BondRecipe
public import FixedU.BondProof
public import FixedU.GeneratorMotion
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

theorem motion (d : Dim) : MotionEstimate d := by
  intro c C hc hC
  refine ⟨12 * C,by positivity,?_⟩
  intro L inst U _ n X h
  exact Generators.siteMotion hc h

/-- The second-order interaction on all large even tori comes from a
single recipe. The two-site terms give exchange, and the three-site
terms vanish on states with no vacancy in their support. -/
theorem second_order (d : Dim) : Bonds d :=
  bonds_of_recipe (bond_recipe d)

theorem rotation {d : Dim} (h : Uniform d) : RotationLaw d :=
  rotation_of_uniform h (second_order d) (motion d)

end BeforeCut

end FixedU
