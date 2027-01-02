-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubicFixed
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

theorem cubic_leaf : CutoffLeaf .d3 :=
  cutoff_of_mixed (mixed_of_dense (dense_of_fixed Layout.cubic_fixed))

theorem cubic_all : CutoffAll .d3 := cutoff_aggregate (Layout.chain_law .d3) cubic_leaf

theorem cubic_affinity : EffectiveAffinity .d3 :=
  affine_of_cutoff cubic_all (thermodynamics .d3) (sector_tests .d3)

theorem cubic_stability : StabilityLaw .d3 :=
  stability_of_effective (lemma_2_1_proved .d3) cubic_affinity

theorem cubic_exact : ExactLaw .d3 := exact_of_stability cubic_stability

theorem cubic_ends : EndsLaw .d3 := ends_of_exact cubic_exact

theorem cubic_spatial : SpatialLaw .d3 := Space.spatial cubic_leaf

theorem main_of_planar (h : FixedRadius .d2) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 := by
  apply main_of_fixed_radius
  intro d
  cases d
  · exact h
  · exact Layout.cubic_fixed

end ExactHubbard.Leaf
