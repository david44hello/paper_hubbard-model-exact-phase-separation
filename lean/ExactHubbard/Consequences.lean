-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Stability
public import RegistryChallenge
public import ExactHubbard.Period
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

/-- The unperturbed result is a special case of stability. -/
theorem main_of_stability (h : theorem_1_4) : theorem_1_1 :=
  fun d => exact_of_stability (h d)

/-- The transformation and exact affinity in the effective model give
stability, with an error threshold chosen before the physical probe. -/
theorem stable_of_rotation (h : lemma_2_1) (ha : proposition_9_2) : theorem_1_4 :=
  fun d => stability_of_effective (h d) (ha d)

theorem main_of_rotation (h : lemma_2_1) (ha : proposition_9_2) : theorem_1_1 :=
  main_of_stability (stable_of_rotation h ha)

end ExactHubbard
