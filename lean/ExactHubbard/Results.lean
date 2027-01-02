-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Spatial
public import ExactHubbard.Rotate
public import ExactHubbard.TreeProof
public import ExactHubbard.Few
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

/-- The effective affine interval gives stability of the physical model. -/
theorem stability_of_affinity (h : proposition_9_2) : theorem_1_4 :=
  stable_of_rotation lemma_2_1_proved h

/-- Exact affinity for the unperturbed physical model. -/
theorem main_of_affinity (h : proposition_9_2) : theorem_1_1 :=
  main_of_rotation lemma_2_1_proved h

/-- The remaining direct inputs to the four results of Section 1. -/
theorem conclusions (chain : proposition_5_3) (leaf : proposition_8_1)
    (thermo : ∀ d : Dim, Thermodynamics d) (trials : ∀ d : Dim, SectorTests d)
    (space : ∀ d : Dim, SmoothScales d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 := by
  obtain ⟨main,ends,stable⟩ := energy_conclusions lemma_2_1_proved chain leaf thermo trials
  exact ⟨main,ends,spatial_conclusion space,stable⟩

end ExactHubbard
