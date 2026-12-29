-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SectorCost
public import ExactHubbard.MixPack
public import ExactHubbard.ThermoTransfer
public import ExactHubbard.Probes
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

/-- Convex canonical energy, including the two extreme sectors, for the
unprojected interaction with the full unbounded range tail. -/
theorem thermodynamic_limit {d : Dim} {U C₀ ε : ℝ} {Z : Interaction d}
    (hu : 0 < U) (hc : 0 < C₀) (he : 0 ≤ ε) (hz : Z.Bounds U C₀ ε) :
    ∃ a₀ E, Z.Limit U a₀ E ∧ ConvexOn ℝ (domain d U) E := by
  have hb := Full.budget_pos d hu hc he
  have hmix := Full.mix_of_templates (by positivity : 0 ≤ 8*Full.budget d U C₀ ε)
    (Full.lower_energy hu hc hz) (Full.equicont hu hc he hz) (Full.templates hu hc he hz)
  exact hmix.energy_limit hu

theorem thermodynamics (d : Dim) : Thermodynamics d := by
  intro C₀ hc
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hu
  exact fun _ hε _ hz => thermodynamic_limit hu hc hε.1 hz

theorem affinity_of_aggregate (h : proposition_9_1) : proposition_9_2 :=
  affinity_from_thermodynamics h thermodynamics

theorem energy_of_chain_leaf (chain : proposition_5_3) (leaf : proposition_8_1) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_4 :=
  energy_conclusions lemma_2_1_proved chain leaf thermodynamics sector_tests

theorem three_inputs (chain : proposition_5_3) (leaf : proposition_8_1)
    (space : ∀ d : Dim, SmoothScales d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 :=
  four_inputs chain leaf thermodynamics space

end ExactHubbard
