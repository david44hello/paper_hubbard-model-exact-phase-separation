-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SectorFloor
public import ExactHubbard.TestSector
public import ExactHubbard.TestLayout
public import ExactHubbard.Results
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface HubbardCoexistence.Phys

/-- The trial at each depth uses the canonical ground state at the
rounded upper contact. All constants are independent of depth and size. -/
theorem sector_tests (d : Dim) : SectorTests d := by
  intro C₀ _ b hb M _ ρ hρ c₅ _
  filter_upwards [eventually_ge_atTop ((M:ℝ) + 2)] with S hS
  have hs : 1 ≤ S := by linarith [Nat.cast_nonneg (α := ℝ) M]
  filter_upwards [cell_period d hρ hs zero_lt_one hs,eventually_gt_atTop (0:ℝ)]
    with U hq hu
  intro ε _ Z _ H
  obtain ⟨q,hqp,hc,hi,_⟩ := hq
  let s := (q:ℝ) / polaronR d U
  have h2 : 2 ≤ s := by
    have : S ≤ s := hi.1
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hp : 1 ≤ s := by linarith
  refine ⟨s,hi,ExactHubbard.fraction d U b,s^d.toNat,fraction_pos d hu hb.1,
    pow_pos (by linarith) _,Eventually.of_forall fun k => ?_⟩
  have hg := ProbeScale.lower_bound h2 k
  refine ⟨ProbeScale.side s k,hg,?_⟩
  intro η hη N
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp (H.probes hu hb.2 hη)
  obtain ⟨L,inst,hL,ht,G,hcut,hG,hbase,hlast⟩ :=
    ProbeScale.layouts hqp hc (rfl : (q:ℝ) / polaronR d U = s) hi hS k (max N N₀)
  obtain ⟨ψ,hψ,he,hx⟩ := hN L ((le_max_right _ _).trans hL) ht
  refine ⟨L,inst,(le_max_left _ _).trans hL,ht,G,hcut,hG,hbase,hlast,ψ,hψ,he,?_⟩
  have hv := G.expected_floor hu hb.1 c₅ hψ hx ((one_le_pow₀ hp).trans hg)
  rwa [hbase] at hv

theorem affinity_from_thermodynamics (h : proposition_9_1)
    (hl : ∀ d : Dim, Thermodynamics d) : proposition_9_2 :=
  proposition_9_2_of_all h hl sector_tests

theorem four_inputs (chain : proposition_5_3) (leaf : proposition_8_1)
    (thermo : ∀ d : Dim, Thermodynamics d) (space : ∀ d : Dim, SmoothScales d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 :=
  conclusions chain leaf thermo sector_tests space

end ExactHubbard
