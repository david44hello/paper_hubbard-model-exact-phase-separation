-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.VolumeBudget
public import ExactHubbard.DebitSum
public import ExactHubbard.TiltBudget
public import ExactHubbard.Aggregate
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c D α ε : ℝ} {s : G.Record} {Z : Interaction d}

lemma localized_total (U b c : ℝ) (ψ : Vec d L) :
    ∑ s ∈ G.leaves, ‖G.localized U b c s ψ‖ ^ 2 = ‖ψ‖^2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2,G.norm_localized]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_mul,G.amplitude_total,one_mul]

theorem chain_of_ready (h : G.Ready U b c D) (hu : 16 ≤ U) (hR : 1 ≤ polaronR d U)
    (hmax : 4*D*(2:ℝ)^d.toNat ≤ polaronR d U ^ 2) (he : ε ∈ Set.Icc (0:ℝ) 1)
    (hc : faceCost d D * c ≤ α) (a₀ μ : ℝ)
    (hread : G.ReadBound Z U a₀ μ b c (G.debit U b c D)) :
    G.Chain Z U a₀ μ ε b α c (fixedLoss D (G.scale U G.k)) := by
  have hvol (s : G.Record) (hs : s ∈ G.leaves) (X : Occupation d L)
      (hx : G.amplitude U b c s X ≠ 0) :=
    G.volume_budget_bound h hs (G.leaf_fits h.hb.1 hs hx) hc
  refine ⟨G.tilt U b c D,fun s _ x => G.tilt_range h hmax s x,
    fun s hs X hx => (G.tilt_cost h hu hR he s).trans (hvol s hs X hx),?_⟩
  intro ψ
  let r := fixedLoss D (G.scale U G.k) * volume d U L
  have hmass : r * ‖ψ‖^2 = ∑ s ∈ G.leaves, r * ‖G.localized U b c s ψ‖^2 := by
    rw [← Finset.mul_sum,G.localized_total]
  apply le_trans _ (G.all_records (G.debit_none U b c D) hread ψ)
  unfold r at hmass
  rw [hmass,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  have hw := G.mean_tilt (G.localized_support U b c s ψ) (hvol s hs)
  rw [G.reserve_eq h.hu]
  dsimp only
  linarith only [hw]

end ExactHubbard.Layout
