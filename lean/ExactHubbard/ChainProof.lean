-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Bookkeeping
public import ExactHubbard.ChainParameters
public import ExactHubbard.Paper
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- The same explicit exponential loss works at all base scales above
the threshold. In particular, its prefactor is independent of U. -/
theorem chain_uniform (d : Dim) (C₀ : ℝ) (hc₀ : 0 < C₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M →
    ∀ α : ℝ, 0 < α → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ c ∈ Set.Ioc (0:ℝ) c₀, ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ Z : Interaction d,
    ∀ L : ℕ, ∀ [NeZero L], Even L → Z.BoundsAt U C₀ ε L →
    ∀ G : Layout d L, G.Canonical → G.M = M →
    G.scale U 0 ∈ Set.Icc S (S+1) → G.growth U →
    ∀ a₀ μ : ℝ, G.Chain Z U a₀ μ ε b α c (fixedLoss D (G.scale U G.k)) := by
  obtain ⟨C,hC,hp⟩ := price_law d C₀ hc₀
  let D := 2*C+2
  have hd : 0 < D := by unfold D; positivity
  have hf := face_pos d hd
  refine ⟨D,hd,?_⟩
  intro b hb M hM α hα
  refine ⟨min 1 (α / faceCost d D),lt_min zero_lt_one (div_pos hα hf),?_⟩
  intro c h
  have hc : c ∈ Set.Ioc (0:ℝ) 1 := ⟨h.1,h.2.trans (min_le_left _ _)⟩
  have hα' : faceCost d D * c ≤ α := (le_div_iff₀' hf).mp (h.2.trans (min_le_right _ _))
  filter_upwards [hp b hb c hc,ready_scales d hM hb hc hd,
    eventually_ge_atTop (2:ℝ),eventually_gt_atTop (breakScale d b)] with S hprice hready hs ht
  have hR := radii d
  have hR₂ : Tendsto (fun U => polaronR d U ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hR
  filter_upwards [hprice,eventually_ge_atTop (16:ℝ),hR.eventually_ge_atTop 9,
    hR₂.eventually_ge_atTop (4*D*(2:ℝ)^d.toNat),
    hR₂.eventually_ge_atTop (32 * 4^d.toNat * (S+1)^d.toNat / (c*b/16))]
    with U hnode hU hr hmax hsmall
  intro ε he Z L inst hev hA G hcan hM' hscale hg a₀ μ
  have hu : 0 < U := by linarith
  have h₁ := hready U hu L G hM' hscale.1 hg
  have h₂ := hnode Z ε he L hev hA G hcan hscale hg
  have h₃ := G.fine_budget hu hb.1 hc.1 hr hs ht hsmall hA he.2 hcan hscale
  exact G.chain_of_ready h₁ hU (by linarith) hmax he hα' a₀ μ
    (G.from_prices hu hb hc.1 hC h₂ h₃ (combined_terms hA) a₀ μ)

theorem chain_law (d : Dim) : CutoffChain d := by
  intro C₀ hc₀
  obtain ⟨D,hD,hs⟩ := chain_uniform d C₀ hc₀
  refine ⟨1/8,by norm_num,?_⟩
  intro b hb
  refine ⟨fun _ _ _ => fixedLoss D,?_⟩
  intro M hM α hα
  obtain ⟨c,hc,h⟩ := hs b hb M hM α hα
  refine ⟨c,hc,?_⟩
  intro c₅ h₅
  filter_upwards [h c₅ h₅,eventually_ge_atTop (2:ℝ)] with S hS hs'
  exact ⟨fun _ h => fast_exp (by positivity : 0 < 3*D) (hs'.trans h.1),hS⟩

end ExactHubbard.Layout

namespace ExactHubbard
open HubbardCoexistence

theorem cutoff_5_3_proved : cutoff_5_3 := Layout.chain_law

theorem affinity_of_leaf (leaf : cutoff_8_1) : proposition_9_2 :=
  paper_9_2 (paper_9_1 cutoff_5_3_proved leaf)

theorem energy_of_leaf (leaf : cutoff_8_1) : theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_4 :=
  paper_energy cutoff_5_3_proved leaf

theorem two_inputs (leaf : cutoff_8_1) (space : ∀ d : Dim, SmoothScales d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 :=
  paper_results cutoff_5_3_proved leaf space

end ExactHubbard
