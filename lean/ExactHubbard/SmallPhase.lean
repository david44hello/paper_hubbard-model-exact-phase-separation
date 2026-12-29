-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PadMean
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Leaf
variable {L : ℕ} [NeZero L] (G : Layout d L)
  {U b c C C₀ ε ζ δ S : ℝ} {Z : Interaction d} {H : Contacts Z U b}

lemma small_phase (d : Dim) (hc : 0 < c) (hC : 0 < C) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₁,
      (sparseFactor d C + padPrice d) * b ≤ c * b ^ ((d.toReal-1)/d.toReal) := by
  let T := sparseFactor d C + padPrice d
  have ht : 0 < T := add_pos (sparse_factor_pos d hC) (pad_price_pos d)
  have hd := Sec1.dim_toReal_pos d
  refine ⟨(c/T)^d.toReal,by positivity,?_⟩
  intro b hb
  have hq := hb.1
  have h₁ := Real.rpow_le_rpow hq.le hb.2 (show 0 ≤ 1/d.toReal by positivity)
  rw [← Real.rpow_mul (div_pos hc ht).le,mul_one_div_cancel hd.ne',Real.rpow_one,
    le_div_iff₀ ht] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity :
    0 ≤ b ^ ((d.toReal-1)/d.toReal)))
  rw [mul_comm _ T,mul_assoc,← Real.rpow_add hq,← add_div,
    show 1+(d.toReal-1) = d.toReal by ring,div_self hd.ne',Real.rpow_one]

lemma restrict_regime {ζ' : ℝ} (h : Regime Z U ε b C₀ ζ H) (hh : ζ ≤ ζ') :
    Regime Z U ε b C₀ ζ' H :=
  { h with
    slope := h.slope.trans hh
    gap := h.gap.trans hh
    pressure := ⟨h.pressure.1,h.pressure.2.trans hh⟩ }

lemma prepare_fee (hu : 0 < U) (hC : 0 < C₀) (he : 0 ≤ ε) (hb : 0 < b) (hc : 0 < c)
    (hs : 10 ≤ S) (hz : G.scale U 0 ∈ Set.Icc S (S+1))
    (h : projectionFee d G.M (S+1) C₀ ε U ≤ c * b^((d.toReal-1)/d.toReal)) :
    projectionFee d G.M (G.scale U 0) C₀ ε U ≤ interface d b (G.scale U 0) c := by
  have h₁ := fee_mono (d := d) (M := G.M) hu hC he (G.positive_scale hu 0) hz.2
  have h₂ : 1 ≤ G.scale U 0 := le_trans (by linarith) hz.1
  exact (h₁.trans h).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₂))

lemma prepare_gap (h : Regime Z U ε b C₀ ζ H) (hζ : ζ ≤ 1/(S+1))
    (hu : 0 < U) (hs : G.scale U 0 ≤ S+1) :
    H.m-H.m' ≤ 1/G.scale U 0 :=
  (h.gap.trans hζ).trans (one_div_le_one_div_of_le (G.positive_scale hu 0) hs)

end ExactHubbard.Layout
