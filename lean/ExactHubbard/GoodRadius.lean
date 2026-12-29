-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RadiusMean
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb
variable {L : ℕ} [NeZero L] (G : Layout d L) {ψ : Vec d L}
    {U K γ τ b c : ℝ}

def chargePrice (s : G.Record) (r : ℕ) (U τ K : ℝ) (g : V d L → ℝ) :=
  τ * G.scale U 0 ^ (d.toNat-1) * (G.boundarySet s r).card +
    K / G.scale U 0 * ∑ a ∈ G.boundarySet s r, g a

def radiusAllowance (d : Dim) (M : ℕ) (τ K : ℝ) :=
  (τ * 61450 + outerTail d M K) * gridFactor d

theorem good_radius (s : G.Record) (hu : 0 < U) (hM : 20 ≤ G.M) (hn : ‖ψ‖ = 1)
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (ht : 0 ≤ τ) (hz : 147456*K ≤ γ * G.scale U 0)
    (hprice : radiusAllowance d G.M τ K ≤ 2 * c * b^((d.toReal-1)/d.toReal))
    (g : V d L → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hcap : ∀ x ∈ G.eligible s, g x ≤ 2 * G.scale U 0 ^ d.toNat) :
    ∃ r : ℕ, 10 ≤ r ∧ r+10 ≤ G.M ∧
      G.chargePrice s r U τ K g ≤
        γ * (∑ x ∈ G.earns s r, g x) + 2 * interface d b (G.scale U 0) c * G.payment U s ψ := by
  let π := radiusLaw G.M hM
  have h₁ := G.radius_charge s hu hM hn hk hc hz g hg hcap
  have h₂ := G.radius_count s U hM hn
  have hz' := G.positive_scale hu 0
  have hp := G.payment_nn U s ψ
  have h₃ := mul_le_mul_of_nonneg_right hprice
    (mul_nonneg (pow_pos hz' (d.toNat-1)).le hp)
  have h : π.mean (fun r => G.chargePrice s r.1 U τ K g) ≤
      π.mean (fun r => γ * ∑ x ∈ G.earns s r.1, g x) +
        2 * interface d b (G.scale U 0) c * G.payment U s ψ := by
    simp only [chargePrice,Law.mean_add,Law.mean_scale,π,interface] at h₁ ⊢
    unfold radiusAllowance at h₃
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂
      (mul_nonneg ht (pow_pos hz' (d.toNat-1)).le)]
  obtain ⟨r,_,hr⟩ := compare_draw π _ _ h
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp r.2
  exact ⟨r.1,hr₁,by omega,hr⟩

def priceTarget (d : Dim) (b c : ℝ) :=
  c * b^((d.toReal-1)/d.toReal) / gridFactor d / 61450

theorem choose_radius_range (d : Dim) (hb : 0 < b) (hc : 0 < c) :
    ∀ K : ℝ, 0 < K → ∃ M : ℕ, 20 ≤ M ∧
      radiusAllowance d M (priceTarget d b c) K ≤ 2 * c * b^((d.toReal-1)/d.toReal) := by
  let v := c * b^((d.toReal-1)/d.toReal)
  have hv : 0 < v := by unfold v; positivity
  have hf := grid_factor_pos d
  intro K hk
  let u : ℝ := 147456 * 2^19 * K
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨M,hM,ht⟩ := exists_radius_cutoff d (show 0 < v / gridFactor d / u by positivity)
  refine ⟨M,hM,?_⟩
  rw [le_div_iff₀ hu,le_div_iff₀ hf] at ht
  have he : v / gridFactor d * gridFactor d = v := div_mul_cancel₀ _ hf.ne'
  unfold radiusAllowance outerTail priceTarget
  unfold u v at ht
  unfold v at he
  linarith only [ht,he]

end ExactHubbard.Layout
