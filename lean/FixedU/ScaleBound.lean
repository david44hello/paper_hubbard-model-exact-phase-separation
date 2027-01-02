-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ChainZ
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

theorem uniform_rate {G B S b : ℝ} (r : ℕ) (hG : 0 < G) (hB : 0 < B)
    (_hS : 1 ≤ S) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Icc (1:ℝ) S, ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z →
      let ℓ := Scale.length s (k+r)
      G * (ℓ / levelGap b k) * (Scale.rate B s (b/8) k + 10*z) ≤
        C * (1/ℓ + ℓ^2 * z) := by
  let g := b/8
  have hg : 0 < g := by unfold g; positivity
  let A := G * B * (4^r)^2 / g^3
  let D := 10 * G / g
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A+D,by positivity,?_⟩
  intro s hs k z hz ℓ
  have hs1 := hs.1
  have hp := zero_lt_one.trans_le hs1
  have hℓ : 0 < ℓ := Scale.length_pos hp _
  have heq : ℓ = s * 4^k * 4^r := by unfold ℓ Scale.length; rw [pow_add,mul_assoc]
  have hgap : levelGap b k = g * (1/2:ℝ)^k := rfl
  have hrate : G * (ℓ / levelGap b k) * Scale.rate B s (b/8) k ≤ A * (1/ℓ) := by
    rw [← mul_div_assoc A, mul_one,le_div_iff₀ hℓ]
    calc
      _ = A * (1/2:ℝ)^k / s^4 := by
        change _ * Scale.rate B s g k * ℓ = _
        rw [heq,hgap,Scale.rate]
        unfold A
        have hi : (1/64:ℝ)^k = ((1/2:ℝ)^k)^2 / ((4:ℝ)^k)^2 := by
          rw [← pow_mul,← pow_mul, Nat.mul_comm k 2,pow_mul,pow_mul,← div_pow]
          norm_num
        rw [hi]
        field_simp
      _ ≤ A := by
        refine (div_le_self (by positivity) (one_le_pow₀ hs1)).trans ?_
        exact mul_le_of_le_one_right hA.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hsmall : g ≤ levelGap b k * ℓ := by
    rw [hgap,heq]
    have he : 1 ≤ (1/2:ℝ)^k * 4^k := by
      rw [← mul_pow]
      exact one_le_pow₀ (by norm_num)
    calc
      g ≤ g * (((1/2:ℝ)^k * 4^k) * s * 4^r) :=
        le_mul_of_one_le_right hg.le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he hs1)
            (one_le_pow₀ (by norm_num)))
      _ = _ := by ring
  have hrest : G * (ℓ / levelGap b k) * (10 * z) ≤ D * (ℓ^2 * z) := by
    have hgk := levelGap_pos hb k
    have hinv : 1 / levelGap b k ≤ ℓ / g := by
      rw [div_le_div_iff₀ hgk hg,one_mul,mul_comm ℓ]
      exact hsmall
    calc
      _ = (10*G*ℓ*z) * (1 / levelGap b k) := by ring
      _ ≤ (10*G*ℓ*z) * (ℓ/g) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by unfold D; ring
  rw [mul_add]
  exact (add_le_add hrate hrest).trans (by
    rw [add_mul,mul_add,mul_add]
    linarith only [show 0 ≤ A*(ℓ^2*z) by positivity, show 0 ≤ D*(1/ℓ) by positivity])

end FixedU
