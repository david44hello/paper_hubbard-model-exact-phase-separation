-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import FixedU.CutRates
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open FixedU.BeforeCut
namespace Rates

def expense (c : ℝ) := 24 / c^4 + 1
def base (c C : ℝ) := expense c * (C+1)
def probe (c C : ℝ) (r : ℕ) := (expense c * C + 25) * Real.exp (2*r)

lemma base_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : 0 < base c C := by
  unfold base expense
  positivity

lemma probe_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (r : ℕ) : 0 < probe c C r := by
  unfold probe expense
  positivity

lemma rate_eq (d : Dim) {U : ℝ} (hU : 0 < U) :
    rate d U = (4:ℝ)^(1/(d.toReal+2)/(8*d.toReal)) /
        U^(1/(d.toReal+2)/(8*d.toReal)) := by
  unfold rate polaronR exchangeJ
  rw [← Real.rpow_mul (by positivity), Real.div_rpow (by norm_num) hU.le]
  have hd := HubbardSurface.Sec1.dim_toReal_pos d
  rw [show (-(1:ℝ)/(d.toReal+2)) * (-1/(8*d.toReal)) =
    1/(d.toReal+2)/(8*d.toReal) by field_simp]

lemma small_rate (d : Dim) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ U : ℝ in atTop, rate d U ≤ c / Real.log U := by
  let α := 1/(d.toReal+2)/(8*d.toReal)
  have hd := HubbardSurface.Sec1.dim_toReal_pos d
  have hα : 0 < α := by unfold α; positivity
  have hh := (isLittleO_log_rpow_atTop hα).def
    (by positivity : 0 < c / (4:ℝ)^α)
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with U h hu
  have hp := zero_lt_one.trans hu
  have hl := Real.log_pos hu
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at h
  rw [rate_eq d hp,div_le_div_iff₀ (by positivity) hl]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  rwa [mul_comm (Real.log U)] at h

lemma depth_error (d : Dim) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ U : ℝ in atTop, ∀ (κ : ℝ) (n : ℕ), c / Real.log U ≤ κ →
      c * U / Real.log U ^ 3 ≤ n → ((2:ℝ)/3)^n ≤ 1/U^2 := by
  have hh := negligible_scaled 1 (by norm_num)
  filter_upwards [remainder_at_top d hc hC,hh.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with U h hsmall hu
  intro κ n hk hn
  have h₁ := (h κ n hk hn).2.2.2
  have h₂ : ((2:ℝ)/3)^n ≤ remainder U :=
    (le_add_of_nonneg_right (mul_pos hC (Real.exp_pos _)).le).trans h₁
  apply h₂.trans
  have he : Real.exp (-exponent U) ≤ 1/U := by
    rw [le_div_iff₀ hu,mul_comm]
    simpa using hsmall.le
  have he' : remainder U ≤ Real.exp (-exponent U)^2 := by
    rw [remainder,sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [show 0 < exponent U by unfold exponent; positivity]
  exact he'.trans ((pow_le_pow_left₀ (Real.exp_pos _).le he 2).trans_eq (by ring))

lemma moment_factor {c U κ : ℝ} (hc : 0 < c) (hl : 1 ≤ Real.log U) (hk : c/Real.log U ≤ κ) :
    24/κ^4 + 1 ≤ expense c * Real.log U^4 := by
  have hl' := zero_lt_one.trans_le hl
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 24)
    (pow_pos (div_pos hc hl') 4) (pow_le_pow_left₀ (div_pos hc hl').le hk 4)
  rw [div_pow,div_div_eq_mul_div] at h
  unfold expense
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add h (one_le_pow₀ hl)

theorem combined {c C D U κ η : ℝ} {r : ℕ} (hc : 0 < c) (hC : 0 < C)
    (hD : base c C ≤ D) (hu : 0 < U) (hl : 1 ≤ Real.log U)
    (hz : Real.log U^4 / U ≤ 1) (hk : c/Real.log U ≤ κ) (he : 0 ≤ η) :
    (24/κ^4 + 1) * (C/U^2 + 1/U^2 + C/U * (Real.exp (2*r) * (η/U))) +
      25 * (Real.exp (2*r) * (η/U)) ≤
      (D * Real.log U ^ 4 / U + probe c C r * η) * exchangeJ U := by
  have ht := moment_factor hc hl hk
  have hd : 0 < D := lt_of_lt_of_le (base_pos hc hC) hD
  have h₁ : (24/κ^4 + 1)*(C/U^2 + 1/U^2) ≤ D * Real.log U ^ 4 / U / U := by
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ C/U^2 + 1/U^2)).trans
    calc
      _ = base c C * (Real.log U ^ 4 / U / U) := by unfold base; ring
      _ ≤ _ := by rw [← mul_div_assoc,← mul_div_assoc]; gcongr
  have h₂ : (24/κ^4 + 1) * (C/U) ≤ expense c * C := by
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ C/U)).trans
    calc
      _ = expense c * C * (Real.log U^4 / U) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by unfold expense; positivity) hz
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ Real.exp (2*r)*(η/U))
  have h₄ := probe_pos hc hC r
  rw [mul_add (24/κ^4 + 1),← mul_assoc (24/κ^4+1) (C/U)]
  apply (add_le_add_left (add_le_add h₁ h₃) _).trans
  rw [exchangeJ]
  have h₅ : 0 ≤ D * Real.log U ^ 4 / U / U := by positivity
  have h₆ : 0 ≤ probe c C r * η / U := by positivity
  unfold probe at h₆ ⊢
  simp only [div_eq_mul_inv] at h₅ h₆ ⊢
  linarith only [h₅,h₆]

end Rates

end ExactHubbard
