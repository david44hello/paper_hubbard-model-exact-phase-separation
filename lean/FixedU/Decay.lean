-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

private lemma tendsto_exponent_atTop : Tendsto exponent atTop atTop := by
  unfold exponent
  exact tendsto_rpow_atTop (by norm_num)

theorem negligible_scaled (c : ℝ) (hc : 0 < c) :
    Tendsto (fun U : ℝ => U * Real.exp (-c * exponent U)) atTop (𝓝 0) := by
  have h : Tendsto ((fun x : ℝ => x ^ (12 : ℝ) * Real.exp (-c * x)) ∘ exponent) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (12 : ℝ) c hc).comp tendsto_exponent_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
  have hpow : (exponent U) ^ (12 : ℝ) = U := by
    unfold exponent
    rw [← Real.rpow_mul hU, show ((1 : ℝ) / 12) * (12 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact congrArg (· * Real.exp (-c * exponent U)) hpow

theorem double_remainder :
    ∀ᶠ U : ℝ in atTop, 2 * remainder U ≤ tolerance U := by
  filter_upwards [tendsto_exponent_atTop.eventually_ge_atTop (1 : ℝ)] with U hU
  unfold remainder tolerance
  have h2 : (2 : ℝ) ≤ Real.exp (2 * exponent U) :=
    calc
      (2 : ℝ) ≤ 2 * exponent U + 1 := by linarith only [hU]
      _ ≤ Real.exp (2 * exponent U) := Real.add_one_le_exp (2 * exponent U)
  calc
    2 * Real.exp (-3 * exponent U)
      ≤ Real.exp (2 * exponent U) * Real.exp (-3 * exponent U) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = Real.exp (2 * exponent U + (-3 * exponent U)) :=
        (Real.exp_add (2 * exponent U) (-3 * exponent U)).symm
    _ = Real.exp (-exponent U) := by
        congr 1
        ring

theorem zSmall :
    Tendsto (fun U : ℝ => Real.log U ^ 4 / U) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ)
    (zero_lt_one : (0 : ℝ) < 1)).tendsto_div_nhds_zero.congr fun U => ?_
  rw [Real.rpow_natCast (Real.log U) 4, Real.rpow_one]

theorem cutoff_error (a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ U : ℝ in atTop,
    Real.exp (-(a * U / (Real.log U) ^ 3)) +
      C * Real.exp (-(a * U ^ ((1 : ℝ) / 10) / Real.log U)) ≤ remainder U := by
  have ha4 : 0 < a / 4 := div_pos ha (by norm_num)
  have ho1 := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < (11 : ℝ) / 12)).def ha4
  have ho2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 60)).def ha4
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_exponent_atTop.eventually_ge_atTop C,
    ho1, ho2] with U hU1 hUC h1 h2
  have hU0 : (0 : ℝ) ≤ U := by linarith only [hU1]
  have hlog : 0 < Real.log U := Real.log_pos hU1
  have hlog3 : 0 < (Real.log U) ^ 3 := pow_pos hlog 3
  have hexp_nonneg : 0 ≤ exponent U := by
    unfold exponent
    exact Real.rpow_nonneg hU0 ((1 : ℝ) / 12)
  have h1' : (Real.log U) ^ 3 ≤ a / 4 * U ^ ((11 : ℝ) / 12) := by
    rw [Real.rpow_natCast (Real.log U) 3,
      Real.norm_of_nonneg (Real.rpow_nonneg hU0 ((11 : ℝ) / 12))] at h1
    exact (Real.le_norm_self _).trans h1
  have hU_split : U ^ ((11 : ℝ) / 12) * exponent U = U := by
    unfold exponent
    rw [← Real.rpow_of_add_eq hU0 (one_ne_zero : (1 : ℝ) ≠ 0)
      (by norm_num : (11 : ℝ) / 12 + (1 : ℝ) / 12 = 1), Real.rpow_one]
  have hA : 4 * exponent U ≤ a * U / (Real.log U) ^ 3 := by
    rw [le_div_iff₀ hlog3]
    calc
      4 * exponent U * (Real.log U) ^ 3
        = 4 * ((Real.log U) ^ 3 * exponent U) := by ring
      _ ≤ 4 * (a / 4 * U ^ ((11 : ℝ) / 12) * exponent U) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1' hexp_nonneg) (by norm_num)
      _ = a * (U ^ ((11 : ℝ) / 12) * exponent U) := by ring
      _ = a * U := by rw [hU_split]
  have h2' : Real.log U ≤ a / 4 * U ^ ((1 : ℝ) / 60) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hU0 ((1 : ℝ) / 60))] at h2
    exact (Real.le_norm_self _).trans h2
  have hU10_split : U ^ ((1 : ℝ) / 60) * exponent U = U ^ ((1 : ℝ) / 10) := by
    unfold exponent
    exact (Real.rpow_of_add_eq hU0 (by norm_num : (1 : ℝ) / 10 ≠ 0)
      (by norm_num : (1 : ℝ) / 60 + (1 : ℝ) / 12 = (1 : ℝ) / 10)).symm
  have hB : 4 * exponent U ≤ a * U ^ ((1 : ℝ) / 10) / Real.log U := by
    rw [le_div_iff₀ hlog]
    calc
      4 * exponent U * Real.log U
        = 4 * (Real.log U * exponent U) := by ring
      _ ≤ 4 * (a / 4 * U ^ ((1 : ℝ) / 60) * exponent U) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2' hexp_nonneg) (by norm_num)
      _ = a * (U ^ ((1 : ℝ) / 60) * exponent U) := by ring
      _ = a * U ^ ((1 : ℝ) / 10) := by rw [hU10_split]
  have hexpA : Real.exp (-(a * U / (Real.log U) ^ 3)) ≤ Real.exp (-4 * exponent U) :=
    Real.exp_le_exp.mpr (by linarith only [hA])
  have hexpB : Real.exp (-(a * U ^ ((1 : ℝ) / 10) / Real.log U)) ≤ Real.exp (-4 * exponent U) :=
    Real.exp_le_exp.mpr (by linarith only [hB])
  have hCexpB :
      C * Real.exp (-(a * U ^ ((1 : ℝ) / 10) / Real.log U)) ≤ C * Real.exp (-4 * exponent U) :=
    mul_le_mul_of_nonneg_left hexpB hC.le
  have h1C : 1 + C ≤ Real.exp (exponent U) :=
    calc
      1 + C ≤ exponent U + 1 := by linarith only [hUC]
      _ ≤ Real.exp (exponent U) := Real.add_one_le_exp (exponent U)
  unfold remainder
  calc
    Real.exp (-(a * U / (Real.log U) ^ 3)) +
        C * Real.exp (-(a * U ^ ((1 : ℝ) / 10) / Real.log U))
      ≤ Real.exp (-4 * exponent U) + C * Real.exp (-4 * exponent U) :=
        add_le_add hexpA hCexpB
    _ = (1 + C) * Real.exp (-4 * exponent U) := by ring
    _ ≤ Real.exp (exponent U) * Real.exp (-4 * exponent U) :=
        mul_le_mul_of_nonneg_right h1C (Real.exp_nonneg _)
    _ = Real.exp (exponent U + (-4 * exponent U)) :=
        (Real.exp_add (exponent U) (-4 * exponent U)).symm
    _ = Real.exp (-3 * exponent U) := by
        congr 1
        ring

end FixedU
