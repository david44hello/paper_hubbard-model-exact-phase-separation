-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LiePower
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

@[simp] lemma adPower_zero (A B : Family d L) : adPower A B 0 = B := rfl

/-- Elementary bound `n^n / n! ≤ exp n` from the `n`-th term of the exponential Taylor sum. -/
theorem pow_div_factorial_le_exp (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    (n : ℝ) ^ n / (n.factorial : ℝ)
      ≤ ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k => (n : ℝ) ^ k / (k.factorial : ℝ))
          (fun k _ => div_nonneg (pow_nonneg hn k) (Nat.cast_nonneg _))
          (Finset.self_mem_range_succ n)
    _ ≤ Real.exp n := Real.sum_le_exp_of_nonneg hn (n + 1)

theorem pow_div_factorial_le_exp_one_pow (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ n := by
  refine (pow_div_factorial_le_exp n).trans_eq ?_
  rw [← Real.exp_nat_mul 1 n, mul_one]

theorem four_mul_exp_one_le_twelve : 4 * Real.exp 1 ≤ 12 := by
  linarith [Real.exp_one_lt_three]

theorem four_mul_exp_one_le_sixteen : 4 * Real.exp 1 ≤ 16 := by
  linarith [Real.exp_one_lt_three]

/-- Uniform-step iteration of `weighted_bracket`: `m` steps of size `δ > 0` starting at `κ₀ ≥ 0`
inside `[0, κ]` lose at most `(4 / δ * weight κ A)^m`. -/
theorem weight_adPower_step_le
    (A B : Family d L) {κ δ : ℝ} (hδ : 0 < δ) :
    ∀ (m : ℕ) {κ₀ : ℝ}, 0 ≤ κ₀ → κ₀ + (m : ℝ) * δ ≤ κ →
      weight κ₀ (adPower A B m) ≤ (4 / δ * weight κ A) ^ m * weight κ B := by
  intro m
  induction m with
  | zero =>
    intro κ₀ _ hκ
    rw [Nat.cast_zero, zero_mul, add_zero] at hκ
    simpa using weight_mono hκ B
  | succ m ih =>
    intro κ₀ hκ₀ hsum
    have hsum' : (κ₀ + δ) + (m : ℝ) * δ ≤ κ := by
      push_cast at hsum
      linarith
    have hκA : κ₀ + δ ≤ κ := by
      have hm_nonneg : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m) hδ.le
      linarith
    have hstep := weighted_bracket A (adPower A B m) hκ₀ hδ
    have hA_mono : weight (κ₀ + δ) A ≤ weight κ A := weight_mono hκA A
    have hih : weight (κ₀ + δ) (adPower A B m) ≤ (4 / δ * weight κ A) ^ m * weight κ B :=
      ih (by linarith) hsum'
    have h4δ : 0 ≤ 4 / δ := by positivity
    have hleft : 4 / δ * weight (κ₀ + δ) A ≤ 4 / δ * weight κ A :=
      mul_le_mul_of_nonneg_left hA_mono h4δ
    have hprod : (4 / δ * weight (κ₀ + δ) A) * weight (κ₀ + δ) (adPower A B m) ≤
        (4 / δ * weight κ A) * ((4 / δ * weight κ A) ^ m * weight κ B) :=
      mul_le_mul hleft hih (weight_nn _ _) (mul_nonneg h4δ (weight_nn _ _))
    calc
      weight κ₀ (adPower A B (m + 1))
        = weight κ₀ (bracket A (adPower A B m)) := rfl
      _ ≤ 4 / δ * weight (κ₀ + δ) A * weight (κ₀ + δ) (adPower A B m) := hstep
      _ ≤ (4 / δ * weight κ A) * ((4 / δ * weight κ A) ^ m * weight κ B) := hprod
      _ = (4 / δ * weight κ A) ^ (m + 1) * weight κ B := by rw [pow_succ']; ring

/-- Unscaled bound on `adPower A B k` in `weight κ'` using equal increments `(κ - κ') / k`. -/
theorem weight_adPower_le
    (A B : Family d L) {κ' κ : ℝ} (hκ' : 0 ≤ κ') (hκ : κ' < κ) (k : ℕ) :
    weight κ' (adPower A B k) ≤
      (k : ℝ) ^ k * (4 * weight κ A / (κ - κ')) ^ k * weight κ B := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using weight_mono hκ.le B
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hsub_pos : 0 < κ - κ' := sub_pos.mpr hκ
    let δ : ℝ := (κ - κ') / (k : ℝ)
    have hδ : 0 < δ := div_pos hsub_pos hk_pos
    have hsum : κ' + (k : ℝ) * δ ≤ κ := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ hk_pos.ne']
      linarith
    have hstep := weight_adPower_step_le A B hδ k hκ' hsum
    have hrew : 4 / δ * weight κ A = (k : ℝ) * (4 * weight κ A / (κ - κ')) := by
      dsimp only [δ]
      rw [div_div_eq_mul_div]
      ring
    rwa [hrew, mul_pow] at hstep

/-- Sharp exponential-constant bound on `(k.factorial : ℂ)⁻¹ • adPower A B k` in `weight κ'`,
with constant `4 * exp 1`. -/
theorem weight_inv_factorial_smul_adPower_le_exp
    (A B : Family d L) {κ' κ : ℝ} (hκ' : 0 ≤ κ') (hκ : κ' < κ) (k : ℕ) :
    weight κ' ((k.factorial : ℂ)⁻¹ • adPower A B k) ≤
      (4 * Real.exp 1 * weight κ A / (κ - κ')) ^ k * weight κ B := by
  have hsub_pos : 0 < κ - κ' := sub_pos.mpr hκ
  have hbase_nonneg : 0 ≤ 4 * weight κ A / (κ - κ') :=
    div_nonneg (mul_nonneg (by norm_num) (weight_nn κ A)) hsub_pos.le
  have hrhs_nonneg : 0 ≤ (4 * weight κ A / (κ - κ')) ^ k * weight κ B :=
    mul_nonneg (pow_nonneg hbase_nonneg k) (weight_nn κ B)
  apply le_trans (weight_scale _ _ _)
  rw [norm_inv, Complex.norm_natCast]
  calc
    (k.factorial : ℝ)⁻¹ * weight κ' (adPower A B k)
      ≤ (k.factorial : ℝ)⁻¹ *
          ((k : ℝ) ^ k * (4 * weight κ A / (κ - κ')) ^ k * weight κ B) :=
        mul_le_mul_of_nonneg_left (weight_adPower_le A B hκ' hκ k)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) *
          ((4 * weight κ A / (κ - κ')) ^ k * weight κ B) := by
        rw [div_eq_inv_mul]
        ring
    _ ≤ Real.exp 1 ^ k * ((4 * weight κ A / (κ - κ')) ^ k * weight κ B) :=
        mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp_one_pow k) hrhs_nonneg
    _ = (4 * Real.exp 1 * weight κ A / (κ - κ')) ^ k * weight κ B := by
        rw [← mul_assoc, ← mul_pow]
        congr 2
        ring

/-- Weighted bound on `(k.factorial : ℂ)⁻¹ • adPower A B k` for any constant `C ≥ 4 * exp 1`. -/
theorem weight_inv_factorial_smul_adPower_le_of_ge
    (A B : Family d L) {κ' κ C : ℝ} (hC : 4 * Real.exp 1 ≤ C)
    (hκ' : 0 ≤ κ') (hκ : κ' < κ) (k : ℕ) :
    weight κ' ((k.factorial : ℂ)⁻¹ • adPower A B k) ≤
      (C * weight κ A / (κ - κ')) ^ k * weight κ B := by
  have hsub_pos : 0 < κ - κ' := sub_pos.mpr hκ
  have hbase_nonneg : 0 ≤ 4 * Real.exp 1 * weight κ A / (κ - κ') :=
    div_nonneg (mul_nonneg (by positivity) (weight_nn κ A)) hsub_pos.le
  have hbase_le : 4 * Real.exp 1 * weight κ A / (κ - κ') ≤ C * weight κ A / (κ - κ') :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (weight_nn κ A)) hsub_pos.le
  exact (weight_inv_factorial_smul_adPower_le_exp A B hκ' hκ k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_nonneg hbase_le k) (weight_nn κ B))

/-- Weighted bound on `(k.factorial : ℂ)⁻¹ • adPower A B k` with absolute constant `C = 12`. -/
theorem weight_inv_factorial_smul_adPower_le_twelve
    (A B : Family d L) {κ' κ : ℝ} (hκ' : 0 ≤ κ') (hκ : κ' < κ) (k : ℕ) :
    weight κ' ((k.factorial : ℂ)⁻¹ • adPower A B k) ≤
      (12 * weight κ A / (κ - κ')) ^ k * weight κ B :=
  weight_inv_factorial_smul_adPower_le_of_ge A B four_mul_exp_one_le_twelve hκ' hκ k

/-- Weighted bound on `(k.factorial : ℂ)⁻¹ • adPower A B k` with absolute constant `C = 16`. -/
theorem weight_inv_factorial_smul_adPower_le
    (A B : Family d L) {κ' κ : ℝ} (hκ' : 0 ≤ κ') (hκ : κ' < κ) (k : ℕ) :
    weight κ' ((k.factorial : ℂ)⁻¹ • adPower A B k) ≤
      (16 * weight κ A / (κ - κ')) ^ k * weight κ B :=
  weight_inv_factorial_smul_adPower_le_of_ge A B four_mul_exp_one_le_sixteen hκ' hκ k

end BeforeCut

end FixedU
