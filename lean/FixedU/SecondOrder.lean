-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology

private lemma add_one_pow_four_le (x : ℝ) : (x + 1) ^ 4 ≤ 16 * (x ^ 4 + 1) := by
  have : 16 * (x ^ 4 + 1) - (x + 1) ^ 4 =
      3 * (x ^ 2) ^ 2 + 2 * (x ^ 2 - x) ^ 2 + 2 * (2 * x ^ 2 - 1) ^ 2 +
      2 * (x ^ 2 - 1) ^ 2 + (2 * x - 1) ^ 2 + 10 := by ring
  linarith [sq_nonneg (x ^ 2), sq_nonneg (x ^ 2 - x), sq_nonneg (2 * x ^ 2 - 1),
    sq_nonneg (x ^ 2 - 1), sq_nonneg (2 * x - 1)]

private lemma nat_mul_log_cube_le (n : ℕ) :
    (n + 1 : ℝ) * Real.log (n + 2) ^ 3 ≤ 16 * ((n : ℝ) ^ 4 + 1) := by
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : 0 ≤ (n : ℝ) + 1 := by linarith
  have hn2_pos : 0 < (n : ℝ) + 2 := by linarith
  have hn2_ge : 1 ≤ (n : ℝ) + 2 := by linarith
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg hn2_ge
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
    linarith [Real.log_le_sub_one_of_pos hn2_pos]
  have hlog3 : Real.log ((n : ℝ) + 2) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ hlog_nonneg hlog_le 3
  calc
    (n + 1 : ℝ) * Real.log (n + 2) ^ 3
      ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left hlog3 hn1
    _ = ((n : ℝ) + 1) ^ 4 := by ring
    _ ≤ 16 * ((n : ℝ) ^ 4 + 1) := add_one_pow_four_le (n : ℝ)

/-- Summing the diagonal increments after one rotation has already made v(0) small. -/
theorem sum_diagonal (C : ℝ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (U : ℝ), 0 < U → ∀ (N : ℕ) (v m t Δ : ℕ → ℝ),
    v 0 ≤ C / U →
    (∀ n < N, 0 ≤ v n ∧ v n ≤ ((2 : ℝ) / 3) ^ n * v 0) →
    (∀ n < N, 0 ≤ m n ∧ m n ≤ C * (n + 1 : ℝ) * Real.log (n + 2) ^ 3) →
    (∀ n < N, 0 ≤ t n ∧ t n ≤ C) →
    (∀ n < N, |Δ n| ≤ C / U * m n * v n * t n) →
    |∑ n ∈ Finset.range N, Δ n| ≤ B / U ^ 2 := by
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 4 * ((2 : ℝ) / 3) ^ n + ((2 : ℝ) / 3) ^ n
  have hr_nonneg : (0 : ℝ) ≤ (2 : ℝ) / 3 := by norm_num
  have hr_lt_one : ((2 : ℝ) / 3) < 1 := by norm_num
  have hr_norm : ‖((2 : ℝ) / 3)‖ < 1 := by
    rw [Real.norm_of_nonneg hr_nonneg]
    exact hr_lt_one
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 4 * ((2 : ℝ) / 3) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 4 hr_norm
  have hs2 : Summable (fun n : ℕ ↦ ((2 : ℝ) / 3) ^ n) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt_one
  have hs : Summable g := hs1.add hs2
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    add_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (pow_nonneg hr_nonneg n))
      (pow_nonneg hr_nonneg n)
  have hS_nonneg : 0 ≤ ∑' n : ℕ, g n := tsum_nonneg hg_nonneg
  have hC4_nonneg : 0 ≤ 16 * C ^ 4 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (pow_nonneg hc.le 4)
  refine ⟨16 * C ^ 4 * (∑' n : ℕ, g n) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hC4_nonneg hS_nonneg) zero_lt_one, ?_⟩
  intro U hU N v m t Δ hv0 hv hm ht hΔ
  have hU2_nonneg : 0 ≤ U ^ 2 := pow_nonneg hU.le 2
  have hCU_nonneg : 0 ≤ C / U := div_nonneg hc.le hU.le
  have hcoef_nonneg : 0 ≤ 16 * C ^ 4 / U ^ 2 := div_nonneg hC4_nonneg hU2_nonneg
  have hterm : ∀ n ∈ Finset.range N, |Δ n| ≤ (16 * C ^ 4 / U ^ 2) * g n := by
    intro n hn_mem
    have hn : n < N := Finset.mem_range.mp hn_mem
    have hm_nonneg : 0 ≤ m n := (hm n hn).1
    have hm_le : m n ≤ C * (16 * ((n : ℝ) ^ 4 + 1)) :=
      calc
        m n ≤ C * (n + 1 : ℝ) * Real.log (n + 2) ^ 3 := (hm n hn).2
        _ = C * ((n + 1 : ℝ) * Real.log (n + 2) ^ 3) := mul_assoc _ _ _
        _ ≤ C * (16 * ((n : ℝ) ^ 4 + 1)) :=
            mul_le_mul_of_nonneg_left (nat_mul_log_cube_le n) hc.le
    have hv_nonneg : 0 ≤ v n := (hv n hn).1
    have hv_le : v n ≤ ((2 : ℝ) / 3) ^ n * (C / U) :=
      (hv n hn).2.trans (mul_le_mul_of_nonneg_left hv0 (pow_nonneg hr_nonneg n))
    have ht_nonneg : 0 ≤ t n := (ht n hn).1
    have ht_le : t n ≤ C := (ht n hn).2
    have hA : C / U * m n ≤ (C / U) * (C * (16 * ((n : ℝ) ^ 4 + 1))) :=
      mul_le_mul_of_nonneg_left hm_le hCU_nonneg
    have hA_nonneg : 0 ≤ (C / U) * (C * (16 * ((n : ℝ) ^ 4 + 1))) :=
      (mul_nonneg hCU_nonneg hm_nonneg).trans hA
    have hB : C / U * m n * v n ≤
        ((C / U) * (C * (16 * ((n : ℝ) ^ 4 + 1)))) * (((2 : ℝ) / 3) ^ n * (C / U)) :=
      mul_le_mul hA hv_le hv_nonneg hA_nonneg
    have hB_nonneg :
        0 ≤ ((C / U) * (C * (16 * ((n : ℝ) ^ 4 + 1)))) * (((2 : ℝ) / 3) ^ n * (C / U)) :=
      (mul_nonneg (mul_nonneg hCU_nonneg hm_nonneg) hv_nonneg).trans hB
    have hC : C / U * m n * v n * t n ≤
        (((C / U) * (C * (16 * ((n : ℝ) ^ 4 + 1)))) * (((2 : ℝ) / 3) ^ n * (C / U))) * C :=
      mul_le_mul hB ht_le ht_nonneg hB_nonneg
    calc
      |Δ n| ≤ C / U * m n * v n * t n := hΔ n hn
      _ ≤ (((C / U) * (C * (16 * ((n : ℝ) ^ 4 + 1)))) *
            (((2 : ℝ) / 3) ^ n * (C / U))) * C := hC
      _ = (16 * C ^ 4 / U ^ 2) * g n := by
          dsimp only [g]
          ring
  calc
    |∑ n ∈ Finset.range N, Δ n|
      ≤ ∑ n ∈ Finset.range N, |Δ n| := Finset.abs_sum_le_sum_abs Δ (Finset.range N)
    _ ≤ ∑ n ∈ Finset.range N, (16 * C ^ 4 / U ^ 2) * g n := Finset.sum_le_sum hterm
    _ = (16 * C ^ 4 / U ^ 2) * ∑ n ∈ Finset.range N, g n :=
        (Finset.mul_sum (Finset.range N) g (16 * C ^ 4 / U ^ 2)).symm
    _ ≤ (16 * C ^ 4 / U ^ 2) * (∑' n : ℕ, g n) :=
        mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum (Finset.range N) (fun n _ ↦ hg_nonneg n))
          hcoef_nonneg
    _ = (16 * C ^ 4 * (∑' n : ℕ, g n)) / U ^ 2 :=
        div_mul_eq_mul_div₀ (16 * C ^ 4) (∑' n : ℕ, g n) (U ^ 2)
    _ ≤ (16 * C ^ 4 * (∑' n : ℕ, g n) + 1) / U ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hU2_nonneg

theorem weight_four (κ n : ℝ) (hk : 0 < κ) (hn : 0 ≤ n) :
    n ^ 4 ≤ 24 / κ ^ 4 * Real.exp (κ * n) := by
  have hx : 0 ≤ κ * n := mul_nonneg hk.le hn
  have h1 : (κ * n) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (κ * n) :=
    calc
      (κ * n) ^ 4 / (Nat.factorial 4 : ℝ)
        ≤ ∑ k ∈ Finset.range 5, (κ * n) ^ k / (Nat.factorial k : ℝ) :=
          Finset.single_le_sum (f := fun k ↦ (κ * n) ^ k / (Nat.factorial k : ℝ))
            (fun k _ ↦ div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _))
            (Finset.self_mem_range_succ 4)
      _ ≤ Real.exp (κ * n) := Real.sum_le_exp_of_nonneg hx 5
  have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact, div_le_iff₀' (by norm_num : (0 : ℝ) < 24), mul_pow] at h1
  rw [div_mul_eq_mul_div₀, le_div_iff₀' (pow_pos hk 4)]
  exact h1

end FixedU
