-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.GeneratorStep
public import FixedU.LieMajorant
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {U κ κ' : ℝ} {A : Family d L}

lemma weight_diff (κ : ℝ) (A B : Family d L) :
    weight κ (A-B) ≤ weight κ A + weight κ B := by
  rw [sub_eq_add_neg]
  apply (weight_add _ _ _).trans
  apply add_le_add le_rfl
  have h := weight_scale κ B (-1)
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using h

lemma high_bound (κ : ℝ) (A : Family d L) : weight κ (high A) ≤ 2 * weight κ A := by
  rw [high,two_mul]
  exact (weight_diff _ _ _).trans (add_le_add le_rfl (diag_bound _ _))

def stepRate (κ κ' U : ℝ) (A : Family d L) :=
  16 * weight κ (generator U A) / (κ - κ')

lemma step_nonneg (h : κ' < κ) (U : ℝ) (A : Family d L) : 0 ≤ stepRate κ κ' U A := by
  unfold stepRate
  exact div_nonneg (mul_nonneg (by norm_num) (weight_nn _ _)) (sub_nonneg.mpr h.le)

lemma step_ratio (hu : 0 < U) (h : κ' < κ) (A : Family d L) :
    stepRate κ κ' U A ≤ 32 * weight κ (high A) / (U * (κ - κ')) := by
  have hm := mul_le_mul_of_nonneg_left (generator_weight A hu κ) (by norm_num : (0:ℝ) ≤ 16)
  apply (div_le_div_of_nonneg_right hm (sub_nonneg.mpr h.le)).trans_eq
  rw [← div_div]
  ring

lemma shifted_weight (A : Family d L) (k : ℕ) :
    weight κ (((k+1).factorial:ℂ)⁻¹ • A) ≤ weight κ ((k.factorial:ℂ)⁻¹ • A) := by
  rw [Nat.factorial_succ,Nat.cast_mul,mul_comm, mul_inv_rev,← smul_smul]
  apply (weight_scale _ _ _).trans
  apply mul_le_of_le_one_left (weight_nn _ _)
  rw [norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)

theorem step_coefficient (hκ' : 0 ≤ κ') (hκ : κ' < κ) (U : ℝ) (A : Family d L) (k : ℕ) :
    weight κ' (stepTerm U A k) ≤ (stepRate κ κ' U A)^k * (3 * weight κ A) := by
  let F := generator U A
  have h0 := weight_inv_factorial_smul_adPower_le F A hκ' hκ k
  have h1 := weight_inv_factorial_smul_adPower_le F (high A) hκ' hκ k
  have hn := pow_nonneg (step_nonneg hκ U A) k
  apply (weight_diff κ' _ _).trans
  apply (add_le_add h0 ((shifted_weight _ _).trans h1)).trans
  have hv := mul_le_mul_of_nonneg_left (high_bound κ A) hn
  unfold F
  unfold stepRate at hv ⊢
  linarith only [hv]

end BeforeCut

end FixedU
