-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripBond
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U μ B : ℝ}

namespace Strip
variable (T : Strip d L U) (f : Ensemble d L)

lemma sine_empty (x : V d L) : Real.sin (T.θ x)^2 * f.avg (emptyOp x) ≤ T.fee f x := by
  by_cases h : x ∈ T.S
  · rw [fee,ite_eq_left (T.sub h),count_eq]
    exact (mul_le_of_le_one_left (avg_empty _ _) (by
      nlinarith [Real.sin_sq_add_cos_sq (T.θ x),sq_nonneg (Real.cos (T.θ x))])).trans
      (le_add_of_nonneg_right (avg_double _ _))
  · rw [T.zero x h,Real.sin_zero,zero_pow two_ne_zero,zero_mul]
    exact T.fee_nn f x

lemma atom_change (hu : 24 ≤ U) (hm : μ ∈ Set.Icc (0:ℝ) B)
    (a₀ : ℝ) (κ : V d L → ℝ) (x : V d L) (hk : κ x ≤ U/4) :
    atom (T.applyTo f) U a₀ μ κ x + 4 * (d.toNat:ℝ) * T.debit f x ≤
      atom f U a₀ μ κ x + (B+68*d.toNat) * T.fee f x := by
  have hd : 4*(d.toNat:ℝ) ≤ U-2*d.toReal-κ x := by
    have hd₁ : (d.toNat:ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
    have hd₂ : d.toReal ≤ 3 := by cases d <;> norm_num [Dim.toReal]
    linarith only [hu,hk,hd₁,hd₂]
  have hs := mul_le_mul_of_nonneg_right hd (T.saved_nn f x)
  have he := mul_le_mul_of_nonneg_left (T.sine_empty f x) hm.1
  have hμ := mul_nonneg hm.1 (mul_nonneg (sq_nonneg (Real.sin (T.θ x))) (avg_double f x))
  rw [atom,atom,T.double_eq,T.empty_eq,sine_loss,debit]
  unfold saved at hs ⊢
  linarith only [hs,he,hμ,mul_le_mul_of_nonneg_right hm.2 (T.fee_nn f x)]

lemma atom_total (hu : 24 ≤ U) (hm : μ ∈ Set.Icc (0:ℝ) B)
    (a₀ : ℝ) (κ : V d L → ℝ) (hk : ∀ x, κ x ≤ U/4) (A : SetOfSites d L) :
    (∑ x ∈ A, atom (T.applyTo f) U a₀ μ κ x) + 4 * (d.toNat:ℝ) * ∑ x ∈ A, T.debit f x ≤
      ∑ x ∈ A, atom f U a₀ μ κ x + (B+68*d.toNat) * ∑ x ∈ A, T.fee f x := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => T.atom_change f hu hm a₀ κ x (hk x)

end Strip

end ExactHubbard.Join
