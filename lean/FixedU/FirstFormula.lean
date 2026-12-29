-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RotationSeries
public import FixedU.PinchGrade
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

lemma skew (A B : Family d L) : bracket A B = -bracket B A := by
  funext S
  rw [Pi.neg_apply,bracket,bracket,Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.union_comm F T,Finset.inter_comm F T]
  split <;> simp

lemma same (A : Family d L) : bracket A A = 0 := by
  have h := skew A A
  have ht : (2:ℂ) • bracket A A = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

lemma bracket_plus_right (A B C : Family d L) :
    bracket A (B+C) = bracket A B + bracket A C := by
  funext S
  simp only [bracket,Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun F _ => ?_
  split
  · rw [mul_add,add_mul,add_sub_add_comm]
  · simp

lemma bracket_diff_left (A B C : Family d L) :
    bracket (A-B) C = bracket A C - bracket B C := by
  funext S
  simp only [bracket,Pi.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun F _ => ?_
  split
  · rw [sub_mul,mul_sub,sub_sub_sub_comm]
  · simp

lemma bracket_scale_left (A B : Family d L) (z : ℂ) :
    bracket (z • A) B = z • bracket A B := by
  funext S
  simp only [bracket,Pi.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun F _ => ?_
  split
  · rw [mul_smul_comm,smul_mul_assoc,smul_sub]
  · simp

lemma bracket_off (U : ℝ) :
    bracket (first d L U) (plus + minus) =
      (2:ℂ) • (((U⁻¹:ℝ):ℂ) • bracket plus minus) := by
  rw [first,bracket_scale_left,bracket_diff_left,bracket_plus_right,bracket_plus_right,
    same,same,zero_add,add_zero,skew minus plus,sub_neg_eq_add,smul_add,two_smul]

lemma first_kills_diagonal (U : ℝ) : diag (bracket (first d L U) vZeroTerm) = 0 := by
  rw [first,bracket_scale_left,bracket_diff_left,map_smul,map_sub,mixed_plus,
    mixed_minus,sub_zero,smul_zero]

theorem first_diagonal (U : ℝ) :
    let B : Family d L := vZeroTerm + (plus + minus)
    let F := first d L U
    diag (corrTerm F B (plus+minus) 0 + corrTerm F B (plus+minus) 1) =
      second d L U := by
  intro B F
  unfold B F
  rw [corr_zero,corr_one,add_sub_cancel_right,bracket_plus_right,bracket_off,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),two_smul]
  simp only [map_add,map_sub,map_smul,first_kills_diagonal,zero_diag,exchange_diag,second]
  abel

end BeforeCut

end FixedU
