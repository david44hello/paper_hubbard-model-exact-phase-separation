-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BracketWeight
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

private def coeff (k : ℕ) := ((k:ℝ)+1)⁻¹ ^ 2

private lemma coeff_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, coeff k) ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    apply (add_le_add ih le_rfl).trans
    unfold coeff
    field_simp
    nlinarith

private lemma coeff_sub (S : Finset ℕ) (f : ℕ → ℕ) (hi : Set.InjOn f S) :
    (∑ j ∈ S, coeff (f j)) ≤ 2 := by
  classical
  let T := S.image f
  have hsub : T ⊆ Finset.range (T.sup id + 1) := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  rw [← Finset.sum_image hi]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    ((coeff_sum _).trans (sub_le_self _ (by positivity)))

private lemma coeff_left (i n : ℕ) :
    (∑ j ∈ (Finset.range n).filter (· < i), ‖((i:ℂ)-(j:ℂ))⁻¹‖^2) ≤ 2 := by
  have hi : Set.InjOn (fun j : ℕ => i-j-1) (↑((Finset.range n).filter (· < i)) : Set ℕ) := by
    intro a ha b hb he
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    dsimp only at he
    omega
  refine le_trans ?_ (coeff_sub _ _ hi)
  refine Finset.sum_le_sum fun j hj => ?_
  have hji := (Finset.mem_filter.mp hj).2
  have hu : (i:ℂ)-(j:ℂ) = (((i-j-1:ℕ):ℝ) + 1 : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ i-j),Nat.cast_sub (by omega : j ≤ i)]
    ring
  rw [hu,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact le_rfl

private lemma coeff_right (i n : ℕ) :
    (∑ j ∈ (Finset.range n).filter (i < ·), ‖((i:ℂ)-(j:ℂ))⁻¹‖^2) ≤ 2 := by
  have hi : Set.InjOn (fun j : ℕ => j-i-1) (↑((Finset.range n).filter (i < ·)) : Set ℕ) := by
    intro a ha b hb he
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    dsimp only at he
    omega
  refine le_trans ?_ (coeff_sub _ _ hi)
  refine Finset.sum_le_sum fun j hj => ?_
  have hji := (Finset.mem_filter.mp hj).2
  have hu : (j:ℂ)-(i:ℂ) = (((j-i-1:ℕ):ℝ) + 1 : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ j-i),Nat.cast_sub (by omega : i ≤ j)]
    ring
  rw [norm_inv,norm_sub_rev,hu,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact le_rfl

lemma spectral_coeff (i n : ℕ) :
    (∑ j ∈ Finset.range n, ‖((i:ℂ)-(j:ℂ))⁻¹‖^2) ≤ 4 := by
  have h := add_le_add (coeff_left i n) (coeff_right i n)
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib] at h
  norm_num at h
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_trichotomy j i with h|rfl|h
  · simp [h,h.not_gt]
  · simp
  · simp [h,h.not_gt]

end BeforeCut

end FixedU
