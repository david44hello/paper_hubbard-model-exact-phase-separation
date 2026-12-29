-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Price
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter WeakExchange

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma abs_sum_sub_sum_le (f : V → ℝ) (A B : Finset V) (M : ℝ)
    (hcard : A.card = B.card) (hd : ∀ x ∈ A, ∀ y ∈ B, |f x - f y| ≤ M) :
    |(∑ x ∈ A, f x) - ∑ y ∈ B, f y| ≤ (B.card : ℝ) * M := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    have hB : B = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans h0)
    simp [hA, hB]
  · have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hpos
    have hdouble : ∑ x ∈ A, ∑ y ∈ B, (f x - f y) =
        (A.card : ℝ) * ((∑ x ∈ A, f x) - ∑ y ∈ B, f y) := by
      calc ∑ x ∈ A, ∑ y ∈ B, (f x - f y)
          = ∑ x ∈ A, ((B.card : ℝ) * f x - ∑ y ∈ B, f y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (B.card : ℝ) * (∑ x ∈ A, f x) - (A.card : ℝ) * ∑ y ∈ B, f y := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = (A.card : ℝ) * ((∑ x ∈ A, f x) - ∑ y ∈ B, f y) := by
              rw [← hcard]
              ring
    have hbound : (A.card : ℝ) * |(∑ x ∈ A, f x) - ∑ y ∈ B, f y| ≤
        (A.card : ℝ) * ((B.card : ℝ) * M) := by
      calc (A.card : ℝ) * |(∑ x ∈ A, f x) - ∑ y ∈ B, f y|
          = |(A.card : ℝ)| * |(∑ x ∈ A, f x) - ∑ y ∈ B, f y| := by
              rw [abs_of_pos hApos]
        _ = |(A.card : ℝ) * ((∑ x ∈ A, f x) - ∑ y ∈ B, f y)| :=
              (abs_mul _ _).symm
        _ = |∑ x ∈ A, ∑ y ∈ B, (f x - f y)| := by
              rw [hdouble]
        _ ≤ ∑ x ∈ A, |∑ y ∈ B, (f x - f y)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ A, ∑ y ∈ B, |f x - f y| :=
              Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, M :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hd x hx y hy
        _ = (A.card : ℝ) * ((B.card : ℝ) * M) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hbound hApos

theorem many_move_count (χ : V → ℝ) (X Y S : Finset V) (t : ℝ)
    (ht : 0 ≤ t) (hout : X \ S = Y \ S) (hcount : (X ∩ S).card = (Y ∩ S).card)
    (hd : ∀ x ∈ S, ∀ y ∈ S, |χ x ^ 2 - χ y ^ 2| ≤ t * S.card) :
    |blockCount χ X - blockCount χ Y| ≤ t * (S.card : ℝ) ^ 2 := by
  have hout' : X ∩ Sᶜ = Y ∩ Sᶜ := by
    rw [← Finset.sdiff_eq_inter_compl X S, ← Finset.sdiff_eq_inter_compl Y S, hout]
  have hX : (∑ x ∈ X ∩ S, χ x ^ 2) + ∑ x ∈ Y ∩ Sᶜ, χ x ^ 2 = blockCount χ X := by
    rw [← hout', ← Finset.sdiff_eq_inter_compl X S]
    exact Finset.sum_inter_add_sum_sdiff X S (fun x => χ x ^ 2)
  have hY : (∑ x ∈ Y ∩ S, χ x ^ 2) + ∑ x ∈ Y ∩ Sᶜ, χ x ^ 2 = blockCount χ Y := by
    rw [← Finset.sdiff_eq_inter_compl Y S]
    exact Finset.sum_inter_add_sum_sdiff Y S (fun x => χ x ^ 2)
  have hsplit : blockCount χ X - blockCount χ Y =
      (∑ x ∈ X ∩ S, χ x ^ 2) - ∑ x ∈ Y ∩ S, χ x ^ 2 := by
    linarith [hX, hY]
  calc |blockCount χ X - blockCount χ Y|
      = |(∑ x ∈ X ∩ S, χ x ^ 2) - ∑ x ∈ Y ∩ S, χ x ^ 2| := by rw [hsplit]
    _ ≤ ((Y ∩ S).card : ℝ) * (t * S.card) :=
        abs_sum_sub_sum_le (fun x => χ x ^ 2) (X ∩ S) (Y ∩ S) (t * S.card) hcount
          (fun x hx y hy => hd x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2)
    _ ≤ (S.card : ℝ) * (t * S.card) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
          (mul_nonneg ht (Nat.cast_nonneg S.card))
    _ = t * (S.card : ℝ) ^ 2 := by ring

theorem many_move_angle (χ : V → ℝ) (X Y S : Finset V) (t A r : ℝ)
    (ht : 0 ≤ t) (ha : 0 ≤ A) (hout : X \ S = Y \ S)
    (hcount : (X ∩ S).card = (Y ∩ S).card)
    (hd : ∀ x ∈ S, ∀ y ∈ S, |χ x ^ 2 - χ y ^ 2| ≤ t * S.card)
    (hr : t * (S.card : ℝ)^2 ≤ r) (α : ℝ → ℝ)
    (hl : LocalSlope α (blockCount χ X) r A) :
    |α (blockCount χ Y) - α (blockCount χ X)| ^ 2 ≤ A^2 * t^2 * (S.card : ℝ)^4 := by
  have hdiff : |blockCount χ Y - blockCount χ X| ≤ t * (S.card : ℝ) ^ 2 :=
    many_move_count χ Y X S t ht hout.symm hcount.symm hd
  have hα : |α (blockCount χ Y) - α (blockCount χ X)| ≤ A * (t * (S.card : ℝ) ^ 2) :=
    (hl (blockCount χ Y) (hdiff.trans hr)).trans (mul_le_mul_of_nonneg_left hdiff ha)
  calc |α (blockCount χ Y) - α (blockCount χ X)| ^ 2
      ≤ (A * (t * (S.card : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα 2
    _ = A ^ 2 * t ^ 2 * (S.card : ℝ) ^ 4 := by ring

end FixedU
