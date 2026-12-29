-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

theorem touch_sum (A : Finset V) (w : Finset V → ℝ) (B : ℝ)
    (hw : ∀ S, 0 ≤ w S) (h : ∀ x ∈ A, ∑ S : Finset V, (if x ∈ S then w S else 0) ≤ B) :
    (∑ S : Finset V, if Disjoint S A then 0 else w S) ≤ B * A.card := by
  calc
    _ ≤ ∑ S : Finset V, ∑ x ∈ A, if x ∈ S then w S else 0 := by
      apply sum_le_sum
      intro S _
      have hn (x : V) (_ : x ∈ A) : 0 ≤ if x ∈ S then w S else 0 := by
        split <;> [exact hw _; exact le_rfl]
      split
      · exact sum_nonneg hn
      · rename_i hf
        obtain ⟨x,hx,hA⟩ := not_disjoint_iff.mp hf
        simpa [hx] using single_le_sum hn hA
    _ ≤ _ := by
      rw [sum_comm]
      simpa [mul_comm] using sum_le_sum h

theorem short_sum (A E : Finset V) (w : Finset V → ℝ) (P : V → ℝ)
    (B : ℝ) (hw : ∀ S, 0 ≤ w S) (hp : ∀ x, 0 ≤ P x)
    (hloc : ∀ S, ¬ Disjoint S A → w S ≠ 0 → S ⊆ E)
    (h : ∀ x ∈ E, ∑ S : Finset V, (if x ∈ S then w S else 0) ≤ B) :
    (∑ S : Finset V, if Disjoint S A then 0 else w S * ∑ x ∈ S, P x) ≤
    B * ∑ x ∈ E, P x := by
  calc
    _ ≤ ∑ S : Finset V, ∑ x ∈ E, (if x ∈ S then w S else 0) * P x := by
      refine sum_le_sum fun S _ => ?_
      by_cases hz : w S = 0
      · simp [hz]
      split
      · refine sum_nonneg fun x _ => mul_nonneg ?_ (hp _)
        split <;> [exact hw _; exact le_rfl]
      · rename_i hS
        have eq : E.filter (· ∈ S) = S := by
          ext x; simp only [mem_filter]; exact and_iff_right_of_imp fun hx => hloc S hS hz hx
        simp only [ite_mul,zero_mul,← sum_filter,eq,mul_sum,le_refl]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h x hx) (hp x)

end FixedU
