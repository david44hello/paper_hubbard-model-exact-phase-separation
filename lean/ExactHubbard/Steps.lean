-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Envelope
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

lemma discrete_root {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ 2 * Real.sqrt (x+1) * (Real.sqrt (x+1) - Real.sqrt x) := by
  have h := sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)
  rw [sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt hx] at h
  linarith only [h,Real.sq_sqrt (show 0 ≤ x+1 by positivity)]

lemma difference_cost {B N E x : ℝ} (hb : 0 ≤ B) (_hn : 0 ≤ N) (hx : 0 ≤ x)
    (h : (x+1)*E ≤ Real.sqrt (2*N) * Real.sqrt (x+1) * (2*B)) :
    E ≤ 8*B*Real.sqrt N * (Real.sqrt (x+1) - Real.sqrt x) := by
  have hs : Real.sqrt (2*N) ≤ 2 * Real.sqrt N := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (Real.sqrt_nonneg N)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (x+1))) (show 0 ≤ 2*B by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (discrete_root hx)
    (show 0 ≤ 4 * B * Real.sqrt N * Real.sqrt (x+1) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < x+1 by positivity)
  apply (h.trans h₁).trans
  have h₃ := congrArg
    (fun t : ℝ => 8*B*Real.sqrt N * t * (Real.sqrt (x+1) - Real.sqrt x))
    (Real.sq_sqrt (show 0 ≤ x+1 by positivity))
  linarith only [h₂,h₃]

lemma root_difference {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y-x) := by
  rw [sub_le_iff_le_add]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt (sub_nonneg.mpr hy),Real.sq_sqrt hx]
  linarith only [show 0 ≤ 2*Real.sqrt (y-x)*Real.sqrt x by positivity]

lemma telescope {E : ℕ → ℝ} {C : ℝ} {m n N : ℕ}
    (hc : 0 ≤ C) (hm : m ≤ n) (hn : n ≤ N)
    (h₁ : ∀ i < N, E i - E (i+1) ≤ C * (Real.sqrt ((i:ℝ)+1) - Real.sqrt i))
    (h₂ : ∀ i < N, E (i+1) - E i ≤ C * (Real.sqrt (N-i:ℝ) - Real.sqrt (N-((i:ℝ)+1)))) :
    |E n - E m| ≤ C * Real.sqrt ((n:ℝ)-m) := by
  have he : E m - E n ≤ C * (Real.sqrt n - Real.sqrt m) ∧
      E n - E m ≤ C * (Real.sqrt (N-m:ℝ) - Real.sqrt (N-n:ℝ)) := by
    induction n, hm using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      rw [Nat.cast_succ]
      exact ⟨by linarith only [ha,h₁ i hn],by linarith only [hb,h₂ i hn]⟩
  have hr := root_difference (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_le.mpr hm)
  have ht := root_difference (sub_nonneg.mpr (Nat.cast_le.mpr hn : (n:ℝ) ≤ N))
    (sub_le_sub_left (Nat.cast_le.mpr hm) (N:ℝ))
  rw [show (N:ℝ)-m-(N-n:ℝ) = (n:ℝ)-m by ring] at ht
  rw [abs_le]
  exact ⟨by linarith only [he.1,mul_le_mul_of_nonneg_left hr hc],
    he.2.trans (mul_le_mul_of_nonneg_left ht hc)⟩

end ExactHubbard.Full
