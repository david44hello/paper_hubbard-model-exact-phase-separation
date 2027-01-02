-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReadScale
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c C : ℝ} {i : ℕ} {a : V d L} {Z : Interaction d}

def tagWeight (U b c : ℝ) (i : ℕ) (m : Mark) :=
  if m = .none then 0 else (if mixedTag m then (1:ℝ) else 0) + G.noise U b c i ^ 2

def debit (U b c D : ℝ) : ReadCost d L :=
  fun i a m X => D * G.perBlock U b c i a X * G.tagWeight U b c i m

lemma debit_none (U b c D : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) :
    G.debit U b c D i a .none X = 0 := by simp [debit,tagWeight]

lemma debit_mean (U b c D : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) :
    let v := G.u U X i a
    ∑ m ∈ labels i, G.readWeight U b c i m v ^ 2 * G.debit U b c D i a m X =
      D * G.perBlock U b c i a X *
        (G.readWeight U b c i .neither v ^ 2 + G.noise U b c i ^ 2) := by
  intro v
  have hmass : ∑ m ∈ labels i, G.readWeight U b c i m v ^ 2 = 1 := by
    rw [labels,Finset.sum_filter,G.mark_total]
  have hm : (∑ m ∈ labels i, if mixedTag m then G.readWeight U b c i m v ^ 2 else 0) =
      G.readWeight U b c i .neither v ^ 2 := by
    rw [sum_labels]
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      rcases fineLabel_cases v with h|h|h <;>
        simp [mixedTag,G.readWeight_fine U b c i v (m := .negative) (by simp),
          G.readWeight_fine U b c i v (m := .high) (by simp),
          G.readWeight_fine U b c i v (m := .thin) (by simp),h]
    · simp [hi,mixedTag]
  calc
    _ = D * G.perBlock U b c i a X *
        ((∑ m ∈ labels i, if mixedTag m then G.readWeight U b c i m v ^ 2 else 0) +
        (∑ m ∈ labels i, G.readWeight U b c i m v ^ 2) * G.noise U b c i ^ 2) := by
      rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hn := admissible_present (Finset.mem_filter.mp hm).2
      rw [debit,tagWeight,ite_eq_right hn]
      split <;> ring
    _ = _ := by rw [hm,hmass,one_mul]

def FineBound (Z : Interaction d) (U b c : ℝ) : Prop :=
  ∀ a ∈ G.centers 0, ∀ X, G.readWeight U b c 0 .neither (G.u U X 0 a) ≠ 0 →
    ∀ second : Bool, price Z U (G.fineMask U a second) X ≤ G.perBlock U b c 0 a X

lemma fine_charge (hu : 0 < U) (hb : 0 < b) (hc : 0 < c)
    (hf : G.FineBound Z U b c) (ha : a ∈ G.centers i) (X : Occupation d L) :
    (if i = 0 then G.readWeight U b c i .neither (G.u U X i a)^2 * G.finePrice Z U a X else 0) ≤
      2 * G.perBlock U b c i a X * G.readWeight U b c i .neither (G.u U X i a)^2 := by
  have hp := G.per_pos hu hb hc i a X
  split
  · rename_i hi; subst i
    by_cases hx : G.readWeight U b c 0 .neither (G.u U X 0 a) = 0
    · simp [hx]
    have h := hf a ha X hx
    have h₂ := (mul_le_mul_of_nonneg_left (h true)
      (sq_nonneg (Real.sin (G.fineMask U a false X)))).trans
        (mul_le_of_le_one_left hp.le (sin_square _))
    rw [mul_comm _ (G.finePrice _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (by unfold finePrice; linarith only [h false,h₂])
      (sq_nonneg _)
  · positivity

end ExactHubbard.Layout
