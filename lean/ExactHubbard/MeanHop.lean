-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeanEnergy
public import ExactHubbard.WeightedHop
public import ExactHubbard.FullSplice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {x y : V d L} (f : Ensemble d L)

lemma weighted (h : x ≠ y) (a b : ℝ) :
    -(a*b) * f.avg (bondHopD x y) ≤ a^2 * count f x + b^2 * count f y := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Leaf.weighted_hopping (d := d) h (f.v i) a b
  simp only [← defect_mean (d := d),Finset.sum_add_distrib,← Finset.mul_sum] at hs
  simp only [count,Ensemble.avg,defect_mean,Finset.sum_add_distrib] at hs ⊢
  exact hs

lemma kinetic (h : x ≠ y) :
    -f.avg (bondHopD x y) ≤ count f x + count f y := by
  simpa using weighted f h 1 1

lemma hop_loss (h : x ≠ y) (a b : ℝ) :
    (Real.cos a * Real.cos b - 1) * f.avg (bondHopD x y) ≤
      Real.sin a^2 * count f x + Real.sin b^2 * count f y +
        (a-b)^2/2 * (count f x + count f y) := by
  have h₁ := weighted f h (Real.sin a) (Real.sin b)
  have h₂ := mul_le_mul_of_nonneg_left (kinetic f h)
    (sub_nonneg.mpr (Real.cos_le_one (a-b)))
  have h₃ := mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x := a-b))
    (add_nonneg (count_nonneg f x) (count_nonneg f y))
  rw [Real.cos_sub] at h₂ h₃
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Join
