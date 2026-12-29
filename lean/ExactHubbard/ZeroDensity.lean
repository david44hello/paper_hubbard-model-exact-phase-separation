-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThreeRegions
public import HubbardSurface.CellMeas
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Leaf
variable {U C₀ ε a₀ : ℝ} {Z : Interaction d}

lemma zero_minimum (hp : 0 < U) (hbulk : Z.Bulk U a₀) :
    Tendsto (fun n => -(Z.minimum U (side n) (torusSites d (side n)) /
      (torusSites d (side n):ℝ)) / exchangeJ U) atTop (𝓝 a₀) := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [side_top.eventually (hbulk _ (mul_pos (half_pos hd) hj))] with n hn
  rw [Real.dist_eq]
  have hh (x : ℝ) : -x / exchangeJ U - a₀ = -(x+a₀ * exchangeJ U) / exchangeJ U := by
    rw [neg_div,neg_div,add_div,mul_div_cancel_right₀ _ hj.ne']
    ring
  rw [hh,abs_div,abs_neg,abs_of_pos hj,div_lt_iff₀ hj]
  exact (hn (side_size n)).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hd) hj)

/-- At zero net charge the short part of the perturbation has zero
projected cost. The remaining bulk error is at most ε in exchange units. -/
theorem background (hu : Budget d U C₀) (hc : 0 ≤ C₀) (hZ : Z.Bounds U C₀ ε)
    (hbulk : Z.Bulk U a₀) :
    |a₀ - exchangeDensity d.toNat| ≤ ε := by
  have hp : 0 < U := by linarith only [hu.1]
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have ht := zero_minimum hp hbulk
  have hb := (exchange_density_tendsto d.toNat (by cases d <;> decide)).1
  apply le_of_tendsto ((ht.sub hb).abs)
  filter_upwards [side_top.eventually (cost_control _ _ _ hp hc Z hZ)] with n hn
  let L := side n
  let N := (torusSites d L:ℝ)
  let a := undopedMax (torusGraph d.toNat L)
  have hN : 0 < N := torusSites_pos_real d
  have h := compare ((by decide : 3 ≤ 4).trans (side_size n).1) hu hc (hn (side_size n))
    (Nat.zero_le _)
  rw [CellMeas.torusF_zero_eq_neg_mul_undopedMax d L U hp,loss,Nat.cast_zero,mul_zero,
    zero_add,Nat.sub_zero] at h
  change |-(Z.minimum U L (torusSites d L) / N) / exchangeJ U - a / (L:ℝ)^d.toNat| ≤ ε
  rw [← Nat.cast_pow]
  change |-(Z.minimum U L (torusSites d L) / N) / exchangeJ U - a / N| ≤ ε
  have he (v : ℝ) : -(v / N) / exchangeJ U - a/N =
      -(v - -(exchangeJ U*a)) / (exchangeJ U*N) := by field_simp; ring
  rw [he,abs_div,abs_neg,abs_of_pos (mul_pos hj hN),div_le_iff₀ (mul_pos hj hN),← mul_assoc]
  exact h

end ExactHubbard.Restore
