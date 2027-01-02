-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ChannelState
public import ExactHubbard.ChannelEffect
public import ExactHubbard.DefectCost
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] (f : Ensemble d L)

lemma avg_add (A B : Op d L) : f.avg (A+B) = f.avg A + f.avg B := by
  simp [Ensemble.avg,expect,inner_add_right,Finset.sum_add_distrib]

lemma avg_sub (A B : Op d L) : f.avg (A-B) = f.avg A - f.avg B := by
  simp [Ensemble.avg,expect,inner_sub_right,Finset.sum_sub_distrib]

lemma avg_real (r : ℝ) (A : Op d L) : f.avg ((r:ℂ) • A) = r * f.avg A := by
  simp only [Ensemble.avg,expect,LinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,
    Finset.mul_sum]

lemma avg_sum {ι : Type} (I : Finset ι) (A : ι → Op d L) :
    f.avg (∑ i ∈ I, A i) = ∑ i ∈ I, f.avg (A i) := by
  simp only [Ensemble.avg,Spin.expect_sum]
  exact Finset.sum_comm

lemma avg_norm (A : Op d L) : |f.avg A| ≤ onorm (d := d) A := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => unit_cost (d := d) A (f.v i)
  rw [← Finset.mul_sum,f.unit,mul_one] at h
  exact h

lemma avg_double (x : V d L) : 0 ≤ f.avg (doubleOp x) :=
  Finset.sum_nonneg fun _ _ => doubleOp_expect_nonneg _ _

lemma avg_empty (x : V d L) : 0 ≤ f.avg (emptyOp x) :=
  Finset.sum_nonneg fun _ _ => emptyOp_expect_nonneg _ _

lemma avg_defects {Z : Interaction d} {U C ε : ℝ} (hA : Z.BoundsAt U C ε L)
    (S : SetOfSites d L) : |f.avg (restrict Z.short L S)| ≤
      onorm (d := d) (restrict Z.short L S) * ∑ x ∈ S, count f x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Leaf.cost_defects S (restrict Z.short L S) (hA.1.2.1 S) (hA.2.2.1 S).2.2.2 (f.v i)
  rw [← Finset.mul_sum,Finset.sum_comm (t := S)] at h
  simp_rw [← defect_mean (d := d)] at h
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

lemma energy_formula (Z : Interaction d) (U a₀ μ : ℝ) (A : SetOfSites d L) (κ : V d L → ℝ) :
    f.energy Z U a₀ μ A κ =
      polaronR d U^2 * (f.avg (regionOp Z U A) - ∑ x ∈ A, κ x * f.avg (doubleOp x)) +
      a₀ * regionVol (d := d) U A - μ * f.avg (chargeOp A) := by
  simp only [Ensemble.energy,grand,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    f.unit,mul_one,Ensemble.avg]
  rw [Finset.sum_comm (t := A)]
  simp_rw [← Finset.mul_sum]

end ExactHubbard.Join
