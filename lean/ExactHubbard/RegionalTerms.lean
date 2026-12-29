-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeanHop
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] (f : Ensemble d L) (Z : Interaction d) (U a₀ μ : ℝ)

def atom (f : Ensemble d L) (U a₀ μ : ℝ) (κ : V d L → ℝ) (x : V d L) : ℝ :=
  polaronR d U ^ 2 * ((U-2*d.toReal-κ x) * f.avg (doubleOp x)) +
    a₀ / polaronR d U ^ d.toNat - μ * (f.avg (emptyOp x) - f.avg (doubleOp x))

def link (f : Ensemble d L) (U : ℝ) (x y : V d L) : ℝ :=
  if (torusGraph d.toNat L).Adj x y then
    polaronR d U ^ 2 / 2 * f.avg (bondEnergy U x y) else 0

def internal (f : Ensemble d L) (Z : Interaction d) (U : ℝ) (S : SetOfSites d L) :=
  polaronR d U ^ 2 * f.avg (Z.term L S)

lemma avg_zero : f.avg 0 = 0 := by simp [Ensemble.avg,expect]

lemma atom_sum (κ : V d L → ℝ) (A : SetOfSites d L) :
    ∑ x ∈ A, atom f U a₀ μ κ x = polaronR d U ^ 2 *
      ((U-2*d.toReal)*f.avg (localDoublons A) - ∑ x ∈ A, κ x * f.avg (doubleOp x)) +
        a₀ * regionVol (d := d) U A - μ * f.avg (chargeOp A) := by
  simp only [atom,chargeOp,localVacancies,localDoublons,avg_sub,avg_sum,
    sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,regionVol]
  ring

lemma link_sum (A : SetOfSites d L) :
    ∑ x ∈ A, ∑ y ∈ A, link f U x y = polaronR d U ^ 2 *
      f.avg (((1:ℂ)/2) • (∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then
        bondEnergy (d := d) U x y else 0)) := by
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by norm_num,avg_real]
  simp only [avg_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold link
  split
  · ring
  · rw [avg_zero]; ring

theorem regional (A : SetOfSites d L) (κ : V d L → ℝ) :
    f.energy Z U a₀ μ A κ =
      ∑ x ∈ A, atom f U a₀ μ κ x + ∑ x ∈ A, ∑ y ∈ A, link f U x y +
      ∑ S ∈ A.powerset, internal f Z U S := by
  rw [energy_formula,atom_sum,link_sum,regionOp,avg_add,avg_add,
    avg_real f (U-2*d.toReal),avg_sum f A.powerset]
  simp only [internal,← Finset.mul_sum]
  ring

lemma link_eq {x y : V d L} (h : (torusGraph d.toNat L).Adj x y) :
    link f U x y = polaronR d U ^ 2/2 * (f.avg (bondHopD x y) + f.avg (emptyOp x) +
      f.avg (emptyOp y) - exchangeJ U * f.avg (singletOp x y)) := by
  rw [link,ite_eq_left h,bondEnergy,avg_sub,avg_real,avg_add,avg_add]

end ExactHubbard.Join
