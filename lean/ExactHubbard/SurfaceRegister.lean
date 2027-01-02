-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectedSurface
public import HubbardCoexistence.Phys.PhaseSplit.Scaled
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {κ : Type} [Fintype κ]

lemma kinetic_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) :
    (∑ i, kinetic d I (fun η => F η i)) = kinetic d I F := by
  unfold kinetic
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => (ordCost_euclid _ _ _ F).symm

lemma occupation_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) :
    (∑ i, occupation d I (fun η => F η i)) = occupation d I F := by
  unfold occupation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]

lemma singlets_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) :
    (∑ i, singlets d I (fun η => F η i)) = singlets d I F := by
  unfold singlets
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold qf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Finset.mul_sum,PiLp.inner_apply]

lemma surface_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) (R m : ℝ) :
    (∑ i, surfaceEnergy d R m I (fun η => F η i)) = surfaceEnergy d R m I F := by
  have he : ∑ i, nsq (fun η => F η i) = nsq F := by
    unfold nsq
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun η _ => (PiLp.norm_sq_eq_of_L2 _ (F η)).symm
  unfold surfaceEnergy
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,he,
    kinetic_register,occupation_register,singlets_register]


lemma surface_scale (I : Region d L) (F : TJConf (V d L) → ℂ) (R m : ℝ)
    {q : ℝ} (hq : 0 ≤ q) :
    surfaceEnergy d R m I (fun ζ => (Real.sqrt q : ℂ) * F ζ) =
      q * surfaceEnergy d R m I F := by
  let r := Real.sqrt q
  have hr : r^2 = q := Real.sq_sqrt hq
  have hc : (fun ζ => (Real.sqrt q : ℂ) * F ζ) = (fun ζ => r • F ζ) := by
    funext ζ
    rw [Complex.real_smul]
  have ho : occupation d I (fun ζ => r • F ζ) = q * occupation d I F := by
    rw [occupation,occupation,Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [Split.norm_smul_sq,hr,mul_left_comm]
  rw [hc,surfaceEnergy,surfaceEnergy,ho,nsq_smul,hr]
  simp only [kinetic,singlets,Split.ordCost_smul,qf_smul,← Finset.mul_sum,hr]
  ring

def increment {κ : Type} [Fintype κ] (d : Dim) {L : ℕ} [NeZero L]
    (A B : Region d L) (R m : ℝ) (F : TJConf (V d L) → EuclideanSpace ℂ κ) :=
  surfaceEnergy d R m Finset.univ F - surfaceEnergy d R m A F - surfaceEnergy d R m B F

lemma increment_register (F : TJConf (V d L) → EuclideanSpace ℂ κ) (R m : ℝ) :
    increment d A B R m F = ∑ i, surfaceDiff d A B R m (fun ζ => F ζ i) := by
  rw [increment]
  simp only [surfaceDiff,Finset.sum_sub_distrib,surface_register]

lemma diff_scale (F : TJConf (V d L) → ℂ) (R m : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    surfaceDiff d A B R m (fun ζ => (Real.sqrt q : ℂ) * F ζ) =
      q * surfaceDiff d A B R m F := by
  simp only [surfaceDiff,surface_scale _ _ _ _ hq,mul_sub]

end ExactHubbard.Coherent
