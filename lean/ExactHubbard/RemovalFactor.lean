-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FillKernel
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

variable {W : Type} [Fintype W] [DecidableEq W] {x : W} {S D : Finset W}
    (θ : W → ℝ) (ζ η : TJConf W) (M : Entries W)

def keptWeight (θ : W → ℝ) (S : Finset W) (ζ : TJConf W) :=
  ∏ y ∈ S, retainFactor y (θ y) ζ

def cutCoeff (θ : W → ℝ) (S D : Finset W) (ζ : TJConf W) : ℝ :=
  if ValidRemoval 0 D ζ then remSign (stdSign W) D ζ *
    (∏ z ∈ D, Real.sin (θ z)) * keptWeight θ S ζ else 0

lemma coeff_stay (hx : x ∉ S) (D : Finset W) :
    cutCoeff θ (insert x S) D ζ = retainFactor x (θ x) ζ * cutCoeff θ S D ζ := by
  unfold cutCoeff keptWeight
  rw [Finset.prod_insert hx]
  split <;> ring

lemma rem_unfill {ζ : TJConf W} (hx : ζ x = some 0) (D : Finset W) :
    remSign (stdSign W) D (unfillHoles {x} ζ) =
      (∏ z ∈ D, (stdSign W).sgn z x) * remSign (stdSign W) D ζ := by
  rw [remSign,unfill_one,remSign,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun z _ => Finset.prod_insert (by simp [hx])

omit [Fintype W] in
lemma unfill_twice (x : W) (D : Finset W) :
    unfillHoles D (unfillHoles {x} ζ) = unfillHoles (insert x D) ζ := by
  funext y
  by_cases he : y = x <;> simp [unfillHoles,he]

lemma coeff_hit (hx : x ∉ S) (hd : D ⊆ S) :
    cutCoeff θ (insert x S) (insert x D) ζ =
      if ζ x = some 0 then
        Real.sin (θ x) * remSign (stdSign W) {x} ζ *
          (∏ z ∈ D, (stdSign W).sgn z x) * cutCoeff θ S D (unfillHoles {x} ζ)
      else 0 := by
  have hx' : x ∉ D := fun h => hx (hd h)
  have hneq (y) (hy : y ∈ S) : y ≠ x := fun he => hx (he ▸ hy)
  have hv : ValidRemoval 0 (insert x D) ζ ↔
      ζ x = some 0 ∧ ValidRemoval 0 D (unfillHoles {x} ζ) := by
    simp only [ValidRemoval,Finset.forall_mem_insert]
    exact and_congr_right fun _ => forall₂_congr fun y hy => by
      simp [unfillHoles,hneq y (hd hy)]
  have hw : keptWeight θ S (unfillHoles {x} ζ) = keptWeight θ S ζ :=
    Finset.prod_congr rfl fun y hy => by simp [retainFactor,unfillHoles,hneq y hy]
  by_cases he : ζ x = some 0
  · have hr : remSign (stdSign W) (insert x D) ζ =
        remSign (stdSign W) {x} ζ * remSign (stdSign W) D ζ := by
      rw [remSign,Finset.prod_insert hx',remSign,Finset.prod_singleton,remSign]
    have hs : (∏ z ∈ D, (stdSign W).sgn z x) * (∏ z ∈ D, (stdSign W).sgn z x) = 1 :=
      prod_mul_self_eq_one _ _ fun z => (stdSign W).sq_one z x
    have hk : keptWeight θ (insert x S) ζ = keptWeight θ S ζ := by
      rw [keptWeight,Finset.prod_insert hx,retainFactor,ite_eq_right (by simp [he]),one_mul]
      rfl
    simp only [↓reduceIte,cutCoeff,hv,he,true_and,hr,rem_unfill he,hw,hk,Finset.prod_insert hx']
    split
    · linear_combination
        -(Real.sin (θ x) * remSign (stdSign W) {x} ζ * remSign (stdSign W) D ζ *
          (∏ z ∈ D, Real.sin (θ z)) * keptWeight θ S ζ) * hs
    ring
  rw [ite_eq_right he,cutCoeff,ite_eq_right (fun h => he (hv.mp h).1)]

end ExactHubbard.Coherent
