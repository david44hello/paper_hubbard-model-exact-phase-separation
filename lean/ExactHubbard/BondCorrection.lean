-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RunRecord
public import ExactHubbard.CubicLoss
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

open Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {A S : Region d L} {U R C₀ μ ε a₀ : ℝ}
    {Z : Interaction d} {f : Ensemble d L} {κ : Type} [Fintype κ]
    {F : TJConf (V d L) → EuclideanSpace ℂ κ}

lemma product_loss {K J c H h P p Q q B : ℝ}
    (hk : 0 ≤ K) (hj : 0 ≤ J) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hp : |P| ≤ 13) (hp' : |p| ≤ 13) (hq : |Q| ≤ 13) (hq' : |q| ≤ 13)
    (he : h-J*p ≤ H-J*P+136*B) :
    K/2 * (c*H - J*Q) - K/2 * (c*h - J*q) ≤
    K/2 * (H-J*P) - K/2 * (h-J*p) + 68*(K*(1-c)*B) + 26*(K*J) := by
  have h₁ := mul_le_mul_of_nonneg_left he (mul_nonneg hk (sub_nonneg.mpr hc.2))
  have h₂ : c * (P-p) ≤ 26 := by
    have h := mul_le_mul_of_nonneg_left
      (show P-p ≤ 26 by linarith only [(abs_le.mp hp).2,(abs_le.mp hp').1]) hc.1
    linarith only [h,hc.2]
  have h₃ := mul_le_mul_of_nonneg_left
    (show c*(P-p)-(Q-q) ≤ 52 by linarith only [h₂,(abs_le.mp hq).1,(abs_le.mp hq').2])
    (mul_nonneg hk hj)
  linarith only [h₁,h₃]

lemma step_angles {x y : V d L} (hx : x ∈ A) (hy : y ∈ A)
    (h : (torusGraph d.toNat L).Adj x y) (hr : 1 ≤ R) (S : Region d L) (f : Ensemble d L) :
    let θ := thetaS d R S A
    R^2 * (1-Real.cos (θ x)*Real.cos (θ y)) * f.avg (doubleOp x) ≤
      257 * (R^2 * Real.sin (θ x)^2 * f.avg (doubleOp x)) + 256 * (1/R^d.toNat) := by
  intro θ
  have hh : 1-Real.cos (θ x)*Real.cos (θ y) ≤ 257*Real.sin (θ x)^2 + 256*(1/R)^6 := by
    have h₁ := cos_combine (theta_cos R A S x) (theta_cos R A S y)
    have h₂ := theta_near (zero_lt_one.trans_le hr) hx hy h S
    unfold θ
    linarith only [h₁,h₂]
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg R))
    (avg_double f x)
  have h₄ := mul_le_of_le_one_right (show 0 ≤ R^2*(1/R)^6 by positivity) (double_cap f x)
  linarith only [h₃,h₄,small_sixth d hr]

def savedD (R : ℝ) (θ : V d L → ℝ) (f : Ensemble d L) (x : V d L) :=
  R^2 * Real.sin (θ x)^2 * f.avg (doubleOp x)

def bondDebit (R : ℝ) (S A : Region d L) (f : Ensemble d L) (x : V d L) :=
  17476 * savedD (d := d) R (thetaS d R S A) f x +
    if x ∈ lostSites d R S A then 35000 * (1/R^d.toNat) else 0

lemma debit_nonneg (hr : 1 ≤ R) (S A : Region d L) (f : Ensemble d L) (x : V d L) :
    0 ≤ bondDebit R S A f x := by
  have := avg_double f x
  unfold bondDebit savedD
  split <;> positivity

lemma debit_two (hr : 1 ≤ R) (S A : Region d L) (f : Ensemble d L) (x y : V d L)
    (he : x ∈ lostSites d R S A ∨ y ∈ lostSites d R S A) :
    let θ := thetaS d R S A
    17476 * (savedD (d := d) R θ f x + savedD (d := d) R θ f y) + 35000 * (1/R^d.toNat) ≤
      bondDebit R S A f x + bondDebit R S A f y := by
  intro θ
  have hh : 0 ≤ 1/R^d.toNat := by positivity
  unfold bondDebit θ
  split_ifs <;> first | linarith only [hh] | tauto

end ExactHubbard.Coherent
