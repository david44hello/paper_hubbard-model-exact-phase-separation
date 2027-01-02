-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StepRecord
public import WeakExchange.EdgeRemovalsBoxes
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

lemma sixth_le {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (he : b ≤ a + u) :
    b^6 ≤ 64 * (a^6 + u^6) := by
  rcases le_total a u with h|h
  · have hh := pow_le_pow_left₀ hb (by linarith only [h,he] : b ≤ 2*u) 6
    linarith only [hh,show 0 ≤ a^6 by positivity]
  have hh := pow_le_pow_left₀ hb (by linarith only [h,he] : b ≤ 2*a) 6
  linarith only [hh,show 0 ≤ u^6 by positivity]

lemma cutoff_compare {a b u : ℝ} (h : |a-b| ≤ u) :
    Real.sin (cutoffProfile b)^2 ≤ 256 * (Real.sin (cutoffProfile a)^2 + u^6) := by
  have hd := abs_clamp01_sub_le (4-b) (4-a)
  rw [show 4-b-(4-a) = a-b by ring] at hd
  have ht := sixth_le (clamp01_nonneg (4-a)) (clamp01_nonneg (4-b)) ((abs_nonneg _).trans h)
    (by linarith only [(abs_le.mp (hd.trans h)).2])
  have hp : (Real.pi/2)^2 ≤ 4 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
  refine (sin_sq_cutoffProfile_le b).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ clamp01 (4-b)^6 by positivity),
    ht,clamp01_pow_six_le_sin_sq a]

lemma cos_combine {a b : ℝ} (ha : 0 ≤ Real.cos a) (hb : 0 ≤ Real.cos b) :
    1 - Real.cos a * Real.cos b ≤ Real.sin a^2 + Real.sin b^2 := by
  nlinarith [Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b,Real.cos_le_one a,
    Real.cos_le_one b]

lemma theta_cos (R : ℝ) (A S : Region d L) (x : V d L) :
    0 ≤ Real.cos (thetaS d R S A x) := by
  have h := thetaS_mem_Icc d R S A x
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,h.1],h.2⟩

lemma theta_near (hr : 0 < R) {x y : V d L} (hx : x ∈ A) (hy : y ∈ A)
    (ha : (torusGraph d.toNat L).Adj x y) (S : Region d L) :
    Real.sin (thetaS d R S A y)^2 ≤
      256 * (Real.sin (thetaS d R S A x)^2 + (1/R)^6) := by
  rw [thetaS,thetaS,ite_eq_left hx,ite_eq_left hy]
  apply cutoff_compare
  apply (abs_scaledDist_sub_le hr S x y).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast torusMaxDist_le_one_of_adj_removal ha) hr.le

lemma small_sixth (d : Dim) (hr : 1 ≤ R) : R^2 * (1/R)^6 ≤ 1/R^d.toNat := by
  have hp := zero_lt_one.trans_le hr
  have hh : d.toNat ≤ 4 := by cases d <;> decide
  have he : R^2 * (1/R)^6 = 1 / R^4 := by field_simp
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr hh)

end ExactHubbard.Coherent
